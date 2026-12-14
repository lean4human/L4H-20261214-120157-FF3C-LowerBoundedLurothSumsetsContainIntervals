import Mathlib
import Target

open scoped BigOperators Pointwise
open Filter Topology

/-- The remainder fits the other coordinate and is small enough for the next digit. -/
private structure LurothState (k : ℕ) where
  first : ℝ
  second : ℝ
  rest : ℝ
  rest_pos : 0 < rest
  rest_le_second : rest ≤ second
  threshold : (k : ℝ) * rest ≤ first

private noncomputable def LurothState.digit {k : ℕ} (s : LurothState k) : ℕ :=
  ⌊s.first / s.rest⌋₊ + 1

private noncomputable def LurothState.value {k : ℕ} (s : LurothState k) : ℝ :=
  s.first / (s.digit : ℝ)

private noncomputable def LurothState.scale {k : ℕ} (s : LurothState k) : ℝ :=
  s.first / ((s.digit : ℝ) * ((s.digit : ℝ) - 1))

private theorem LurothState.digit_bound {k : ℕ} (s : LurothState k) :
    k + 1 ≤ s.digit := by
  unfold LurothState.digit
  exact Nat.succ_le_succ (Nat.le_floor ((le_div_iff₀ s.rest_pos).mpr s.threshold))

private theorem LurothState.bounds {k : ℕ} (hk : 2 ≤ k) (s : LurothState k) :
    0 < s.rest - s.value ∧ s.rest - s.value ≤ s.scale ∧
    (k : ℝ) * s.scale ≤ s.second ∧ s.scale ≤ s.first / 2 := by
  have hfirst : 0 < s.first := lt_of_lt_of_le (mul_pos (by exact_mod_cast (by omega : 0 < k)) s.rest_pos) s.threshold
  have hd : (k : ℝ) + 1 ≤ (s.digit : ℝ) := by exact_mod_cast s.digit_bound
  have hkreal : (2 : ℝ) ≤ k := by exact_mod_cast hk
  let d : ℝ := s.digit
  have hd0 : 0 < d := by change 0 < (s.digit : ℝ); linarith
  have hd1 : 0 < d - 1 := by change 0 < (s.digit : ℝ) - 1; linarith
  have hdge : (k : ℝ) ≤ d - 1 := by change (k : ℝ) ≤ (s.digit : ℝ) - 1; linarith
  have hprod : 0 < d * (d - 1) := mul_pos hd0 hd1
  have hf₁ : s.first / s.rest < d := by
    change s.first / s.rest < ((⌊s.first / s.rest⌋₊ + 1 : ℕ) : ℝ)
    simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (s.first / s.rest)
  have hf₂ : d - 1 ≤ s.first / s.rest := by
    change ((⌊s.first / s.rest⌋₊ + 1 : ℕ) : ℝ) - 1 ≤ s.first / s.rest
    push_cast
    simpa using Nat.floor_le (div_nonneg hfirst.le s.rest_pos.le)
  have hl : s.first / d < s.rest := by
    apply (div_lt_iff₀ hd0).mpr
    simpa [mul_comm] using (div_lt_iff₀ s.rest_pos).mp hf₁
  have hr : s.rest ≤ s.first / (d - 1) := by
    apply (le_div_iff₀ hd1).mpr
    simpa [mul_comm] using (le_div_iff₀ s.rest_pos).mp hf₂
  have hsplit : s.first / (d - 1) - s.first / d = s.first / (d * (d - 1)) := by
    field_simp
    ring
  have hscale : s.scale = (s.first / d) / (d - 1) := by
    change s.first / (d * (d - 1)) = _
    rw [div_div]
  have hbound : (k : ℝ) * s.scale ≤ s.first / d := by
    rw [hscale, ← mul_div_assoc]
    apply (div_le_iff₀ hd1).mpr
    simpa only [mul_comm (d - 1) (s.first / d)] using
      mul_le_mul_of_nonneg_right hdge (div_nonneg hfirst.le hd0.le)
  have hden : (2 : ℝ) ≤ d * (d - 1) := by
    have hd2 : 2 ≤ d := by change 2 ≤ (s.digit : ℝ); linarith
    have hdsub : 1 ≤ d - 1 := by linarith
    calc
      (2 : ℝ) = 2 * 1 := by ring
      _ ≤ d * (d - 1) := by gcongr
  refine ⟨sub_pos.mpr hl, ?_, hbound.trans (hl.le.trans s.rest_le_second), ?_⟩
  · change s.rest - s.first / d ≤ s.first / (d * (d - 1))
    rw [← hsplit]
    exact sub_le_sub_right hr _
  · exact div_le_div_of_nonneg_left hfirst.le (by norm_num) hden

/-- Choose one digit and swap the roles of the coordinates. -/
private noncomputable def LurothState.next {k : ℕ} (hk : 2 ≤ k) (s : LurothState k) :
    LurothState k where
  first := s.second
  second := s.scale
  rest := s.rest - s.value
  rest_pos := (s.bounds hk).1
  rest_le_second := (s.bounds hk).2.1
  threshold := (mul_le_mul_of_nonneg_left (s.bounds hk).2.1 (Nat.cast_nonneg k)).trans
    (s.bounds hk).2.2.1

private noncomputable def LurothState.pairs {k : ℕ} (hk : 2 ≤ k) (s : LurothState k) :
    ℕ → LurothState k
  | 0 => s
  | n + 1 => ((LurothState.pairs hk s n).next hk).next hk

private noncomputable def lurothWeight (d : ℕ → ℕ) (n : ℕ) : ℝ :=
  1 / (∏ j ∈ Finset.range n, (d j : ℝ) * ((d j : ℝ) - 1))

private noncomputable def lurothSummand (d : ℕ → ℕ) (n : ℕ) : ℝ :=
  1 / ((d n : ℝ) * ∏ j ∈ Finset.range n, (d j : ℝ) * ((d j : ℝ) - 1))

private theorem lurothWeight_succ (d : ℕ → ℕ) (n : ℕ) :
    lurothWeight d (n+1) = lurothWeight d n / ((d n : ℝ) * ((d n : ℝ) - 1)) := by
  simp only [lurothWeight, Finset.prod_range_succ, div_div]

private theorem lurothSummand_nonneg (d : ℕ → ℕ) (hd : ∀ n, 2 ≤ d n) (n : ℕ) :
    0 ≤ lurothSummand d n := by
  unfold lurothSummand
  apply div_nonneg (by norm_num)
  apply mul_nonneg (Nat.cast_nonneg _)
  apply Finset.prod_nonneg
  intro j _
  have hj : (2 : ℝ) ≤ d j := by exact_mod_cast hd j
  apply mul_nonneg (Nat.cast_nonneg _)
  linarith

/-- The alternating construction covers all positive values up to the reciprocal threshold. -/
private theorem lurothCover {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 0 < x)
    (hbound : (k : ℝ) * x ≤ 1) :
    ∃ (d e : ℕ → ℕ) (a b : ℝ), (∀ n, k ≤ d n) ∧ (∀ n, k ≤ e n) ∧
      HasSum (lurothSummand d) a ∧ HasSum (lurothSummand e) b ∧ a + b = x := by
  have hkreal : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hx1 : x ≤ 1 := by nlinarith [mul_nonneg (show 0 ≤ (k : ℝ)-1 by linarith) hx.le]
  let initial : LurothState k := ⟨1, 1, x, hx, hx1, hbound⟩
  let s := LurothState.pairs hk initial
  let d : ℕ → ℕ := fun n => (s n).digit
  let e : ℕ → ℕ := fun n => ((s n).next hk).digit
  have hd : ∀ n, k ≤ d n := fun n => le_trans (by omega) (s n).digit_bound
  have he : ∀ n, k ≤ e n := fun n => le_trans (by omega) ((s n).next hk).digit_bound
  have hstep (n : ℕ) : s (n+1) = ((s n).next hk).next hk := rfl
  have hweights (n : ℕ) : (s n).first = lurothWeight d n ∧ (s n).second = lurothWeight e n := by
    induction n with
    | zero => simp [s, initial, LurothState.pairs, lurothWeight]
    | succ n ih =>
        rw [hstep, lurothWeight_succ, lurothWeight_succ]
        change (s n).first / ((d n : ℝ) * ((d n : ℝ)-1)) = _ ∧
          (s n).second / ((e n : ℝ) * ((e n : ℝ)-1)) = _
        rw [ih.1, ih.2]
        exact ⟨rfl, rfl⟩
  have hxterms (n : ℕ) : (s n).value = lurothSummand d n := by
    change (s n).first / (d n : ℝ) = _
    rw [(hweights n).1]
    unfold lurothWeight lurothSummand
    rw [div_div, mul_comm]
  have hyterms (n : ℕ) : ((s n).next hk).value = lurothSummand e n := by
    change (s n).second / (e n : ℝ) = _
    rw [(hweights n).2]
    unfold lurothWeight lurothSummand
    rw [div_div, mul_comm]
  let sumsD := fun n => ∑ j ∈ Finset.range n, lurothSummand d j
  let sumsE := fun n => ∑ j ∈ Finset.range n, lurothSummand e j
  have hsum (n : ℕ) : sumsD n + sumsE n + (s n).rest = x := by
    induction n with
    | zero => simp [sumsD, sumsE, s, initial, LurothState.pairs]
    | succ n ih =>
        have hrest : (s (n+1)).rest = (s n).rest - (s n).value - ((s n).next hk).value := rfl
        dsimp [sumsD, sumsE] at ih ⊢
        rw [Finset.sum_range_succ, Finset.sum_range_succ, hrest, hxterms, hyterms]
        linarith only [ih]
  have hscale (n : ℕ) : (s n).second ≤ (1/2 : ℝ)^n := by
    induction n with
    | zero => simp [s, initial, LurothState.pairs]
    | succ n ih =>
        rw [hstep, pow_succ]
        have h := (((s n).next hk).bounds hk).2.2.2
        change (((s n).next hk).next hk).second ≤ (s n).second / 2 at h
        linarith
  have hrest : Tendsto (fun n => (s n).rest) atTop (𝓝 0) :=
    squeeze_zero (fun n => (s n).rest_pos.le)
      (fun n => (s n).rest_le_second.trans (hscale n))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hposD := lurothSummand_nonneg d (fun n => hk.trans (hd n))
  have hposE := lurothSummand_nonneg e (fun n => hk.trans (he n))
  have sumD : Summable (lurothSummand d) :=
    summable_of_sum_range_le hposD fun n => by
      change sumsD n ≤ x
      have hn : 0 ≤ sumsE n := Finset.sum_nonneg fun j _ => hposE j
      linarith [hsum n, (s n).rest_pos]
  have sumE : Summable (lurothSummand e) :=
    summable_of_sum_range_le hposE fun n => by
      change sumsE n ≤ x
      have hn : 0 ≤ sumsD n := Finset.sum_nonneg fun j _ => hposD j
      linarith [hsum n, (s n).rest_pos]
  refine ⟨d, e, _, _, hd, he, sumD.hasSum, sumE.hasSum, ?_⟩
  have ht := ((sumD.hasSum.tendsto_sum_nat).add (sumE.hasSum.tendsto_sum_nat)).add hrest
  rw [add_zero] at ht
  have heq : (fun n => sumsD n + sumsE n + (s n).rest) = fun _ => x := funext hsum
  change Tendsto (fun n => sumsD n + sumsE n + (s n).rest) atTop (𝓝 _) at ht
  rw [heq] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro k hk
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  refine ⟨0, 1/(k : ℝ), by positivity, ?_⟩
  intro x hx
  have hbound := (lt_div_iff₀ hkpos).mp hx.2
  obtain ⟨d, e, a, b, hd, he, ha, hb, hsum⟩ :=
    lurothCover hk hx.1 (by linarith)
  exact Set.mem_add.mpr
    ⟨a, ⟨d, fun n => ⟨hk.trans (hd n), hd n⟩, ha⟩,
     b, ⟨e, fun n => ⟨hk.trans (he n), he n⟩, hb⟩, hsum⟩
