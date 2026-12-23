import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Containing.BirthHandle.Heights

/-!
# The slice of the standard handle

On the plane `v = 0` the function of the handle is positive, on the line of a height `w`, between
the first two of three knots and above the third; the first two coincide from `w ^ 2 = 2 / 3` on.
The slice of the birth has knots of the same kind, the same far out.

## Main definitions

* `SliceKnots g k`: the knots and the signs;
* `IsFarKnots k`: the common knots far out.

## Main results

* `exists_handleSlice`.
-/

noncomputable section

open Set Real

namespace Canon.CassonHeegaard

open BirthModel

/-- Continuous knots giving the signs of `g` on each line of constant `w`. -/
structure SliceKnots (g : ℝ × ℝ → ℝ) (k : Fin 3 → ℝ → ℝ) : Prop where
  continuous : ∀ i, Continuous (k i)
  gt_neg_four : ∀ w, -4 < k 0 w
  le : ∀ w, k 0 w ≤ k 1 w
  eq_iff : ∀ w, k 0 w = k 1 w ↔ 2 / 3 ≤ w ^ 2
  lt : ∀ w, k 1 w < k 2 w
  lt_fifty : ∀ w, w ^ 2 ≤ 2500 → k 2 w < 50
  pos_iff : ∀ u w, 0 < g (u, w) ↔ (k 0 w < u ∧ u < k 1 w) ∨ k 2 w < u
  zero_iff : ∀ u w, g (u, w) = 0 ↔ u = k 2 w ∨ w ^ 2 ≤ 2 / 3 ∧ (u = k 0 w ∨ u = k 1 w)

/-- Far out the knots are `-1`, `-1` and the root of the cubic. -/
def IsFarKnots (k : Fin 3 → ℝ → ℝ) : Prop :=
  ∀ w : ℝ, 2116 ≤ w ^ 2 → k 0 w = -1 ∧ k 1 w = -1 ∧ k 2 w = cubicRoot (w ^ 2)

theorem strictMono_cubicRoot : StrictMono cubicRoot := fun a b hab => by
  by_contra! h
  have := strictMono_cubic.monotone h
  simp only [cubicRoot_spec] at this
  linarith

theorem cubicRoot_zero : cubicRoot 0 = 0 := by simpa using cubicRoot_eq 0

theorem cubicRoot_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ cubicRoot y :=
  cubicRoot_zero ▸ strictMono_cubicRoot.monotone hy

/-- The root of the cubic is at most the value above zero. -/
theorem cubicRoot_le {y : ℝ} (hy : 0 ≤ y) : cubicRoot y ≤ y := by
  linarith [cubicRoot_spec y, pow_nonneg (cubicRoot_nonneg hy) 3]

/-- The root of the cubic is below `50` on moderate values. -/
theorem cubicRoot_lt {y : ℝ} (hy : y ≤ 3000) : cubicRoot y < 50 := by
  rw [← cubicRoot_eq 50]
  exact strictMono_cubicRoot (by linarith)

/-- The inner radius of the slice of the torus at the height `w`, as a height. -/
def innerArch (w : ℝ) : ℝ := √(max (9 / 4 - 27 / 8 * w ^ 2) 0)

/-- The outer radius of the slice of the torus at the height `w`, as a height. -/
def outerArch (w : ℝ) : ℝ := √(max (25 / 4 - 27 / 8 * w ^ 2) 0)

/-- The signs of the slice of the handle, in the coordinate `z` of the height. -/
theorem min_arch_pos_iff {z w : ℝ} :
    (0 < min z ((√(27 / 8 * w ^ 2 + max z 0 ^ 2) - 2) ^ 2 - 1 / 4) ↔
      (0 < z ∧ z < innerArch w) ∨ outerArch w < z) ∧
    (min z ((√(27 / 8 * w ^ 2 + max z 0 ^ 2) - 2) ^ 2 - 1 / 4) = 0 ↔
      z = outerArch w ∨ w ^ 2 ≤ 2 / 3 ∧ (z = 0 ∨ z = innerArch w)) := by
  set R := √(27 / 8 * w ^ 2 + max z 0 ^ 2)
  have hR : R ^ 2 = 27 / 8 * w ^ 2 + max z 0 ^ 2 := sq_sqrt (by positivity)
  have hR0 : 0 ≤ R := sqrt_nonneg _
  have hA : 0 ≤ innerArch w := sqrt_nonneg _
  have hB : 0 ≤ outerArch w := sqrt_nonneg _
  have hA2 : innerArch w ^ 2 = max (9 / 4 - 27 / 8 * w ^ 2) 0 := sq_sqrt (le_max_right _ _)
  have hB2 : outerArch w ^ 2 = max (25 / 4 - 27 / 8 * w ^ 2) 0 := sq_sqrt (le_max_right _ _)
  have hfac : (R - 2) ^ 2 - 1 / 4 = (R - 3 / 2) * (R - 5 / 2) := by ring
  rw [hfac]
  rcases lt_trichotomy z 0 with hz | hz | hz
  · have hneg : min z ((R - 3 / 2) * (R - 5 / 2)) < 0 := (min_le_left _ _).trans_lt hz
    refine ⟨iff_of_false hneg.not_gt ?_, iff_of_false hneg.ne ?_⟩
    · rintro (⟨h, -⟩ | h) <;> linarith
    · rintro (h | ⟨-, h | h⟩) <;> linarith
  · subst hz
    rw [max_self] at hR
    refine ⟨iff_of_false (min_le_left _ _).not_gt ?_, ⟨fun h => ?_, fun h => min_eq_left ?_⟩⟩
    · rintro (⟨h, -⟩ | h) <;> linarith
    · have hq : 0 ≤ (R - 3 / 2) * (R - 5 / 2) := h.symm.le.trans (min_le_right _ _)
      rcases mul_nonneg_iff.1 hq with ⟨-, h'⟩ | ⟨h', -⟩
      · refine .inl ?_
        rw [max_eq_right (by nlinarith)] at hB2
        exact ((pow_eq_zero_iff two_ne_zero).1 hB2).symm
      · exact .inr ⟨by nlinarith, .inl rfl⟩
    · rcases h with h | ⟨h, -⟩
      · have h5 : 25 / 4 - 27 / 8 * w ^ 2 ≤ 0 := by
          rw [← h] at hB2
          linarith [le_max_left (25 / 4 - 27 / 8 * w ^ 2) 0]
        have : 5 / 2 ≤ R := by nlinarith
        exact mul_nonneg (by linarith) (by linarith)
      · have : R ≤ 3 / 2 := by nlinarith
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  rw [max_eq_left hz.le] at hR
  constructor
  · rw [lt_min_iff, and_iff_right hz, and_iff_right hz]
    constructor
    · intro h
      rcases mul_pos_iff.1 h with ⟨-, h'⟩ | ⟨h', -⟩
      · refine .inr ?_
        rcases le_or_gt (25 / 4 - 27 / 8 * w ^ 2) 0 with h5 | h5
        · rw [max_eq_right h5] at hB2
          rw [(pow_eq_zero_iff two_ne_zero).1 hB2]
          exact hz
        · rw [max_eq_left h5.le] at hB2
          nlinarith
      · refine .inl ?_
        rw [max_eq_left (by nlinarith)] at hA2
        nlinarith
    · rintro (h | h)
      · have h5 : 0 < innerArch w := hz.trans h
        rw [max_eq_left (by
          by_contra! h'
          rw [max_eq_right h'.le] at hA2
          exact h5.ne' ((pow_eq_zero_iff two_ne_zero).1 hA2))] at hA2
        have : R < 3 / 2 := by nlinarith
        exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      · have : (5 / 2 : ℝ) < R := by
          nlinarith [le_max_left (25 / 4 - 27 / 8 * w ^ 2) 0]
        exact mul_pos (by linarith) (by linarith)
  · have hq : min z ((R - 3 / 2) * (R - 5 / 2)) = 0 ↔ (R - 3 / 2) * (R - 5 / 2) = 0 := by
      refine ⟨fun h => ?_, fun h => by rw [h]; exact min_eq_right hz.le⟩
      rcases min_choice z ((R - 3 / 2) * (R - 5 / 2)) with e | e
      · linarith [e.symm.trans h]
      · exact e.symm.trans h
    rw [hq, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    constructor
    · rintro (h | h) <;> rw [h] at hR
      · refine .inr ⟨by nlinarith, .inr ?_⟩
        rw [max_eq_left (by nlinarith)] at hA2
        exact (pow_left_inj₀ hz.le hA two_ne_zero).1 (by linarith)
      · refine .inl ?_
        rw [max_eq_left (by nlinarith)] at hB2
        exact (pow_left_inj₀ hz.le hB two_ne_zero).1 (by linarith)
    · rintro (h | ⟨hw, h | h⟩)
      · refine .inr ((pow_left_inj₀ hR0 (by norm_num) two_ne_zero).1 ?_)
        rw [max_eq_left (by
          by_contra! h'
          rw [max_eq_right h'.le] at hB2
          linarith [(pow_eq_zero_iff two_ne_zero).1 hB2]), ← h] at hB2
        linarith
      · linarith
      · refine .inl ((pow_left_inj₀ hR0 (by norm_num) two_ne_zero).1 ?_)
        rw [max_eq_left (by linarith), ← h] at hA2
        linarith

/-- The slice of the handle. -/
theorem exists_handleSlice :
    ∃ k, SliceKnots (fun p => handleHeight p 0) k ∧ IsFarKnots k := by
  set k₀ : ℝ → ℝ := fun w => max (-1) (cubicRoot (w ^ 2) - 2 * max (w ^ 2 - 2 / 3) 0)
  set k₁ : ℝ → ℝ := fun w => k₀ w + (cubicRoot (w ^ 2 + innerArch w) - cubicRoot (w ^ 2))
  set k₂ : ℝ → ℝ := fun w => cubicRoot (w ^ 2 + outerArch w)
  have hin : ∀ w, w ^ 2 ≤ 2 / 3 →
      k₀ w = cubicRoot (w ^ 2) ∧ k₁ w = cubicRoot (w ^ 2 + innerArch w) := fun w hw => by
    have : k₀ w = cubicRoot (w ^ 2) := by
      simp only [k₀]
      rw [max_eq_right (sub_nonpos.2 hw), mul_zero, sub_zero, max_eq_right]
      linarith [cubicRoot_nonneg (sq_nonneg w)]
    exact ⟨this, by simp only [k₁]; rw [this]; ring⟩
  have hA0 : ∀ w, 2 / 3 ≤ w ^ 2 → innerArch w = 0 := fun w hw => by
    rw [innerArch, max_eq_right (by linarith), sqrt_zero]
  have hout : ∀ w, 2 / 3 ≤ w ^ 2 → k₁ w = k₀ w := fun w hw => by simp [k₁, hA0 w hw]
  have hAB : ∀ w, w ^ 2 ≤ 2 / 3 → innerArch w < outerArch w := fun w hw => by
    refine sqrt_lt_sqrt (le_max_right _ _) ?_
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    linarith
  have hlt : ∀ w, k₁ w < k₂ w := fun w => by
    rcases le_or_gt (w ^ 2) (2 / 3) with hw | hw
    · rw [(hin w hw).2]
      exact strictMono_cubicRoot (by linarith [hAB w hw])
    · rw [hout w hw.le]
      refine lt_of_lt_of_le (max_lt ?_ ?_) (strictMono_cubicRoot.monotone
        (le_add_of_nonneg_right (sqrt_nonneg _)))
      · linarith [cubicRoot_nonneg (sq_nonneg w)]
      · rw [max_eq_left (by linarith)]
        linarith
  have hc : ∀ u y, (cubicRoot y < u ↔ y < u ^ 3 / 3 + u) ∧
      (u < cubicRoot y ↔ u ^ 3 / 3 + u < y) ∧ (u = cubicRoot y ↔ u ^ 3 / 3 + u = y) := fun u y => by
    conv => enter [1, 1]; rw [← cubicRoot_eq u, strictMono_cubicRoot.lt_iff_lt]
    conv => enter [2, 1, 1]; rw [← cubicRoot_eq u, strictMono_cubicRoot.lt_iff_lt]
    conv => enter [2, 2, 1]; rw [← cubicRoot_eq u, strictMono_cubicRoot.injective.eq_iff]
    simp
  have hg : ∀ u w : ℝ, handleHeight (u, w) 0 = min (u ^ 3 / 3 + u - w ^ 2)
      ((√(27 / 8 * w ^ 2 + max (u ^ 3 / 3 + u - w ^ 2) 0 ^ 2) - 2) ^ 2 - 1 / 4) := fun u w => by
    simp [handleHeight, torusHeight, flatHeight]
  refine ⟨![k₀, k₁, k₂], ⟨fun i => ?_, fun w => ?_, fun w => ?_, fun w => ?_, hlt, fun w hw => ?_,
    fun u w => ?_, fun u w => ?_⟩, fun w hw => ⟨?_, ?_, ?_⟩⟩ <;>
    try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · have := contDiff_cubicRoot.continuous
    fin_cases i <;> simp [k₀, k₁, k₂, innerArch, outerArch] <;> fun_prop
  · linarith [le_max_left (-1) (cubicRoot (w ^ 2) - 2 * max (w ^ 2 - 2 / 3) 0)]
  · linarith [strictMono_cubicRoot.monotone
      (le_add_of_nonneg_right (a := w ^ 2) (show 0 ≤ innerArch w from sqrt_nonneg _))]
  · refine ⟨fun h => ?_, fun h => (hout w h).symm⟩
    by_contra! hw
    rw [(hin w hw.le).1, (hin w hw.le).2] at h
    have := strictMono_cubicRoot.injective h
    have h0 : innerArch w = 0 := by linarith
    rw [innerArch, sqrt_eq_zero (le_max_right _ _)] at h0
    linarith [le_max_left (9 / 4 - 27 / 8 * w ^ 2) 0]
  · refine cubicRoot_lt ?_
    have hmax : max (25 / 4 - 27 / 8 * w ^ 2) 0 ≤ 25 / 4 :=
      max_le (by linarith [sq_nonneg w]) (by norm_num)
    have : outerArch w ≤ 5 / 2 := sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    linarith
  · rw [hg, min_arch_pos_iff.1]
    refine or_congr ?_ ?_
    · rcases le_or_gt (2 / 3) (w ^ 2) with hw | hw
      · rw [hout w hw, hA0 w hw]
        exact iff_of_false (fun h => by linarith) (fun h => by linarith)
      · rw [(hin w hw.le).1, (hin w hw.le).2, (hc u _).1, (hc u _).2.1]
        constructor <;> intro h <;> constructor <;> linarith
    · rw [(hc u _).1]
      constructor <;> intro h <;> linarith
  · rw [hg, min_arch_pos_iff.2]
    refine or_congr ?_ (and_congr_right fun hw => ?_)
    · rw [(hc u _).2.2]
      constructor <;> intro h <;> linarith
    · rw [(hin w hw).1, (hin w hw).2, (hc u _).2.2, (hc u _).2.2]
      refine or_congr ?_ ?_ <;> constructor <;> intro h <;> linarith
  · simp only [k₀]
    rw [max_eq_left (a := w ^ 2 - 2 / 3) (by linarith), max_eq_left]
    linarith [cubicRoot_le (sq_nonneg w)]
  · rw [hout w (by linarith)]
    simp only [k₀]
    rw [max_eq_left (a := w ^ 2 - 2 / 3) (by linarith), max_eq_left]
    linarith [cubicRoot_le (sq_nonneg w)]
  · simp only [k₂, outerArch]
    rw [max_eq_right (by linarith), sqrt_zero, add_zero]

end Canon.CassonHeegaard
