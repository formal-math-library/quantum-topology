import Canon.Other.Proofs.Manifold.Torsion.CellularComplex

/-!
# The radial parametrisation of the cube is a homeomorphism

The map `simplexToCube` from the simplex onto the cube is a bijection, hence a homeomorphism, and
it carries the interior of the simplex onto the open cube.
-/

noncomputable section

namespace Canon

open Metric

variable {n : ℕ}

/-- The gauge of the simplex as a function of the offsets from the barycentre. -/
def offsetGauge (o : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (Fin.cons (∑ j, o j) (-o) : Fin (n + 1) → ℝ)

theorem offsetGauge_smul {c : ℝ} (hc : 0 ≤ c) (o : Fin n → ℝ) :
    offsetGauge (c • o) = c * offsetGauge o := by
  rw [offsetGauge, offsetGauge, Finset.mul₀_sup' hc]
  refine Finset.sup'_congr _ rfl fun i _ => ?_
  cases i using Fin.cases <;> simp [Finset.mul_sum]

theorem offsetGauge_pos {o : Fin n → ℝ} (ho : o ≠ 0) : 0 < offsetGauge o := by
  by_contra! h
  have h' : ∀ i, (Fin.cons (∑ j, o j) (-o) : Fin (n + 1) → ℝ) i ≤ 0 := fun i =>
    (Finset.le_sup' _ (Finset.mem_univ i)).trans h
  have hnn : ∀ j, 0 ≤ o j := fun j => by simpa using h' j.succ
  have hs : ∑ j, o j ≤ 0 := by simpa using h' 0
  exact ho (funext fun j =>
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hnn k).mp
      (le_antisymm hs (Finset.sum_nonneg fun k _ => hnn k)) j (Finset.mem_univ j))

theorem apply_zero_sub_inv (t : stdSimplex ℝ (Fin (n + 1))) :
    t.1 0 - ((n : ℝ) + 1)⁻¹ = -∑ j, simplexOffset n t j := by
  have hs := t.2.2
  rw [Fin.sum_univ_succ] at hs
  simp only [simplexOffset, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have : ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  linarith

theorem simplexGauge_eq (t : stdSimplex ℝ (Fin (n + 1))) :
    simplexGauge n t = ((n : ℝ) + 1) * offsetGauge (simplexOffset n t) := by
  have hn : ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  rw [simplexGauge, offsetGauge, Finset.mul₀_sup' (by positivity)]
  refine Finset.sup'_congr _ rfl fun i _ => ?_
  cases i using Fin.cases with
  | zero =>
    rw [Fin.cons_zero, show ∑ j, simplexOffset n t j = ((n : ℝ) + 1)⁻¹ - t.1 0 by
      linarith [apply_zero_sub_inv t], mul_sub, hn]
  | succ j => simp only [Fin.cons_succ, Pi.neg_apply, simplexOffset, neg_sub, mul_sub, hn]

theorem eq_of_simplexOffset_eq {t s : stdSimplex ℝ (Fin (n + 1))}
    (h : simplexOffset n t = simplexOffset n s) : t = s := by
  refine Subtype.ext (funext fun i => ?_)
  cases i using Fin.cases with
  | zero =>
    have ht := apply_zero_sub_inv t
    have hs := apply_zero_sub_inv s
    rw [h] at ht
    exact sub_left_inj.mp (ht.trans hs.symm)
  | succ j => exact sub_left_inj.mp (congrFun h j)

theorem norm_simplexToCube (t : stdSimplex ℝ (Fin (n + 1))) :
    ‖(simplexToCube n t : Fin n → ℝ)‖ = simplexGauge n t := by
  change ‖(simplexGauge n t / ‖simplexOffset n t‖) • simplexOffset n t‖ = _
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (simplexGauge_nonneg n t) (norm_nonneg _))]
  by_cases h : simplexOffset n t = 0
  · rw [h, norm_zero, mul_zero, simplexGauge_eq_zero h]
  · rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]

theorem simplexToCube_injective : Function.Injective (simplexToCube n) := by
  intro t s h
  have hv : (simplexGauge n t / ‖simplexOffset n t‖) • simplexOffset n t =
      (simplexGauge n s / ‖simplexOffset n s‖) • simplexOffset n s := congrArg Subtype.val h
  have hg : simplexGauge n t = simplexGauge n s := by
    rw [← norm_simplexToCube t, ← norm_simplexToCube s, h]
  have hzero : ∀ u : stdSimplex ℝ (Fin (n + 1)), simplexGauge n u = 0 → simplexOffset n u = 0 := by
    intro u hu
    by_contra ho
    rw [simplexGauge_eq] at hu
    exact absurd hu (mul_pos (by positivity) (offsetGauge_pos ho)).ne'
  by_cases h0 : simplexGauge n t = 0
  · exact eq_of_simplexOffset_eq ((hzero t h0).trans (hzero s (hg ▸ h0)).symm)
  have ht : simplexOffset n t ≠ 0 := fun e => h0 (simplexGauge_eq_zero e)
  have hs : simplexOffset n s ≠ 0 := fun e => h0 (hg.trans (simplexGauge_eq_zero e))
  rw [← hg] at hv
  let c := ‖simplexOffset n s‖ / ‖simplexOffset n t‖
  have hc : simplexOffset n s = c • simplexOffset n t := by
    have := congrArg ((‖simplexOffset n s‖ / simplexGauge n t) • ·) hv
    simp only [smul_smul] at this
    rw [show c = ‖simplexOffset n s‖ / simplexGauge n t *
      (simplexGauge n t / ‖simplexOffset n t‖) by simp only [c]; field_simp]
    rw [this, show ‖simplexOffset n s‖ / simplexGauge n t *
      (simplexGauge n t / ‖simplexOffset n s‖) = 1 by
        field_simp [norm_ne_zero_iff.mpr hs], one_smul]
  have hc1 : c = 1 := by
    have e := simplexGauge_eq s
    rw [← hg, hc, offsetGauge_smul (by positivity), simplexGauge_eq] at e
    have hpos := mul_pos (show (0 : ℝ) < (n : ℝ) + 1 by positivity) (offsetGauge_pos ht)
    exact mul_right_cancel₀ hpos.ne' (by linear_combination -e)
  exact eq_of_simplexOffset_eq (by rw [hc, hc1, one_smul])

theorem simplexToCube_surjective : Function.Surjective (simplexToCube n) := by
  intro v
  obtain ⟨v, hv⟩ := v
  have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
  let c := ‖v‖ / (((n : ℝ) + 1) * offsetGauge v)
  let o := c • v
  have hc : 0 ≤ c := by
    by_cases h : v = 0
    · simp [c, h]
    · exact div_nonneg (norm_nonneg v) (mul_pos (by positivity) (offsetGauge_pos h)).le
  have hgauge : ((n : ℝ) + 1) * offsetGauge o = ‖v‖ := by
    rw [offsetGauge_smul hc]
    by_cases h : v = 0
    · simp [c, h]
    · have := (offsetGauge_pos h).ne'
      simp only [c]
      field_simp
  have hle : ∀ i, ((n : ℝ) + 1) * (Fin.cons (∑ j, o j) (-o) : Fin (n + 1) → ℝ) i ≤ 1 := fun i =>
    le_trans (mul_le_mul_of_nonneg_left (Finset.le_sup' _ (Finset.mem_univ i)) (by positivity))
      (hgauge.trans_le hv1)
  have hn : ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  let t : stdSimplex ℝ (Fin (n + 1)) :=
    ⟨Fin.cons (((n : ℝ) + 1)⁻¹ - ∑ j, o j) (fun j => o j + ((n : ℝ) + 1)⁻¹), by
      intro i
      refine nonneg_of_mul_nonneg_right ?_ (show (0 : ℝ) < (n : ℝ) + 1 by positivity)
      cases i using Fin.cases with
      | zero =>
        have := hle 0
        simp only [Fin.cons_zero] at this ⊢
        rw [mul_sub, hn]
        linarith
      | succ j =>
        have := hle j.succ
        simp only [Fin.cons_succ, Pi.neg_apply, mul_neg] at this ⊢
        rw [mul_add, hn]
        linarith, by
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith⟩
  have ho : simplexOffset n t = o := funext fun j => by simp [simplexOffset, t]
  refine ⟨t, Subtype.ext ?_⟩
  change (simplexGauge n t / ‖simplexOffset n t‖) • simplexOffset n t = v
  rw [simplexGauge_eq, ho, hgauge]
  by_cases h : v = 0
  · simp [o, h]
  have hc' : c ≠ 0 :=
    div_ne_zero (norm_ne_zero_iff.mpr h) (mul_pos (by positivity) (offsetGauge_pos h)).ne'
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, smul_smul]
  have : ‖v‖ / (c * ‖v‖) * c = 1 := by
    field_simp [norm_ne_zero_iff.mpr h]
  rw [this, one_smul]

/-- The radial parametrisation of the cube by the simplex, as a homeomorphism. -/
def simplexCubeHomeomorph (n : ℕ) :
    stdSimplex ℝ (Fin (n + 1)) ≃ₜ closedBall (0 : Fin n → ℝ) 1 :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (simplexToCube n) ⟨simplexToCube_injective, simplexToCube_surjective⟩)
    (simplexToCube n).continuous

@[simp]
theorem simplexCubeHomeomorph_apply (t : stdSimplex ℝ (Fin (n + 1))) :
    simplexCubeHomeomorph n t = simplexToCube n t := rfl

/-- The open cube corresponds to the simplex without its boundary. -/
theorem simplexToCube_mem_ball_iff (t : stdSimplex ℝ (Fin (n + 1))) :
    (simplexToCube n t : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 ↔ ∀ i, 0 < t.1 i := by
  rw [mem_ball_zero_iff, norm_simplexToCube, simplexGauge, Finset.sup'_lt_iff]
  refine ⟨fun h i => pos_of_mul_pos_right (a := (n : ℝ) + 1) (by linarith [h i (Finset.mem_univ i)])
    (by positivity), fun h i _ => ?_⟩
  have := mul_pos (show (0 : ℝ) < (n : ℝ) + 1 by positivity) (h i)
  linarith

end Canon

end
