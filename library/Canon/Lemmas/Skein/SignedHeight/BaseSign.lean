/-
The sign of the change of two smooth charts of a surface.
-/
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Real.Sign
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The sign of a change of charts of a surface

A smooth chart of a surface `F` with values in the plane is a system of local coordinates `e`
such that `e` and its inverse are smooth.  For two such charts `e`, `e'` and a point `y` of both
domains, `Skein.SignedHeight.baseSign e e' y` is the sign of the Jacobian determinant of the
change of charts `e' ∘ e⁻¹` at `e y`: it is `1` if the change of charts preserves the orientation
of the plane near `y`, and `-1` if it reverses it.  The signs are locally constant and
multiplicative.  For the base charts of two fibre charts of a map from an oriented
three-manifold, the sign tells whether the two fibre coordinates run in the same direction.

## Main definitions

* `Skein.SignedHeight.IsSmoothChart J e`: the chart `e` of the surface and its inverse are
  smooth.
* `Skein.SignedHeight.baseSign e e' y`: the sign of the change of charts at `y`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.SignedHeight

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H' F] {e e' e'' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}

/-- The sign of a product of real numbers is the product of the signs. -/
theorem real_sign_mul (a b : ℝ) : Real.sign (a * b) = Real.sign a * Real.sign b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [Real.sign_of_pos (mul_pos_of_neg_of_neg ha hb), Real.sign_of_neg ha, Real.sign_of_neg hb]
    norm_num
  · simp
  · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos ha hb), Real.sign_of_neg ha, Real.sign_of_pos hb]
    norm_num
  · simp
  · simp
  · simp
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg ha hb), Real.sign_of_pos ha, Real.sign_of_neg hb]
    norm_num
  · simp
  · rw [Real.sign_of_pos (mul_pos ha hb), Real.sign_of_pos ha, Real.sign_of_pos hb]
    norm_num

/-- The chart `e` of the surface `F`, with values in the plane, is smooth: it is smooth on its
domain and its inverse is smooth on its image. -/
def IsSmoothChart (J : ModelWithCorners ℝ E' H')
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source ∧
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ e.symm e.target

/-- The sign of the change of charts from `e` to `e'` at the point `y` of the surface: the sign
of the Jacobian determinant of `e' ∘ e⁻¹` at `e y`. -/
def baseSign (e e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (y : F) : ℝ :=
  Real.sign (fderiv ℝ (fun v => e' (e.symm v)) (e y)).det

namespace IsSmoothChart

/-- The change of two smooth charts is smooth at the image of a common point of the domains. -/
theorem contDiffAt_comp_symm (he : IsSmoothChart J e) (he' : IsSmoothChart J e') {y : F}
    (hy : y ∈ e.source) (hy' : y ∈ e'.source) :
    ContDiffAt ℝ ∞ (fun v => e' (e.symm v)) (e y) := by
  have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ e.symm (e y) :=
    he.2.contMDiffAt (e.open_target.mem_nhds (e.map_source hy))
  have h2 : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e' (e.symm (e y)) := by
    rw [e.left_inv hy]
    exact he'.1.contMDiffAt (e'.open_source.mem_nhds hy')
  exact contMDiffAt_iff_contDiffAt.1 (h2.comp (e y) h1)

/-- Near the image of a common point of the domains, the inverse of a chart takes its values in
the domain of another chart. -/
theorem eventually_symm_mem_source (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    {y : F} (hy : y ∈ e.source) (hy' : y ∈ e'.source) :
    ∀ᶠ v in 𝓝 (e y), v ∈ e.target ∧ e.symm v ∈ e'.source := by
  have h1 : ContinuousAt e.symm (e y) := e.continuousAt_symm (e.map_source hy)
  have h2 : e.symm ⁻¹' e'.source ∈ 𝓝 (e y) :=
    h1.preimage_mem_nhds (e'.open_source.mem_nhds (by rw [e.left_inv hy]; exact hy'))
  filter_upwards [e.open_target.mem_nhds (e.map_source hy), h2] with v hv hv'
  exact ⟨hv, hv'⟩

/-- The chain rule for changes of smooth charts. -/
theorem fderiv_comp_symm (he : IsSmoothChart J e) (he' : IsSmoothChart J e')
    (he'' : IsSmoothChart J e'') {y : F} (hy : y ∈ e.source) (hy' : y ∈ e'.source)
    (hy'' : y ∈ e''.source) :
    fderiv ℝ (fun v => e'' (e.symm v)) (e y) =
      (fderiv ℝ (fun w => e'' (e'.symm w)) (e' y)).comp
        (fderiv ℝ (fun v => e' (e.symm v)) (e y)) := by
  have h1 : (fun v => e'' (e.symm v)) =ᶠ[𝓝 (e y)]
      (fun w => e'' (e'.symm w)) ∘ fun v => e' (e.symm v) := by
    filter_upwards [eventually_symm_mem_source e hy hy'] with v hv
    simp only [Function.comp_apply]
    rw [e'.left_inv hv.2]
  rw [h1.fderiv_eq]
  have h2 : DifferentiableAt ℝ (fun v => e' (e.symm v)) (e y) :=
    (he.contDiffAt_comp_symm he' hy hy').differentiableAt (by simp)
  have h3 : DifferentiableAt ℝ (fun w => e'' (e'.symm w)) (e' (e.symm (e y))) := by
    rw [e.left_inv hy]
    exact (he'.contDiffAt_comp_symm he'' hy' hy'').differentiableAt (by simp)
  rw [fderiv_comp (e y) h3 h2, e.left_inv hy]

/-- The change of a chart to itself is the identity near the image of a point of the domain. -/
theorem fderiv_comp_symm_self (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) {y : F}
    (hy : y ∈ e.source) :
    fderiv ℝ (fun v => e (e.symm v)) (e y) = ContinuousLinearMap.id ℝ _ := by
  have h1 : (fun v => e (e.symm v)) =ᶠ[𝓝 (e y)] id := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hy)] with v hv
    exact e.right_inv hv
  rw [h1.fderiv_eq, fderiv_id]

end IsSmoothChart

/-- The sign of the change of a chart to itself is `1`. -/
theorem baseSign_self (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) {y : F}
    (hy : y ∈ e.source) : baseSign e e y = 1 := by
  rw [baseSign, IsSmoothChart.fderiv_comp_symm_self e hy]
  have : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).det = 1 := LinearMap.det_id
  rw [this, Real.sign_one]

/-- The signs of changes of smooth charts are multiplicative. -/
theorem baseSign_mul_baseSign (he : IsSmoothChart J e) (he' : IsSmoothChart J e')
    (he'' : IsSmoothChart J e'') {y : F} (hy : y ∈ e.source) (hy' : y ∈ e'.source)
    (hy'' : y ∈ e''.source) :
    baseSign e e' y * baseSign e' e'' y = baseSign e e'' y := by
  rw [baseSign, baseSign, baseSign, he.fderiv_comp_symm he' he'' hy hy' hy'', ← real_sign_mul,
    mul_comm]
  congr 1
  exact (LinearMap.det_comp _ _).symm

/-- The sign of a change of smooth charts times the sign of the inverse change is `1`. -/
theorem baseSign_mul_baseSign_symm (he : IsSmoothChart J e) (he' : IsSmoothChart J e') {y : F}
    (hy : y ∈ e.source) (hy' : y ∈ e'.source) : baseSign e e' y * baseSign e' e y = 1 := by
  rw [baseSign_mul_baseSign he he' he hy hy' hy, baseSign_self e hy]

/-- The sign of a change of smooth charts is `1` or `-1`. -/
theorem baseSign_eq_one_or (he : IsSmoothChart J e) (he' : IsSmoothChart J e') {y : F}
    (hy : y ∈ e.source) (hy' : y ∈ e'.source) : baseSign e e' y = 1 ∨ baseSign e e' y = -1 := by
  have h := baseSign_mul_baseSign_symm he he' hy hy'
  rcases Real.sign_apply_eq (fderiv ℝ (fun v => e' (e.symm v)) (e y)).det with h1 | h1 | h1
  · exact Or.inr h1
  · rw [baseSign, h1, zero_mul] at h
    exact absurd h (by norm_num)
  · exact Or.inl h1

/-- The sign of a change of smooth charts is its own square root of `1`. -/
theorem baseSign_mul_self (he : IsSmoothChart J e) (he' : IsSmoothChart J e') {y : F}
    (hy : y ∈ e.source) (hy' : y ∈ e'.source) : baseSign e e' y * baseSign e e' y = 1 := by
  rcases baseSign_eq_one_or he he' hy hy' with h | h <;> rw [h] <;> norm_num

/-- The sign of a change of smooth charts is the sign of the inverse change. -/
theorem baseSign_symm (he : IsSmoothChart J e) (he' : IsSmoothChart J e') {y : F}
    (hy : y ∈ e.source) (hy' : y ∈ e'.source) : baseSign e' e y = baseSign e e' y := by
  have h1 := baseSign_mul_baseSign_symm he he' hy hy'
  have h2 := baseSign_mul_self he he' hy hy'
  have h3 : baseSign e e' y ≠ 0 := fun h0 => by rw [h0, zero_mul] at h2; exact zero_ne_one h2
  exact mul_left_cancel₀ h3 (h1.trans h2.symm)

/-- The Jacobian determinant of a change of smooth charts does not vanish. -/
theorem det_fderiv_comp_symm_ne_zero (he : IsSmoothChart J e) (he' : IsSmoothChart J e') {y : F}
    (hy : y ∈ e.source) (hy' : y ∈ e'.source) :
    (fderiv ℝ (fun v => e' (e.symm v)) (e y)).det ≠ 0 := by
  intro h0
  have h := baseSign_mul_self he he' hy hy'
  rw [baseSign, h0, Real.sign_zero, zero_mul] at h
  exact zero_ne_one h

/-- The sign of a change of smooth charts is locally constant. -/
theorem eventually_baseSign_eq (he : IsSmoothChart J e) (he' : IsSmoothChart J e') {y : F}
    (hy : y ∈ e.source) (hy' : y ∈ e'.source) :
    ∀ᶠ y' in 𝓝 y, baseSign e e' y' = baseSign e e' y := by
  have hd : ContDiffAt ℝ ∞ (fun v => e' (e.symm v)) (e y) := he.contDiffAt_comp_symm he' hy hy'
  have hc : ContinuousAt (fun v => (fderiv ℝ (fun v => e' (e.symm v)) v).det) (e y) :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      ((hd.fderiv_right (m := 0) (by simp)).continuousAt)
  have hne := det_fderiv_comp_symm_ne_zero he he' hy hy'
  have hev : ∀ᶠ v in 𝓝 (e y), Real.sign (fderiv ℝ (fun v => e' (e.symm v)) v).det =
      Real.sign (fderiv ℝ (fun v => e' (e.symm v)) (e y)).det := by
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · filter_upwards [hc.eventually_lt continuousAt_const hneg] with v hv
      rw [Real.sign_of_neg hv, Real.sign_of_neg hneg]
    · filter_upwards [continuousAt_const.eventually_lt hc hpos] with v hv
      rw [Real.sign_of_pos hv, Real.sign_of_pos hpos]
  exact (e.continuousAt hy).eventually hev

end Skein.SignedHeight
