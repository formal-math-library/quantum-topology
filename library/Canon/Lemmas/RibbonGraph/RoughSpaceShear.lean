/-
A bijection of space of class `C¹` that preserves orientation and is not smooth.
-/
import Canon.Lemmas.Knot.NonSmoothCurve
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# A `C¹` shear of space

The shear `(x, y, z) ↦ (x + y |y|, y, z)` of space is an injective map of class `C¹` with a
differential of determinant `1` everywhere, and it is not smooth on the plane `y = 0`.

* `RibbonGraphB.roughSpaceShear`: the shear.
* `RibbonGraphB.contDiff_one_roughSpaceShear`, `RibbonGraphB.roughSpaceShear_injective`,
  `RibbonGraphB.preservesAt_roughSpaceShear`, `RibbonGraphB.not_contDiff_roughSpaceShear`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

/-- The shear `(x, y, z) ↦ (x + y |y|, y, z)` of space. -/
def roughSpaceShear (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 + p.2.1 * |p.2.1|, p.2)

/-- The shear is injective. -/
theorem roughSpaceShear_injective : Function.Injective roughSpaceShear := by
  intro p q h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  rw [h2] at h1
  exact Prod.ext (add_right_cancel h1) h2

/-- The shear is continuously differentiable. -/
theorem contDiff_one_roughSpaceShear : ContDiff ℝ 1 roughSpaceShear := by
  have h : ContDiff ℝ 1 fun y : ℝ => y * |y| := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun y => (Knot.hasDerivAt_mul_abs y).differentiableAt, ?_⟩
    rw [show deriv (fun y : ℝ => y * |y|) = fun y => 2 * |y| from
      funext fun y => (Knot.hasDerivAt_mul_abs y).deriv]
    fun_prop
  exact (contDiff_fst.add (h.comp (contDiff_fst.comp contDiff_snd))).prodMk contDiff_snd

/-- The shear preserves the orientation of space at every point. -/
theorem preservesAt_roughSpaceShear (q : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) roughSpaceShear q := by
  refine preservesAt_space_of_det3_pos ?_
  have h : HasFDerivAt roughSpaceShear
      (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) + (2 * |q.2.1|) •
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) q :=
    (hasFDerivAt_fst.add ((Knot.hasDerivAt_mul_abs q.2.1).comp_hasFDerivAt q
      (f := fun p : ℝ × ℝ × ℝ => p.2.1)
      (hasFDerivAt_fst.comp q hasFDerivAt_snd))).prodMk hasFDerivAt_snd
  rw [h.fderiv]
  norm_num [det3]

/-- The shear is not smooth. -/
theorem not_contDiff_roughSpaceShear : ¬ ContDiff ℝ ∞ roughSpaceShear := by
  intro h
  have h0 : ContDiff ℝ ∞ fun y : ℝ => (roughSpaceShear (0, y, 0)).1 :=
    contDiff_fst.comp (h.comp ((contDiff_const (c := (0 : ℝ))).prodMk
      (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ))))))
  have h1 : ContDiff ℝ ∞ fun y : ℝ => y * |y| := by
    simpa [roughSpaceShear] using h0
  have h2 : ContDiff ℝ (1 + 1) Knot.roughHeight :=
    (h1.comp Real.contDiff_sin).of_le (WithTop.coe_le_coe.2 le_top)
  exact Knot.not_differentiableAt_deriv_roughHeight
    (((contDiff_succ_iff_deriv.1 h2).2.2.differentiable (by norm_num)) 0)

end RibbonGraphB
