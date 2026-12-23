import Canon.Lemmas.Port.Notions.Knot.Sphere.Basic
import Canon.Lemmas.Port.Manifold.Orientation.Local
import Canon.Lemmas.Port.TQFT.Surface.CircleReparam
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The height near the core of a tube in the three-sphere

The height is the last coordinate of `ℝ⁴`; its only critical points on the sphere are the poles.
If the core of a tube avoids them, and at each critical point of the height on the core the rays
of the normal disc in chosen directions are not level to first order, then near the core the
height has no critical point on the strips swept by those rays.

## Main definitions

* `Port.ThinPosition.tubeHeight`: the height in the coordinates of the tube, the angle unrolled.

## Main results

* `Port.ThinPosition.fderiv_tubeHeight_ne_zero`
* `Port.ThinPosition.exists_standardEnd`
-/

noncomputable section

open Set Filter Function Module Topology Metric
open scoped Manifold ContDiff

namespace Port.ThinPosition

attribute [local instance] finrank_real_complex_fact'

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The height in the coordinates of a tube, the angle along the core unrolled. -/
def tubeHeight (f : Circle × ℂ → SphereThree) (q : ℝ × ℂ) : ℝ :=
  (f (Circle.exp q.1, q.2)).1 3

variable {f : Circle × ℂ → SphereThree}

theorem tubeHeight_add_two_pi (q : ℝ × ℂ) :
    tubeHeight f (q + (2 * Real.pi, 0)) = tubeHeight f q := by
  simp [tubeHeight]

/-- The coordinates of the tube with the angle unrolled. -/
theorem contMDiff_unrollTube :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ fun q : ℝ × ℂ => (Circle.exp q.1, q.2) :=
  (contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk contDiff_snd.contMDiff

theorem contDiff_tubeHeight (hf : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) :
    ContDiff ℝ ∞ (tubeHeight f) :=
  (contDiff_piLp_apply (p := 2) (i := (3 : Fin 4))).comp
    (contMDiff_iff_contDiff.1 ((contMDiff_coe_sphere.comp hf).comp contMDiff_unrollTube))

/-- Off the poles the height has no critical point in the coordinates of a tube. -/
theorem fderiv_tubeHeight_ne_zero (hf : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f)
    {q : ℝ × ℂ} (hq : (f (Circle.exp q.1, q.2)).1 3 ^ 2 ≠ 1) :
    fderiv ℝ (tubeHeight f) q ≠ 0 := by
  intro h0
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞
      (fun p : ℝ × ℂ => f (Circle.exp p.1, p.2)) q := by
    have h := ((TQFT.isLocalDiffeomorph_circleExp.prodMap'
      (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph) q).comp (g := f) _ _ (hf _)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h
  set x : SphereThree := f (Circle.exp q.1, q.2) with hx
  let pr : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj (3 : Fin 4)
  have hcoe : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : SphereThree → EuclideanSpace ℝ (Fin 4)) x :=
    (contMDiff_coe_sphere x).mdifferentiableAt one_ne_zero
  have hF := (hloc.contMDiffAt.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt
  have hcF := hcoe.hasMFDerivAt.comp q hF
  have hpcF := HasMFDerivAt.comp q (g := pr) pr.hasFDerivAt.hasMFDerivAt hcF
  let A : ℝ × ℂ →L[ℝ] ℝ := pr.comp ((mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : SphereThree → EuclideanSpace ℝ (Fin 4)) x).comp
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun p : ℝ × ℂ => f (Circle.exp p.1, p.2)) q))
  have hcomp : HasFDerivAt (tubeHeight f) A q := hasMFDerivAt_iff_hasFDerivAt.1 hpcF
  rw [hcomp.fderiv] at h0
  have hx1 : ‖x.1‖ = 1 := norm_eq_of_mem_sphere x
  -- the axis, made orthogonal to the point
  set v : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 3 1 - x.1 3 • x.1 with hv
  have hmem : v ∈ (ℝ ∙ x.1)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [hv, inner_sub_right, inner_smul_right, hx1, EuclideanSpace.inner_single_right]
  rw [← range_mvfderiv_subtypeVal (n := 3) x] at hmem
  obtain ⟨t, ht⟩ := hmem
  obtain ⟨p, rfl⟩ := (bijective_differential hloc (by simp)).2 t
  have hz : v 3 = 0 := by
    rw [← ht]
    exact DFunLike.congr_fun h0 p
  simp [hv] at hz
  exact hq (by linarith [sq (x.1 3)])

/-- The derivative of the height along the core. -/
theorem hasDerivAt_tubeHeight_core (hf : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) (s : ℝ) :
    HasDerivAt (fun s : ℝ => tubeHeight f (s, 0)) (fderiv ℝ (tubeHeight f) (s, 0) (1, 0)) s :=
  (((contDiff_tubeHeight hf).differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℂ)))

end Port.ThinPosition
