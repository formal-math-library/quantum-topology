/-
A homeomorphism of the half-space which is not smooth.
-/
import Canon.Lemmas.Links3.Analysis.MulAbs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# A half-space with a kink

The map that replaces the tangential coordinate `t` by `t + t |t|` is a homeomorphism of the
half-space with a continuous and invertible derivative, but without a second derivative where
`t = 0`.  So its inverse, read as a chart, does not belong to the smooth structure.

## Main results

* `Manifold.halfSpaceKink`: the homeomorphism.
* `Manifold.kinkChart_notMem_maximalAtlas`: its inverse is no chart of the half-space.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- The function `t + t |t|` is strictly increasing. -/
theorem strictMono_add_mul_abs : StrictMono fun t : ℝ => t + t * |t| := by
  refine strictMono_of_deriv_pos fun t => ?_
  have h : HasDerivAt (fun t : ℝ => t + t * |t|) (1 + 2 * |t|) t :=
    (hasDerivAt_id' t).add (Published3.hasDerivAt_mul_abs t)
  rw [h.deriv]
  positivity

/-- The function `t + t |t|` takes every value. -/
theorem surjective_add_mul_abs : Function.Surjective fun t : ℝ => t + t * |t| := by
  refine Continuous.surjective (by fun_prop) ?_ ?_
  · refine Filter.tendsto_atTop_mono' _ ?_ Filter.tendsto_id
    filter_upwards [Filter.eventually_ge_atTop 0] with t ht
    exact le_add_of_nonneg_right (mul_nonneg ht (abs_nonneg t))
  · refine Filter.tendsto_atBot_mono' _ ?_ Filter.tendsto_id
    filter_upwards [Filter.eventually_le_atBot 0] with t ht
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg ht (abs_nonneg t))

/-- The homeomorphism `t ↦ t + t |t|` of the line. -/
def kink : ℝ ≃ₜ ℝ :=
  (strictMono_add_mul_abs.orderIsoOfSurjective _ surjective_add_mul_abs).toHomeomorph

/-- The homeomorphism of the half-space that applies `t ↦ t + t |t|` to the first tangential
coordinate. -/
def halfSpaceKink : EuclideanHalfSpace 4 ≃ₜ EuclideanHalfSpace 4 where
  toFun p := ⟨WithLp.toLp 2 (Function.update p.1 1 (kink (p.1 1))), by simpa using p.2⟩
  invFun p := ⟨WithLp.toLp 2 (Function.update p.1 1 (kink.symm (p.1 1))), by simpa using p.2⟩
  left_inv p := Subtype.ext (by simp)
  right_inv p := Subtype.ext (by simp)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The homeomorphism in coordinates. -/
theorem coe_halfSpaceKink (p : EuclideanHalfSpace 4) :
    (halfSpaceKink p).1 = p.1 + (p.1 1 * |p.1 1|) • EuclideanSpace.single 1 (1 : ℝ) := by
  ext k
  by_cases h : k = 1
  · subst h
    simp [halfSpaceKink, kink]
  · simp [halfSpaceKink, h]

/-- The coordinates in which the kink is straight. -/
def kinkChart : OpenPartialHomeomorph (EuclideanHalfSpace 4) (EuclideanHalfSpace 4) :=
  halfSpaceKink.symm.toOpenPartialHomeomorph

/-- They are no chart of the half-space. -/
theorem kinkChart_notMem_maximalAtlas :
    kinkChart ∉ IsManifold.maximalAtlas (𝓡∂ 4) ∞ (EuclideanHalfSpace 4) := by
  intro h
  have h1 : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ halfSpaceKink :=
    contMDiffOn_univ.1 (contMDiffOn_symm_of_mem_maximalAtlas h)
  have h2 : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞
      fun t : ℝ => (𝓡∂ 4).symm (EuclideanSpace.single (1 : Fin 4) t) := by
    refine contMDiffOn_univ.1 (((𝓡∂ 4).contMDiffOn_symm).comp
      (t := range (𝓡∂ 4)) (s := univ) ?_ fun t _ => ?_)
    · exact (contDiff_euclidean.2 fun k => by
        by_cases hk : k = 1 <;> simp [hk, contDiff_const, contDiff_fun_id]).contMDiff.contMDiffOn
    · rw [range_modelWithCornersEuclideanHalfSpace]
      simp
  have h3 := ((𝓡∂ 4).contMDiff (n := ∞)).comp (h1.comp h2)
  have h4 := contDiff_euclidean.1 (contMDiff_iff_contDiff.1 h3) 1
  have h5 : (fun t : ℝ => t * |t|) = fun t => ((𝓡∂ 4) (halfSpaceKink ((𝓡∂ 4).symm
      (EuclideanSpace.single (1 : Fin 4) t)))) 1 - t := funext fun t => by
    have h6 : ((𝓡∂ 4).symm (EuclideanSpace.single (1 : Fin 4) t)).1 = EuclideanSpace.single 1 t :=
      (𝓡∂ 4).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; simp)
    show t * |t| = (halfSpaceKink _).1 1 - t
    rw [coe_halfSpaceKink, h6]
    simp
  exact Published3.not_contDiff_mul_abs (h5 ▸ h4.sub contDiff_fun_id)

end Manifold

end
