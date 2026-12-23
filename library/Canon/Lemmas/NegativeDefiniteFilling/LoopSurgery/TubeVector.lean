/-
The model vector space of a tube about a loop and its constant complex structures.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Determinant

/-!
# Vectors of a tube about a loop

The vectors of `ℝ³ × S¹` are pairs `(x, t)` of a vector of `ℝ³` and a number, the latter measured
by the angle.  Every unit vector `e` of `ℝ³` gives the constant complex structure
`(x, t) ↦ (e × x - t e, ⟪e, x⟫)`, which induces the product orientation.

## Main definitions

* `FloerAnalysis.LoopSurgery.Vec2`, `Vec3`, `Vec4`: short names for the Euclidean spaces.
* `FloerAnalysis.LoopSurgery.TubeVector`: the pairs `(x, t)`.
* `FloerAnalysis.LoopSurgery.tubeBasis`: their standard basis.
* `FloerAnalysis.LoopSurgery.IsPositiveTubeMap`: `(v, M v, w, M w)` is never negative.
* `FloerAnalysis.LoopSurgery.standardStructure`: the structure of a vector `e`.

## Main results

* `FloerAnalysis.LoopSurgery.standardStructure_sq`: it squares to `-1` for a unit vector.
-/

open Module Matrix
open scoped RealInnerProductSpace

noncomputable section

namespace FloerAnalysis.LoopSurgery

/-- The vectors of space. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The vectors of the plane. -/
abbrev Vec2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The vectors at a point of a four-manifold with boundary. -/
abbrev Vec4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The vectors of a tube about a loop. -/
abbrev TubeVector : Type := EuclideanSpace ℝ (Fin 3) × ℝ

/-- The standard basis of the vectors of a tube. -/
def tubeBasis : Basis (Fin 4) ℝ TubeVector :=
  ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.prod (Basis.singleton (Fin 1) ℝ)).reindex
    finSumFinEquiv

/-- The quadruples `(v, M v, w, M w)` are never negative. -/
def IsPositiveTubeMap (M : TubeVector →L[ℝ] TubeVector) : Prop :=
  ∀ v w, 0 ≤ tubeBasis.det ![v, M v, w, M w]

/-- The cross product of `ℝ³` in both variables. -/
def crossBilin :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.mk₂ ℝ (fun a b => WithLp.toLp 2 (crossProduct (R := ℝ) a.ofLp b.ofLp))
    (fun a a' b => by simp)
    (fun c a b => by simp)
    (fun a b b' => by simp)
    (fun c a b => by simp)

/-- The constant structure of a vector `e`: `(x, t) ↦ (e × x - t e, ⟪e, x⟫)`. -/
def standardStructure (e : EuclideanSpace ℝ (Fin 3)) : TubeVector →L[ℝ] TubeVector :=
  ContinuousLinearMap.prod
    ((crossBilin e).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ _ ℝ) -
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).smulRight e)
    ((innerSL ℝ e).comp (ContinuousLinearMap.fst ℝ _ ℝ))

@[simp] theorem crossBilin_ofLp (a b : EuclideanSpace ℝ (Fin 3)) :
    (crossBilin a b).ofLp = crossProduct (R := ℝ) a.ofLp b.ofLp := rfl

/-- The inner product of `ℝ³` in coordinates. -/
theorem inner_eq_dotProduct (a b : EuclideanSpace ℝ (Fin 3)) : ⟪a, b⟫ = a.ofLp ⬝ᵥ b.ofLp := by
  rw [dotProduct_comm]
  exact (EuclideanSpace.inner_eq_star_dotProduct a b).trans (by simp)

theorem standardStructure_apply (e : EuclideanSpace ℝ (Fin 3)) (v : TubeVector) :
    standardStructure e v = (crossBilin e v.1 - v.2 • e, ⟪e, v.1⟫) := by
  simp [standardStructure]

/-- The cross product with a vector is orthogonal to it. -/
@[simp] theorem inner_crossBilin_self (e x : EuclideanSpace ℝ (Fin 3)) :
    ⟪e, crossBilin e x⟫ = 0 := by
  rw [inner_eq_dotProduct, crossBilin_ofLp, dot_self_cross]

/-- A vector has zero cross product with itself. -/
@[simp] theorem crossBilin_self (e : EuclideanSpace ℝ (Fin 3)) : crossBilin e e = 0 := by
  ext i
  simp [crossBilin, cross_self]

/-- The double cross product. -/
theorem crossBilin_crossBilin (e x : EuclideanSpace ℝ (Fin 3)) :
    crossBilin e (crossBilin e x) = ⟪e, x⟫ • e - ⟪e, e⟫ • x := by
  rw [inner_eq_dotProduct e e, inner_eq_dotProduct e x]
  ext i
  fin_cases i <;> simp [crossBilin, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- **The structure of a unit vector squares to `-1`.** -/
theorem standardStructure_sq {e : EuclideanSpace ℝ (Fin 3)} (he : ‖e‖ = 1) (v : TubeVector) :
    standardStructure e (standardStructure e v) = -v := by
  have h1 : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  simp only [standardStructure_apply, map_sub, map_smul, crossBilin_self, crossBilin_crossBilin,
    smul_zero, sub_zero, h1, one_smul, inner_sub_right, real_inner_smul_right,
    inner_crossBilin_self, zero_sub, mul_one]
  refine Prod.ext ?_ rfl
  show ⟪e, v.1⟫ • e - v.1 - ⟪e, v.1⟫ • e = -v.1
  abel

/-- The structures depend continuously on the vector. -/
theorem continuous_standardStructure : Continuous standardStructure := by
  refine continuous_clm_apply.2 fun v => ?_
  simp only [standardStructure_apply]
  exact ((crossBilin.flip v.1).continuous_of_finiteDimensional.sub
    (continuous_id.const_smul v.2)).prodMk
    (continuous_id.inner continuous_const)

end FloerAnalysis.LoopSurgery
