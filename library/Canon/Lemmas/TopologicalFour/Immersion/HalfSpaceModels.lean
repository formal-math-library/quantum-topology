/-
Model surfaces in the half-space of dimension four.
-/
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Model surfaces in the half-space of dimension four

Maps into the half-space `{y | 0 ≤ y 0}` of `ℝ⁴` are differentiated through the inclusion in
`ℝ⁴`.  The Whitney sphere `(x, y, z) ↦ (1 + i z) (x, y)` of `ℂ²`, moved into the interior of the
half-space, is an immersed sphere with a single double point, the image of the two poles.

* `TopologicalFour.HalfSpaceModels.whitneySphere`: the Whitney sphere in the half-space.
* `TopologicalFour.HalfSpaceModels.northPole`, `southPole`: the points of its double point.
-/

open scoped Manifold ContDiff
open Function

noncomputable section

namespace TopologicalFour.HalfSpaceModels

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {A : Type*} [TopologicalSpace A] [ChartedSpace H A]

/-- A map into the half-space that is smooth into `ℝ⁴` is smooth. -/
theorem contMDiff_of_val {f : A → EuclideanHalfSpace 4}
    (hf : ContMDiff I (𝓡 4) ∞ fun x => (f x).1) : ContMDiff I (𝓡∂ 4) ∞ f := by
  have h : f = (𝓡∂ 4).symm ∘ fun x => (f x).1 := funext fun x => ((𝓡∂ 4).left_inv (f x)).symm
  rw [h]
  exact (𝓡∂ 4).contMDiffOn_symm.comp_contMDiff hf fun x => Set.mem_range_self (f x)

/-- The differential of a map into the half-space is that of its composite with the inclusion. -/
theorem hasMFDerivAt_of_val {f : A → EuclideanHalfSpace 4} {a : A}
    {L : E →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hf : HasMFDerivAt I (𝓡 4) (fun x => (f x).1) a L) : HasMFDerivAt I (𝓡∂ 4) f a L := by
  refine ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.2 hf.1, ?_⟩
  refine hf.2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_) ?_ <;>
    simp [writtenInExtChartAt, extChartAt, chartAt_self_eq]

/-- The boundary of the half-space is the hyperplane `y 0 = 0`. -/
theorem isBoundaryPoint_iff {n : ℕ} [NeZero n] (y : EuclideanHalfSpace n) :
    (𝓡∂ n).IsBoundaryPoint y ↔ y.1 0 = 0 := by
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  simp [extChartAt, eq_comm, chartAt_self_eq]

/-- The differential at every point of a map of the half-plane into the half-space given by a
linear map of the ambient spaces is that linear map. -/
theorem hasMFDerivAt_linear {f : EuclideanHalfSpace 2 → EuclideanHalfSpace 4}
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (hf : ∀ p, (f p).1 = L p.1)
    (p : EuclideanHalfSpace 2) : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 4) f p L := by
  refine hasMFDerivAt_of_val ?_
  rw [show (fun x => (f x).1) = L ∘ (𝓡∂ 2) from funext hf]
  exact (L.hasMFDerivAt).comp p (𝓡∂ 2).hasMFDerivAt

/-- A map of the half-plane into the half-space given by a linear map is smooth. -/
theorem contMDiff_linear {f : EuclideanHalfSpace 2 → EuclideanHalfSpace 4}
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (hf : ∀ p, (f p).1 = L p.1) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 4) ∞ f := by
  refine contMDiff_of_val ?_
  rw [show (fun x => (f x).1) = L ∘ (𝓡∂ 2) from funext hf]
  exact L.contMDiff.comp (𝓡∂ 2).contMDiff

end General

section Whitney

/-- The dimension of `ℝ³`, as the instance Mathlib's lemmas on the sphere ask for. -/
theorem fact_finrank : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_finrank

/-- The unit sphere of `ℝ³`. -/
abbrev Sphere : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The polynomial map `(x, y, z) ↦ (2 + x, xz, y, yz)`. -/
def whitneyMap (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[2 + p 0, p 0 * p 2, p 1, p 1 * p 2]

/-- The differential of `whitneyMap` at `p`. -/
def whitneyDeriv (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => !₂[u 0, p 0 * u 2 + p 2 * u 0, u 1, p 1 * u 2 + p 2 * u 1]
      map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c u => by ext i; fin_cases i <;> simp <;> ring }

theorem whitneyDeriv_apply (p u : EuclideanSpace ℝ (Fin 3)) :
    whitneyDeriv p u = !₂[u 0, p 0 * u 2 + p 2 * u 0, u 1, p 1 * u 2 + p 2 * u 1] := rfl

theorem hasFDerivAt_whitneyMap (p : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt whitneyMap (whitneyDeriv p) p := by
  have h : ∀ j : Fin 3, HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) => u j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · exact ((h 0).const_add 2).congr_fderiv (by ext u; simp [whitneyDeriv_apply])
  · exact ((h 0).mul (h 2)).congr_fderiv (by ext u; simp [whitneyDeriv_apply])
  · exact (h 1).congr_fderiv (by ext u; simp [whitneyDeriv_apply])
  · exact ((h 1).mul (h 2)).congr_fderiv (by ext u; simp [whitneyDeriv_apply])

theorem sq_le_one (s : Sphere) (i : Fin 3) : ((s : EuclideanSpace ℝ (Fin 3)) i) ^ 2 ≤ 1 := by
  have h : ‖(s : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.1 s.2
  have h' := PiLp.norm_apply_le (s : EuclideanSpace ℝ (Fin 3)) i
  rw [h, Real.norm_eq_abs] at h'
  exact (sq_le_one_iff_abs_le_one _).2 h'

theorem one_le_whitneyMap_zero (s : Sphere) : 1 ≤ whitneyMap s 0 := by
  have := sq_le_one s 0
  simp [whitneyMap]
  nlinarith

/-- The Whitney sphere, moved into the interior of the half-space. -/
def whitneySphere (s : Sphere) : EuclideanHalfSpace 4 :=
  ⟨whitneyMap s, le_trans zero_le_one (one_le_whitneyMap_zero s)⟩

/-- The pole `(0, 0, 1)`. -/
def northPole : Sphere := ⟨!₂[0, 0, 1], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]⟩

/-- The pole `(0, 0, -1)`. -/
def southPole : Sphere := ⟨!₂[0, 0, -1], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]⟩

theorem sum_sq_eq_one (s : Sphere) :
    (s : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (s : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
      (s : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
  have h : ‖(s : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.1 s.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at h
  simpa [sq_abs] using h

theorem northPole_ne_southPole : northPole ≠ southPole := by
  intro h
  have := congrArg (fun s : Sphere => (s : EuclideanSpace ℝ (Fin 3)) 2) h
  simp [northPole, southPole] at this
  norm_num at this

/-- The only double point of the Whitney sphere is the image of the two poles. -/
theorem whitneySphere_eq_iff (s t : Sphere) :
    whitneySphere s = whitneySphere t ↔
      s = t ∨ (s = northPole ∧ t = southPole) ∨ (s = southPole ∧ t = northPole) := by
  constructor
  · intro h
    have h' := congrArg Subtype.val h
    have e0 : (s : EuclideanSpace ℝ (Fin 3)) 0 = (t : EuclideanSpace ℝ (Fin 3)) 0 := by
      simpa [whitneySphere, whitneyMap] using congrArg (fun v => v 0) h'
    have e1 : (s : EuclideanSpace ℝ (Fin 3)) 1 = (t : EuclideanSpace ℝ (Fin 3)) 1 := by
      simpa [whitneySphere, whitneyMap] using congrArg (fun v => v 2) h'
    have e01 := congrArg (fun v => v 1) h'
    have e11 := congrArg (fun v => v 3) h'
    simp [whitneySphere, whitneyMap] at e01 e11
    rw [← e0] at e01
    rw [← e1] at e11
    by_cases hz : (s : EuclideanSpace ℝ (Fin 3)) 2 = (t : EuclideanSpace ℝ (Fin 3)) 2
    · left
      refine Subtype.ext ?_
      ext i
      fin_cases i <;> assumption
    · have hx : (s : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by
        by_contra hne; exact hz (mul_left_cancel₀ hne e01)
      have hy : (s : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by
        by_contra hne; exact hz (mul_left_cancel₀ hne e11)
      have hs := sum_sq_eq_one s
      have ht := sum_sq_eq_one t
      rw [← e0, ← e1] at ht
      simp [hx, hy] at hs ht
      right
      rcases hs with hs | hs <;> rcases ht with ht | ht <;> rw [hs, ht] at hz
      · exact absurd rfl hz
      · left
        constructor <;> refine Subtype.ext ?_ <;> ext i <;> fin_cases i <;>
          simp [northPole, southPole, ← e0, ← e1, hx, hy, hs, ht]
      · right
        constructor <;> refine Subtype.ext ?_ <;> ext i <;> fin_cases i <;>
          simp [northPole, southPole, ← e0, ← e1, hx, hy, hs, ht]
      · exact absurd rfl hz
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    all_goals
      refine Subtype.ext ?_
      ext i
      fin_cases i <;> simp [whitneySphere, whitneyMap, northPole, southPole]

/-- The differential of the inclusion of the sphere. -/
def inclusionDeriv (s : Sphere) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  mvfderiv (𝓡 2) (Subtype.val : Sphere → EuclideanSpace ℝ (Fin 3)) s

theorem injective_inclusionDeriv (s : Sphere) : Injective (inclusionDeriv s) :=
  injective_mvfderiv_subtypeVal_sphere s

theorem mem_range_inclusionDeriv_iff (s : Sphere) (v : EuclideanSpace ℝ (Fin 3)) :
    (∃ u, inclusionDeriv s u = v) ↔ inner ℝ (s : EuclideanSpace ℝ (Fin 3)) v = 0 := by
  have h := range_mvfderiv_subtypeVal (n := 2) s
  rw [← Submodule.mem_orthogonal_singleton_iff_inner_right, ← h]
  rfl

theorem contMDiff_whitneySphere : ContMDiff (𝓡 2) (𝓡∂ 4) ∞ whitneySphere := by
  refine contMDiff_of_val (ContDiff.comp_contMDiff (g := whitneyMap) ?_ contMDiff_coe_sphere)
  have h : ∀ j : Fin 3, ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin 3) => u j := fun j =>
    contDiff_piLp_apply 2
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · exact contDiff_const.add (h 0)
  · exact (h 0).mul (h 2)
  · exact h 1
  · exact (h 1).mul (h 2)

theorem hasMFDerivAt_whitneySphere (s : Sphere) :
    HasMFDerivAt (𝓡 2) (𝓡∂ 4) whitneySphere s ((whitneyDeriv s).comp (inclusionDeriv s)) :=
  hasMFDerivAt_of_val ((hasFDerivAt_whitneyMap _).hasMFDerivAt.comp s
    ((contMDiff_coe_sphere (n := 2) (m := ∞) s).mdifferentiableAt (by simp)).hasMFDerivAt)

end Whitney

end TopologicalFour.HalfSpaceModels
