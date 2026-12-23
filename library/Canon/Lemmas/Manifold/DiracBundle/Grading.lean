/-
The action of a grading on the sections of a Dirac bundle.
-/
import Canon.Lemmas.Manifold.DiracBundle.Twist

/-!
# Gradings and the Dirac operator

A grading of a Dirac bundle acts on the sections, and the Dirac operator anticommutes with it.

## Main definitions

* `Manifold.DiracBundle.IsGrading.sectionMap`: the action on sections.

## Main results

* `DiracBundle.IsGrading.dirac_sectionMap`: the Dirac operator anticommutes with the grading.
-/

open Bundle Matrix Module Set Filter
open scoped Manifold ContDiff Matrix Topology

noncomputable section

namespace Manifold.DiracBundle

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {U : FrameCover M} {κ : Type} [Fintype κ] [DecidableEq κ] {B : DiracBundle g U κ}
  {ε : Matrix κ κ ℂ} (h : B.IsGrading ε)
include h

/-- The coordinates of a graded family of vectors. -/
theorem IsGrading.coordIn_mulVec {i : U.Index} {x : M} (hx : x ∈ U.baseSet i)
    (ψ : M → κ → ℂ) : B.coordIn i (fun y => ε *ᵥ ψ y) x = ε *ᵥ B.coordIn i ψ x := by
  show B.coord i (U.indexAt x) x *ᵥ (ε *ᵥ ψ x) = ε *ᵥ (B.coord i (U.indexAt x) x *ᵥ ψ x)
  rw [mulVec_mulVec, mulVec_mulVec, (h.commute_coord i _ x ⟨hx, U.mem_baseSet_at x⟩).eq]

/-- The grading takes sections to sections. -/
theorem IsGrading.mem_sections {ψ : M → κ → ℂ} (hψ : ψ ∈ B.sections) :
    (fun y => ε *ᵥ ψ y) ∈ B.sections := fun i =>
  ((LinearMap.toContinuousLinearMap
    (ε.mulVecLin.restrictScalars ℝ)).contMDiff.comp_contMDiffOn (hψ i)).congr
    fun _ hy => h.coordIn_mulVec hy ψ

/-- The grading on sections. -/
def IsGrading.sectionMap : B.sections →ₗ[ℂ] B.sections where
  toFun ψ := ⟨fun y => ε *ᵥ ψ.1 y, h.mem_sections ψ.2⟩
  map_add' _ _ := Subtype.ext (funext fun _ => mulVec_add _ _ _)
  map_smul' c ψ := Subtype.ext (funext fun y => mulVec_smul ε c (ψ.1 y))

/-- The grading is an involution of the sections. -/
theorem IsGrading.sectionMap_sectionMap (ψ : B.sections) :
    h.sectionMap (h.sectionMap ψ) = ψ :=
  Subtype.ext (funext fun y => by
    show ε *ᵥ (ε *ᵥ ψ.1 y) = ψ.1 y
    rw [mulVec_mulVec, h.mul_self, one_mulVec])

/-- The covariant derivative commutes with the grading. -/
theorem IsGrading.nabla_mulVec {i : U.Index} {x : M} (hx : x ∈ U.baseSet i) {ψ : M → κ → ℂ}
    (hψ : ψ ∈ B.sections) (v : TangentSpace (𝓡 n) x) :
    B.nabla i (fun y => ε *ᵥ ψ y) x v = ε *ᵥ B.nabla i ψ x v := by
  set L : (κ → ℂ) →L[ℝ] κ → ℂ :=
    LinearMap.toContinuousLinearMap (ε.mulVecLin.restrictScalars ℝ)
  have hev : B.coordIn i (fun y => ε *ᵥ ψ y) =ᶠ[𝓝 x] L ∘ B.coordIn i ψ :=
    eventually_of_mem ((U.isOpen_baseSet i).mem_nhds hx) fun y hy => h.coordIn_mulVec hy ψ
  -- the derivatives as maps to the fibre, not to its tangent spaces at different points
  have h₁ : @Eq (TangentSpace (𝓡 n) x →L[ℝ] κ → ℂ)
      (mfderiv (𝓡 n) 𝓘(ℝ, κ → ℂ) (B.coordIn i fun y => ε *ᵥ ψ y) x)
      (mfderiv (𝓡 n) 𝓘(ℝ, κ → ℂ) (L ∘ B.coordIn i ψ) x) := hev.mfderiv_eq
  have h₂ : @Eq (TangentSpace (𝓡 n) x →L[ℝ] κ → ℂ)
      (mfderiv (𝓡 n) 𝓘(ℝ, κ → ℂ) (L ∘ B.coordIn i ψ) x)
      (L.comp (mfderiv (𝓡 n) 𝓘(ℝ, κ → ℂ) (B.coordIn i ψ) x)) :=
    (L.hasFDerivAt.hasMFDerivAt.comp x (B.mdifferentiableAt_coordIn hψ hx).hasMFDerivAt).mfderiv
  refine (congrArg₂ (· + ·)
    (congrArg (fun T : TangentSpace (𝓡 n) x →L[ℝ] κ → ℂ => T v) (h₁.trans h₂)) ?_).trans
      (mulVec_add ε _ _).symm
  rw [h.coordIn_mulVec hx, mulVec_mulVec, mulVec_mulVec, (h.commute_form i x hx v).eq]

/-- **The Dirac operator anticommutes with the grading.** -/
theorem IsGrading.dirac_sectionMap (ψ : B.sections) :
    B.diracOperator (h.sectionMap ψ) = -h.sectionMap (B.diracOperator ψ) := by
  refine Subtype.ext (funext fun x => ?_)
  have hx := U.mem_baseSet_at x
  show B.diracAt (U.indexAt x) (fun y => ε *ᵥ ψ.1 y) x = -(ε *ᵥ B.diracAt (U.indexAt x) ψ.1 x)
  simp only [diracAt, summand, LinearMap.mk₂_apply, mulVec_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h.nabla_mulVec hx ψ.2, mulVec_mulVec, mulVec_mulVec, ← neg_mulVec,
    h.anticommute_clifford _ x hx, neg_neg]

end Manifold.DiracBundle
