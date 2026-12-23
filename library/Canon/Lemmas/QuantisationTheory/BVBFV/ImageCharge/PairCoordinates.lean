/-
Coordinates of pairs of points with their heights.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.PieceCoordinates
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.CollarPoints
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# Coordinates of pairs of points

Maps of the two points into normed spaces, joined by a linear map, give coordinates of pairs whose
vectors are those of the two maps joined by it; forms in coordinates of two points are evaluated
on vectors there by the differentials of the points.

## Main definitions

* `QuantisationTheory.BVBFV.pairHeightMap`: coordinates and two heights, sorted.

## Main results

* `QuantisationTheory.BVBFV.mfderiv_clm_comp_prodMap`: the vectors.
* `QuantisationTheory.BVBFV.piecePairForm_apply_eq`: the evaluation.

This file contains lemmas and auxiliary definitions only.
-/

open Module Set Filter Function
open QuantisationTheory.BVBFV.CrossPropagator
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- Two coordinates with two heights as one coordinate with two heights. -/
def pairHeightMap {X A B : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] (e : X ≃L[ℝ] A × B) :
    (A × ℝ) × (B × ℝ) →L[ℝ] X × (Fin 2 → ℝ) :=
  ((e.symm : A × B →L[ℝ] X).comp
      (((ContinuousLinearMap.fst ℝ A ℝ).comp (ContinuousLinearMap.fst ℝ (A × ℝ) (B × ℝ))).prod
        ((ContinuousLinearMap.fst ℝ B ℝ).comp (ContinuousLinearMap.snd ℝ (A × ℝ) (B × ℝ))))).prod
    (ContinuousLinearMap.pi
      ![(ContinuousLinearMap.snd ℝ A ℝ).comp (ContinuousLinearMap.fst ℝ (A × ℝ) (B × ℝ)),
        (ContinuousLinearMap.snd ℝ B ℝ).comp (ContinuousLinearMap.snd ℝ (A × ℝ) (B × ℝ))])

/-- Its values. -/
@[simp] theorem pairHeightMap_apply {X A B : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (e : X ≃L[ℝ] A × B) (z : (A × ℝ) × (B × ℝ)) :
    pairHeightMap e z = (e.symm (z.1.1, z.2.1), ![z.1.2, z.2.2]) :=
  Prod.ext rfl (funext fun i => by fin_cases i <;> rfl)

section Vectors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {F F' Y : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **The vectors of coordinates of pairs.** -/
theorem mfderiv_clm_comp_prodMap (A : F × F' →L[ℝ] Y) {f : M → F} {g : M' → F'} {x : M × M'}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f x.1) (hg : MDifferentiableAt I' 𝓘(ℝ, F') g x.2)
    (v : E × E') :
    mfderiv (I.prod I') 𝓘(ℝ, Y) (fun y => A (f y.1, g y.2)) x v =
      A (mfderiv I 𝓘(ℝ, F) f x.1 v.1, mfderiv I' 𝓘(ℝ, F') g x.2 v.2) := by
  have h1 : MDifferentiableAt (I.prod I') 𝓘(ℝ, F) (fun y : M × M' => f y.1) x :=
    hf.comp x mdifferentiableAt_fst
  have h2 : MDifferentiableAt (I.prod I') 𝓘(ℝ, F') (fun y : M × M' => g y.2) x :=
    hg.comp x mdifferentiableAt_snd
  have hp : MDifferentiableAt (I.prod I') 𝓘(ℝ, F × F') (fun y : M × M' => (f y.1, g y.2)) x :=
    h1.prodMk_space h2
  rw [show (fun y : M × M' => A (f y.1, g y.2)) = A ∘ fun y => (f y.1, g y.2) from rfl,
    mfderiv_comp x A.differentiableAt.mdifferentiableAt hp, mfderiv_eq_fderiv,
    ContinuousLinearMap.fderiv]
  refine congrArg A ((mfderiv_prodMk_space_apply h1 h2 v).trans (Prod.ext ?_ ?_))
  · rw [show (fun y : M × M' => f y.1) = f ∘ Prod.fst from rfl,
      mfderiv_comp x hf mdifferentiableAt_fst, mfderiv_fst]
    rfl
  · rw [show (fun y : M × M' => g y.2) = g ∘ Prod.snd from rfl,
      mfderiv_comp x hg mdifferentiableAt_snd, mfderiv_snd]
    rfl

end Vectors

variable {n k : ℕ} {Q₁ Q₂ : PolarisedManifold n}

/-- **A form in coordinates of two points on vectors there.** -/
theorem piecePairForm_apply_eq
    (η : (z : Q₁.M × Q₂.M) →
      TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z [⋀^Fin k]→L[ℝ] ℝ)
    {x₀ : Q₁.M} {Φ : PointVector n → PointVector n} {y₀ : Q₂.M}
    {Ψ : PointVector n → PointVector n} {u w : PointVector n} {x : Q₁.M} {y : Q₂.M}
    (hx : (extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ u) = x)
    (hy : (extChartAt (𝓡∂ (n + 1)) y₀).symm (Ψ w) = y) {E E' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] (A : E →L[ℝ] PointVector n)
    (B : E' →L[ℝ] PointVector n) (v : Fin k → E × E') {du : E → PointVector n}
    {dw : E' → PointVector n} (hA : ∀ a, collarTangent x₀ Φ u (du a) = A a)
    (hB : ∀ a, collarTangent y₀ Ψ w (dw a) = B a) :
    piecePairForm η x₀ Φ y₀ Ψ (u, w) (fun i => (du (v i).1, dw (v i).2)) =
      (show (PointVector n × PointVector n) [⋀^Fin k]→L[ℝ] ℝ from η (x, y)).compContinuousLinearMap
        (A.prodMap B) v := by
  subst hx hy
  refine congrArg (show (PointVector n × PointVector n) [⋀^Fin k]→L[ℝ] ℝ from η _)
    (funext fun i => Prod.ext (hA _) (hB _))

end QuantisationTheory.BVBFV

end
