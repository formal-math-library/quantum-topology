/-
The intersection form of a closed surface on the classes of two transverse circles.
-/
import Canon.Lemmas.Surface.CurveIntersection.BandMap
import Canon.Lemmas.Surface.CurveIntersection.DualClass

/-!
# Intersection numbers of circles in singular homology

On a closed Riemann surface the intersection form of singular homology, defined with the cup product
and Poincaré duality, takes on the classes of two transverse embedded circles the number of their
crossings, counted with sign.

## Main results

* `Surface.CurveIntersection.apply_curveClass_curveClass`: the value of the form.
-/

open Manifold HeegaardFloer FloerAnalysis FloerTheory.AbsoluteGrading AlgebraicTopology
open StandardForms.Blanchfield (curveClass)
open scoped Manifold ContDiff

noncomputable section

namespace Surface.CurveIntersection

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {o : Manifold.Orientation 𝓘(ℝ, ℂ) S}

/-- **The intersection form counts crossings.**  On the classes of two transverse circles of a
closed Riemann surface it takes their algebraic intersection number. -/
theorem apply_curveClass_curveClass {g : ℕ} (hS : IsOfType S g 0 0) (ho : ∀ x, o.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
    (hQ : IsHomologyIntersectionForm o Q) {γ δ : Circle → S}
    (hγ : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ) (hδ : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ)
    (htr : ∀ s t, γ s = δ t → crossingSign γ δ s t ≠ 0) :
    Q (curveClass (circleMap hγ)) (curveClass (circleMap hδ)) = algebraicIntersection γ δ := by
  have := hS.compactSpace
  obtain ⟨G, q, hG, hG0, hpos, hq, hq', hdual⟩ := exists_bandMap hγ
  obtain ⟨μ, hμ, -⟩ := hQ.1
  rw [apply_eq_eval hQ hμ (circleCocycle q)
      (isCapClass_curveClass ho hS hμ hμ.boundary_eq_zero hγ hG hG0 hpos hq hq'),
    singularCocycleEval_circleCocycle, ← hdual δ hδ htr]
  rfl

end Surface.CurveIntersection

end
