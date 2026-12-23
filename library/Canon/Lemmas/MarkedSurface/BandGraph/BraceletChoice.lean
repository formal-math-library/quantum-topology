/-
The element of a bracelet does not depend on the parametrisation of the loop.
-/
import Canon.Lemmas.FurtherTheory.MarkedSurface.BraceletValue
import Canon.MarkedSurface.BandGraph.CurveElement

/-!
# Bracelets and parametrisations

The bracelet `Brac_k ℓ` runs `k` times along a chosen parametrisation of the essential loop `ℓ`.
Any other parametrisation, in either direction, gives a closed loop with the same element.

## Main results

* `MarkedSurface.EssentialLoop.curveElement_bracelet`: the element of a bracelet.
-/

open scoped Manifold ContDiff
open ClusterAlgebra Cluster FurtherTheory

noncomputable section

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M}
  {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {S₀ : SemifieldSeed P F (Fin n)}
  (hS : IsBordered o M) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hT : Function.Injective T)
  (hTri : IsIdealTriangulation (Set.range T)) (R : Realisation o T) (hB : S₀.B = R.matrix)

/-- **The choice of the parametrisation is harmless.**  The bracelet `Brac_k ℓ` has the element of
the closed loop that runs `k` times along any parametrisation of the loop `ℓ`. -/
theorem EssentialLoop.curveElement_bracelet {ℓ : EssentialLoop (𝓡∂ 2) M}
    {ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})} (hζ : ℓ.IsParametrisation ζ) {k : ℕ}
    (hk : 1 ≤ k) :
    curveElement hS hbd hT hTri R hB (Sum.inl (Sum.inr (Sum.inr (ℓ.bracelet k), 0))) =
      curveElement hS hbd hT hTri R hB
        (Sum.inl (Sum.inr (Sum.inr (ζ.comp ⟨fun u => u ^ k, continuous_pow k⟩), 0))) := by
  obtain ⟨d, c, hc⟩ := ℓ.exists_runsAround R
  obtain ⟨x, s, a, -, -, h⟩ := exists_isLoopElement_pow hbd S₀ hc
  have key : ∀ ζ, ℓ.IsParametrisation ζ → curveElement hS hbd hT hTri R hB
      (Sum.inl (Sum.inr (Sum.inr (ζ.comp ⟨fun u => u ^ k, continuous_pow k⟩), 0))) = _ :=
    fun ζ hζ => (existsUnique_isCurveElement hS hbd hT hTri R hB _).unique
      (existsUnique_isCurveElement hS hbd hT hTri R hB _).exists.choose_spec
      ⟨hbd, (h ζ hζ).2 k hk⟩
  exact (key _ ℓ.exists_isParametrisation.choose_spec).trans (key ζ hζ).symm

end MarkedSurface
