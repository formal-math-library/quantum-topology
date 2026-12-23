/-
The mapping class group of a surface with one boundary circle as a stabiliser.
-/
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.Kernel
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.Realisation

/-!
# The mapping class group as the stabiliser of the surface relator

In genus at least two the marked action is injective, and its image is the stabiliser of the
surface relator, so a marking identifies the two groups.

## Main results

* `StableMappingClass.exists_modEquiv`
-/

open Set Function
open scoped Manifold ContDiff
open FundamentalGroup
open Surface (surfaceRelator)
open Surface.Johnson (wordStabilizer)

noncomputable section

namespace StableMappingClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {g : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S}

/-- **The bridge.**  In genus at least two a marking which takes the boundary circle to the relator
or its inverse identifies the mapping class group with the stabiliser of the relator. -/
theorem exists_modEquiv (hS : Surface.IsOfType S g 1 0) (hg : 2 ≤ g) {x₀ : S}
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) (μ : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g))
    (c : C(Circle, S)) (hc : c 1 = x₀) (hci : Injective c)
    (hrange : range c = (𝓡∂ 2).boundary S) {ε : ℤˣ}
    (hμ : μ (fromPath (Path.Homotopic.Quotient.mk ((circleLoop c).cast hc.symm hc.symm))) =
      surfaceRelator g ^ (ε : ℤ)) :
    ∃ e : Surface.Mod o (∅ : Set S) ≃* wordStabilizer g,
      ∀ φ, (e φ).1 = markedAction hx₀ μ φ := by
  have := hS.compactSpace
  exact ⟨(MonoidHom.ofInjective (injective_markedAction hS hg hx₀ μ)).trans
    (MulEquiv.subgroupCongr (range_markedAction hS (by omega) hx₀ μ c hc hci hrange hμ)),
    fun _ => rfl⟩

end StableMappingClass
