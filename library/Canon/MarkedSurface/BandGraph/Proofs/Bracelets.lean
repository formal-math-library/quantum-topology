/-
Bracelets are a unitriangular change of bangles.
-/
import Canon.Lemmas.FurtherTheorems.LoopPositivity.BraceletBasis

/-!
# From the bangles to the bracelets

The bracelet element of a collection is its bangle element plus an integer combination of the
bangle elements of smaller collections, so one family is a basis of a submodule exactly when the
other is.

## Main results

* `MarkedSurface.braceletElement_basis`: the bracelets from the bangles.
-/

open Polynomial
open scoped Manifold

namespace MarkedSurface

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {M : Finset S}

/-- **The bracelets are a basis where the bangles are**: if the bangle elements are independent
over `K` and span `A`, the bracelet elements with every `Y = 1` lie in `A`, are independent and
span it. -/
theorem braceletElement_basis {K F : Type*} [CommRing K] [Nontrivial K] [CommRing F] [Algebra K F]
    (a : Arc I M → F) (u Y : EssentialLoop I M → F) (hY : ∀ ℓ, Y ℓ = 1) {A : Submodule K F}
    (hind : LinearIndependent K (CompatibleCollection.bangleProd a u))
    (hspan : Submodule.span K (Set.range (CompatibleCollection.bangleProd a u)) = A) :
    (∀ μ, CompatibleCollection.braceletProd a u Y μ ∈ A) ∧
      LinearIndependent K (CompatibleCollection.braceletProd a u Y) ∧
      Submodule.span K (Set.range (CompatibleCollection.braceletProd a u Y)) = A := by
  obtain ⟨h1, h2⟩ := FurtherTheorems.LoopPositivity.basis_of_bangleProd a u
    (fun ℓ k => (dickson 1 (Y ℓ) k).eval (u ℓ))
    (fun ℓ k hk => ⟨1, Chebyshev.C K k, Chebyshev.monic_C_natCast K hk,
      Chebyshev.natDegree_C_natCast K k, by simp [hY, dickson_one_one_eq_chebyshev_C]⟩) hind
  exact ⟨fun μ => hspan ▸ h2 ▸ Submodule.subset_span ⟨μ, rfl⟩, h1, h2.trans hspan⟩

end MarkedSurface
