/-
The homeomorphism problem from the piece problem, with the decompositions along discs.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Assembly
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.CodeMatch
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.DatumExistence

/-!
# The homeomorphism problem with decompositions along discs

Every listed Haken manifold has a searchable decomposition along discs, whose coded pieces are
pieces, and manifolds whose codes match are homeomorphic.  So homeomorphism of Haken manifolds is
decidable once homeomorphic manifolds have matching codes and signed homeomorphism of pieces has
refutations.

## Main results

* `LowDimensionalTopology.exists_algorithm_haken_homeomorphic_of_refuter`.
-/

open Manifold3

namespace LowDimensionalTopology

/-- **Homeomorphism of Haken manifolds is decidable when homeomorphic ones have matching codes and
the piece problem has refutations.** -/
theorem exists_algorithm_haken_homeomorphic_of_refuter
    (hforward : ∀ c d D E, IsTopologicalHaken (tetrahedraSpace c) →
      IsTopologicalHaken (tetrahedraSpace d) → DiscDatum.isDecomposition c D = true →
      DiscDatum.isDecomposition d E = true →
      Nonempty (tetrahedraSpace c ≃ₜ tetrahedraSpace d) →
        ColouredCode.IsMatched RecolouredHomeo (DiscDatum.code D) (DiscDatum.code E))
    (hrefute : ∃ (κ : Type) (_ : Primcodable κ)
      (refute : (PieceInput × PieceInput) × Bool → κ → Bool), Primrec₂ refute ∧
      (∀ x y e a, IsPiece x → IsPiece y → refute ((x, y), e) a = true → ¬ SignedHomeo x y e) ∧
      ∀ x y e, IsPiece x → IsPiece y → ¬ SignedHomeo x y e →
        ∃ a, refute ((x, y), e) a = true) :
    ∃ f : (ℕ × List (List ℕ)) × (ℕ × List (List ℕ)) →. Bool, Partrec f ∧
      ∀ c₁ c₂ : ℕ × List (List ℕ), IsTopologicalHaken (tetrahedraSpace c₁) →
        IsTopologicalHaken (tetrahedraSpace c₂) →
        ∃ b : Bool, b ∈ f (c₁, c₂) ∧
          (b = true ↔ Nonempty (tetrahedraSpace c₁ ≃ₜ tetrahedraSpace c₂)) := by
  obtain ⟨κ, _, refute, href, hsound, hcomplete⟩ := hrefute
  exact exists_algorithm_haken_homeomorphic_of_coloured_pieces
    DiscDatum.computable_isDecomposition DiscDatum.computable_code href
    (fun _ hl hc => DiscDatum.exists_isDecomposition hl hc)
    (fun _ _ hc hD _ hx => DiscDatum.isPiece_of_mem_code hc hD
      (DiscDatum.isTopologicalManifold_list hc hD) hx)
    (fun c d D E hc hd hD hE => ⟨hforward c d D E hc hd hD hE,
      DiscDatum.nonempty_homeomorph_of_isMatched hc hd hD hE⟩)
    hsound hcomplete

end LowDimensionalTopology
