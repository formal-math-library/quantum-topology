/-
The uniqueness of the tori of a smallest torus decomposition.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Assembly
import Canon.Manifold3.TorusDecomposition.Proofs.SmallModel
import Canon.Manifold3.TorusDecomposition.Statements

/-!
# Uniqueness of torus decompositions

## Main results

* `Manifold3.smoothAmbientIsotopic_of_fewest_tori_proved`: decompositions with the fewest tori
  are isotopic.
-/

open Manifold3
open scoped Manifold ContDiff

namespace Manifold3

/-- Two torus decompositions with the fewest tori are smoothly ambient isotopic.

Route: follows Hatcher's proof of Theorem 1.9, with these departures.  The annulus theorem, the
torus theorem and the classification of Seifert fibred pieces are not used.  The second family is
moved to cross the first in essential annuli
(`NormalSurfaces.TorusUniqueness.exists_isMovedTo_isReduced`); a piece with an essential annulus
has a fibration with its slope (`NormalSurfaces.TorusUniqueness.exists_hasSlope`), for Hatcher's
Lemma 1.14 and his fact that an atoroidal piece with an annulus is Seifert fibred, so a crossed
torus could be left out (`NormalSurfaces.TorusUniqueness.disjoint_of_isReduced`).  Hatcher's
vertical tori and annuli in Seifert pieces are replaced by annuli from actions of the fundamental
group on trees (`NormalSurfaces.TorusUniqueness.exists_essentialAnnulus_of_injective`); with them
disjoint families have parallel tori (`NormalSurfaces.TorusUniqueness.exists_matching_step`),
which a smooth isotopy slides together
(`NormalSurfaces.TorusUniqueness.exists_isMovedTo_of_parallel`).  That the boundary consists
of tori is not used: the pieces the argument works in are Seifert fibred, or have the group of one
boundary torus, so they are toral
(`NormalSurfaces.TorusUniqueness.IsBorderedPiece.isToralPiece_of_seifertFibration`).
Manifolds in any universe are
brought to `Type` (`NormalSurfaces.TorusUniqueness.exists_carried_of_smallModel`). -/
theorem smoothAmbientIsotopic_of_fewest_tori_proved
    (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [ConnectedSpace M] (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (_hbd : ∀ x ∈ (𝓡∂ 3).boundary M,
      Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary M) x) ≃ₜ Circle × Circle))
    (𝒯 𝒯' : Set (Set M)) (h : IsTorusDecomposition (𝓡∂ 3) 𝒯)
    (h' : IsTorusDecomposition (𝓡∂ 3) 𝒯')
    (hleast : ∀ 𝒮 : Set (Set M), IsTorusDecomposition (𝓡∂ 3) 𝒮 → 𝒯.ncard ≤ 𝒮.ncard)
    (hleast' : ∀ 𝒮 : Set (Set M), IsTorusDecomposition (𝓡∂ 3) 𝒮 → 𝒯'.ncard ≤ 𝒮.ncard) :
    ∃ g : ↥(⋃₀ 𝒯) → M, Knot.SmoothAmbientIsotopic (𝓡∂ 3) Subtype.val g ∧
      Set.range g = ⋃₀ 𝒯' :=
  NormalSurfaces.TorusUniqueness.exists_carried_of_smallModel
    (fun _ _ _ _ _ _ _ _ hM hirr _ _ h h' hleast hleast' =>
      NormalSurfaces.TorusUniqueness.carried_of_minimal hM hirr h h' hleast hleast')
    M hM hirr 𝒯 𝒯' h h'
    (fun 𝒮 hs h𝒮 => (hleast 𝒮 h𝒮).not_gt
      (Set.ncard_lt_ncard hs (NormalSurfaces.TorusFamily.finite h)))
    (fun 𝒮 hs h𝒮 => (hleast' 𝒮 h𝒮).not_gt
      (Set.ncard_lt_ncard hs (NormalSurfaces.TorusFamily.finite h')))

end Manifold3
