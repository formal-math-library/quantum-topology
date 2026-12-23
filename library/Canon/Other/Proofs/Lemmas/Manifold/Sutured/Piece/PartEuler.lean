import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.Region
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Parts
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerComponents

/-!
# The parts of the edge have Euler characteristics

Each part of the edge is a compact surface with boundary, so it has finitely many components, and
each of them has an Euler characteristic.

## Main results

* `Canon.Sutured.Piece.exists_hasEulerChar_rPlus`
* `Canon.Sutured.Piece.exists_hasEulerChar_rMinus`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

private theorem exists_hasEulerChar_of_part (hN : IsOrientableManifold 3 N) (P : Piece N)
    {A : Set N} (hA : A = P.rPlus ∨ A = P.rMinus) (hc : IsCompact A)
    (hM : IsTopologicalManifoldWithBoundary 2 A) : ∃ χ, HasEulerChar A χ := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 hc
  have := hM.locallyPathConnectedSpace
  have hfin : (range (connectedComponent : A → Set A)).Finite := by
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (connectedComponent : A → Set A)
      (fun _ => isOpen_connectedComponent) fun x _ => mem_iUnion.2 ⟨x, mem_connectedComponent⟩
    refine (s.finite_toSet.image connectedComponent).subset ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hs (mem_univ x))
    exact ⟨y, hy, connectedComponent_eq hxy⟩
  obtain ⟨χ, hχ, -⟩ := exists_hasEulerChar_of_components hfin (fun _ => 2) fun x => by
    obtain ⟨g, hg⟩ := exists_hasEulerChar_part hN hA x.2
    exact ⟨_, hg.of_homeomorph ((Homeomorph.setCongr (connectedComponentIn_eq_image x.2)).trans
      (IsEmbedding.subtypeVal.homeomorphImage _).symm), by omega⟩
  exact ⟨χ, hχ⟩

/-- `R₊` has an Euler characteristic. -/
theorem exists_hasEulerChar_rPlus (hN : IsOrientableManifold 3 N) (P : Piece N) :
    ∃ χ, HasEulerChar P.rPlus χ :=
  exists_hasEulerChar_of_part hN P (Or.inl rfl) P.isCompact_rPlus
    P.isTopologicalManifoldWithBoundary_rPlus.1

/-- `R₋` has an Euler characteristic. -/
theorem exists_hasEulerChar_rMinus (hN : IsOrientableManifold 3 N) (P : Piece N) :
    ∃ χ, HasEulerChar P.rMinus χ :=
  exists_hasEulerChar_of_part hN P (Or.inr rfl) P.isCompact_rMinus
    P.isTopologicalManifoldWithBoundary_rMinus.1

end Canon.Sutured.Piece

end
