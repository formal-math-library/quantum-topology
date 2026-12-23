/-
Existence of normalised Seifert invariants.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.Classification
import Canon.Lemmas.Manifold3.SeifertFibred.InvariantsUnique
import Canon.Lemmas.Surface.ClosedTypes.Classification

/-!
# Normalised Seifert invariants exist

* `Manifold3.SeifertFibration.existsUnique_normalised`: a closed connected oriented Seifert
  fibred manifold has exactly one normalised symbol.
-/

open scoped Manifold

namespace Manifold3

/-- Normalised invariants exist and are unique. -/
theorem SeifertFibration.existsUnique_normalised {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] (o : Manifold.Orientation (𝓡 3) M)
    (S : SeifertFibration M) :
    ∃! I : SeifertSymbol, I.IsNormalised ∧ S.HasInvariants o I := by
  have := S.t2Space_fibreSpace
  have : CompactSpace (Quotient S.fibres) := Quotient.compactSpace
  obtain ⟨_⟩ := S.nonempty_chartedSpace_fibreSpace
    (TopManifold.boundary_eq_empty_of_chartedSpace (n := 3))
  have : ConnectedSpace (Quotient S.fibres) :=
    S.fibreMk_surjective.connectedSpace S.continuous_fibreMk
  obtain ⟨r, V, hV, hpos⟩ := S.exists_tubeSystem o
  obtain ⟨σ, β, hσ, hβ, hnorm⟩ := SeifertFibration.exists_normalised_section hV hpos
  obtain ⟨ε, g, hB⟩ := Surface.exists_closedType (Quotient S.fibres)
  let I : SeifertSymbol :=
    ⟨β 0, ε, g, Finset.univ.val.map fun i : Fin r => ((V i.succ).α, β i.succ)⟩
  have hI : I.IsNormalised := fun x hx => by
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 (show x ∈ Finset.univ.val.map fun i : Fin r =>
      ((V i.succ).α, β i.succ) from hx)
    exact hnorm i
  have hinv : S.HasInvariants o I := ⟨hB, r, V, σ, β, hV, hpos, hσ, hβ, rfl, rfl⟩
  exact ⟨I, ⟨hI, hinv⟩, fun J hJ =>
    SeifertFibration.HasInvariants.unique hJ.1 hJ.2 hI hinv⟩

end Manifold3
