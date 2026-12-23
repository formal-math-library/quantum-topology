/-
Tubes of framed surfaces in a covering of a 4-manifold.
-/
import Canon.Lemmas.TopologicalTheories.CG.Piece.SurfaceLifts
import Canon.Lemmas.TopologicalTheories.CG.Piece.TubeSheets
import Canon.Lemmas.Knot.Solvable.SurfaceInterior
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.TopManifold.Orientation

/-!
# Lifted tubes of framed surfaces

A framed surface of a 4-manifold whose loops are products of commutators has a tube in the
interior which lifts to the infinite cyclic covering.  The lemma takes any term of the derived
series, and any covering to which the maps with loops in that term lift.

## Main results

* `MixedLemmas.HalfSolvable.exists_lifted_tube`: the tube and its lift.
-/

open Set Topology TopManifold

noncomputable section

namespace MixedLemmas.HalfSolvable

/-- **The lifted tube of a framed surface** with loops in a term of the derived series, as a map to
the interior of the covering. -/
theorem exists_lifted_tube {E W : Type} [TopologicalSpace E] [TopologicalSpace W] {n : ℕ}
    (hW : IsOpen (manifoldInterior (2 + 2) W)) {p : C(E, W)}
    {π : C(↥(manifoldInterior (2 + 2) E), ↥(manifoldInterior (2 + 2) W))}
    (hπ : IsLocalHomeomorph π) (hπp : ∀ e, (π e : W) = p e)
    (hint : ∀ e, p e ∈ manifoldInterior (2 + 2) W → e ∈ manifoldInterior (2 + 2) E)
    (hlift : ∀ (T : Type) [TopologicalSpace T] [PathConnectedSpace T] [LocallyPathConnectedSpace T]
      (f : C(T, W)) (s : T),
        (FundamentalGroup.map f s).range ≤ derivedSeries (FundamentalGroup W (f s)) n →
          ∃ F : C(T, E), p.comp F = f)
    {S : Set W} (hS : IsFramedDerivedSurface n S) :
    CompactSpace S ∧ ∃ (ν : C(S × Framing.Plane, ↥(manifoldInterior (2 + 2) W)))
      (νE : C(S × Framing.Plane, ↥(manifoldInterior (2 + 2) E))),
      IsOpenEmbedding ν ∧ IsOpenEmbedding νE ∧ (∀ q, π (νE q) = ν q) ∧
        ∀ s, (ν (s, 0) : W) = s := by
  have hSV : ∀ s ∈ S, s ∈ manifoldInterior (2 + 2) W := fun s hs =>
    IsFramedSurface.subset_compl_boundary hS hs
  obtain ⟨⟨g, hg⟩, ⟨ν₀, hν₀, h0⟩, hN⟩ := hS
  have := hg.connectedSpace
  have := hg.compactSpace
  have : LocallyPathConnectedSpace S := hg.isTopologicalManifold.locallyPathConnectedSpace
  have : PathConnectedSpace S := hg.isTopologicalManifold.pathConnectedSpace
  refine ⟨hg.compactSpace, ?_⟩
  obtain ⟨ν, hν, hν0, hνV⟩ := FarTopology.CG.exists_tube_subset hν₀ hW fun s => by
    rw [h0]
    exact hSV s s.2
  obtain ⟨s₀⟩ := (inferInstance : Nonempty S)
  -- the loops of the tube are those of the core
  have hmap : ∀ f : C(↥S, W), (∀ y, f y = y) →
      (FundamentalGroup.map f s₀).range ≤ derivedSeries (FundamentalGroup W (f s₀)) n := by
    intro f hf
    obtain rfl : f = ⟨Subtype.val, continuous_subtype_val⟩ := ContinuousMap.ext hf
    exact hN s₀
  have hloop : (FundamentalGroup.map ν (s₀, 0)).range ≤
      derivedSeries (FundamentalGroup W (ν (s₀, 0))) n :=
    FarTopology.CG.range_map_tube_le ν s₀ 0 fun γ =>
      hmap (ν.comp ⟨fun y => (y, 0), by fun_prop⟩) (fun y => (hν0 y).trans (h0 y))
        ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ), congrArg
          Path.Homotopic.Quotient.mk (Path.ext (funext fun t => rfl))⟩
  obtain ⟨F, hF⟩ := hlift _ ν (s₀, 0) hloop
  have hpF : ∀ q, p (F q) = ν q := fun q => DFunLike.congr_fun hF q
  let ν' : C(S × Framing.Plane, ↥(manifoldInterior (2 + 2) W)) :=
    ⟨fun q => ⟨ν q, hνV (mem_range_self q)⟩, by fun_prop⟩
  have hν' : IsOpenEmbedding ν' := IsOpenEmbedding.of_comp ν' hW.isOpenEmbedding_subtypeVal hν
  let νE : C(S × Framing.Plane, ↥(manifoldInterior (2 + 2) E)) :=
    ⟨fun q => ⟨F q, hint _ (by rw [hpF]; exact hνV (mem_range_self q))⟩, by fun_prop⟩
  have hνE : ∀ q, π (νE q) = ν' q := fun q => Subtype.ext ((hπp _).trans (hpF q))
  refine ⟨ν', νE, hν', hπ.isOpenEmbedding_of_comp (f := νE) ?_ νE.continuous, hνE,
    fun s => (hν0 s).trans (h0 s)⟩
  rwa [show (π ∘ νE : _ → _) = ν' from funext hνE]

end MixedLemmas.HalfSolvable
