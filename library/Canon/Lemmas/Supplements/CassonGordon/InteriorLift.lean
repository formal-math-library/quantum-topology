/-
Lifts of the interior of a derived covering to coverings with commutative groups.
-/
import Canon.Lemmas.TopologicalTheories.CG.Piece.SurfaceLifts
import Canon.Lemmas.TopologicalTheories.Rho.Solution.Interior
import Canon.Lemmas.Supplements.CassonGordon.LiftCocycle
import Canon.Lemmas.Knot.Solvable.PieceClass

/-!
# Lifts of the interior of a derived covering

The interior of an `H₁`-bordism `W` lies openly in the base of a covering with commutative group.
The interior of the covering of `W` that belongs to the `(n + 1)`-st derived subgroup lifts to this
covering, with loops in the `n`-th derived subgroup.

## Main results

* `Supplements.exists_interior_lift`: the lift.
-/

open FarTopology.CG MixedLemmas.HalfSolvable TopManifold Topology

noncomputable section

namespace Supplements

/-- **The interior of a derived covering lifts** to a covering with commutative group. -/
theorem exists_interior_lift {M W W₁ E T D : Type} [TopologicalSpace M] [TopologicalSpace W]
    [TopologicalSpace W₁] [TopologicalSpace E] [TopologicalSpace T] [CommGroup D] [MulAction D T]
    [ConnectedSpace M] [CompactSpace M] {i : C(M, W)} (hi : IsH1Bordism i) [PathConnectedSpace E]
    {p : C(E, W)} (hp : IsCoveringMap p) {n : ℕ} {e : ↥(manifoldInterior 4 E)}
    (he : (FundamentalGroup.Concat.map p (rfl : p e = p e)).range = derivedSeries _ (n + 1))
    (f : C(↥(manifoldInterior 4 W), W₁)) {q : C(T, W₁)} (hq : IsQuotientCoveringMap q D) {t : T}
    (ht : q t = f (onInterior hp.isLocalHomeomorph e)) :
    ∃ J : C(↥(manifoldInterior 4 E), T), J e = t ∧
      q.comp J = f.comp (onInterior hp.isLocalHomeomorph) ∧
      (FundamentalGroup.map J e).range ≤ derivedSeries (FundamentalGroup T (J e)) n := by
  obtain ⟨-, H, -, -, -, hH0, hHint, hH1⟩ := FarTopology.Rho.exists_pushCollar hi
  have := hi.1.2.1
  have hE : IsTopologicalManifold 4 E := isTopologicalManifold_of_isCoveringMap hi.1.1 hp
  have := pathConnectedSpace_manifoldInterior hE
  have := hE.locallyPathConnectedSpace
  have := hE.isOpen_manifoldInterior.locallyPathConnectedSpace
  refine exists_lift_of_range_le_derivedSeries hq (f.comp (onInterior hp.isLocalHomeomorph)) ht ?_
  rintro _ ⟨γ, rfl⟩
  rw [FundamentalGroup.map_comp_apply]
  refine map_derivedSeries_le_derivedSeries _ _
    ⟨_, mem_derivedSeries_of_push H hH0 hHint hH1 ?_, rfl⟩
  refine (range_map_eq_derivedSeries he).le ⟨FundamentalGroup.map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(manifoldInterior 4 E), E)) e γ, ?_⟩
  rw [← FundamentalGroup.map_comp_apply]
  exact (FundamentalGroup.map_comp_apply _ _ _ _).symm

end Supplements
