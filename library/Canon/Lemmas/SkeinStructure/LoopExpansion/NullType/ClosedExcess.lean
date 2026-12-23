/-
The Euler filtration when the pieces of the components are joined.
-/
import Canon.Jacobi.Stack
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.EulerFiltration

/-!
# Closing keeps the Euler filtration

Joining the pieces of a skeleton to its components, in particular closing strands to circles,
changes neither the graph of a diagram nor the number of legs on the pieces of a component.  So
the excess of trivalent vertices over the legs at some components is at least the excess over the
legs at all of their pieces.

## Main results

* `SkeinStructure.NullType.ExceedsBy.join`: the excess of a joined diagram.
* `SkeinStructure.NullType.join_mem_eulerSpan`: joining keeps the filtration.
* `SkeinStructure.NullType.join_singleton_mem_eulerSpan`: so does closing every strand to its own
  circle.
-/

noncomputable section

namespace SkeinStructure.NullType

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram

variable {S T : Type}

/-- A joined diagram has the excess of the diagram on the pieces. -/
theorem ExceedsBy.join {D : TangleDiagram T} {B : Finset T} {p : ℕ} (h : ExceedsBy B p D)
    {c : S → List T} (hc : IsCutting c) {A : Finset S} (hAB : ∀ s ∈ A, ∀ t ∈ c s, t ∈ B) :
    ExceedsBy A p (D.join c hc) := by
  classical
  refine le_trans (Nat.add_le_add_left ?_ p) h
  have hsum : ∀ s, (D.join c hc).numLegs s = ∑ t ∈ (c s).toFinset, D.numLegs t := fun s => by
    change ((c s).flatMap D.legs).length = _
    rw [List.length_flatMap, List.sum_toFinset _ (hc.nodup s)]
    rfl
  have hd : (A : Set S).PairwiseDisjoint fun s => (c s).toFinset := fun s _ s' _ hne =>
    Finset.disjoint_left.mpr fun t ht ht' =>
      hc.disjoint s s' hne (List.mem_toFinset.mp ht) (List.mem_toFinset.mp ht')
  rw [Finset.sum_congr rfl fun s _ => hsum s, ← Finset.sum_biUnion hd]
  refine Finset.sum_le_sum_of_subset fun t ht => ?_
  obtain ⟨s, hs, hst⟩ := Finset.mem_biUnion.mp ht
  exact hAB s hs t (List.mem_toFinset.mp hst)

variable {k : Type*} [CommRing k] {κT : T → SiteKind} {κ : S → SiteKind} {p : ℕ}

/-- **Joining keeps the filtration**: the pieces of the components of `A` are taken for `A`. -/
theorem join_mem_eulerSpan {c : S → List T} (hc : IsJoining κT κ c) {A : Finset S}
    {B : Finset T} (hAB : ∀ s ∈ A, ∀ t ∈ c s, t ∈ B) {x : TangleSpace k κT}
    (hx : x ∈ eulerSpan k κT B p) : TangleSpace.join k κT κ c hc x ∈ eulerSpan k κ A p :=
  eulerSpan_le_comap (N := eulerSpan k κ A p) (TangleSpace.join k κT κ c hc)
    (fun D hD => by
      rw [TangleSpace.join, lift_of]
      exact of_mem_eulerSpan (hD.join hc.toIsCutting hAB)) hx

/-- Closing every strand to its own circle keeps the filtration at every set of components. -/
theorem join_singleton_mem_eulerSpan {κ' : S → SiteKind} {A : Finset S}
    (hc : IsJoining κ κ' fun i => [i]) {x : TangleSpace k κ} (hx : x ∈ eulerSpan k κ A p) :
    TangleSpace.join k κ κ' (fun i => [i]) hc x ∈ eulerSpan k κ' A p :=
  join_mem_eulerSpan hc (fun _ hs _ ht => (List.mem_singleton.mp ht).symm ▸ hs) hx

end SkeinStructure.NullType

end
