import Canon.Lemmas.CombinatorialMap.OrbitCount
import Canon.Lemmas.Tangle.CrossingTurn
import Canon.Lemmas.Tangle.CutOpen
import Canon.Lemmas.Tangle.EndTurn

/-!
# Vertices, arcs and pieces of a link diagram cut open

Let `E` be the code of a link diagram and `X = E.cutOpen hx hxe` the code of the tangle diagram
obtained by cutting `k` of its arcs (`Canon.Lemmas.Tangle.CutOpen`).  Drawn on the sphere, with
the outside of the strip contracted to a vertex, `X` has

* one more vertex than `E` if `k > 0` (`Diagram.PD.numCycles_rotPerm_cutOpen`),
* `k` more arcs (`Diagram.PD.numCycles_edgePerm_cutOpen`), and
* at most as many connected pieces (`Diagram.PD.numPieces_cutOpen_le`).

With Euler's inequality (`CombinatorialMapB.euler_le`, `TangleB.RawPD.numOrbits_le_numPieces`) these
counts reduce the planarity of the cut diagram of a planar link diagram to a count of its faces.

That the search of `TangleB.RawPD.numPieces` finds the classes of darts joined by arcs and turns is
in `Canon/Lemmas/Tangle/Pieces.lean`.
-/

open Equiv

namespace Diagram

namespace PD

open CombinatorialMapB

variable (E : PD) {k : ℕ} {x : Fin k → E.Dart} (hx : Function.Injective x)
  (hxe : ∀ i j, E.edge (x i) ≠ x j)

/-- **The arcs of the cut diagram.**  Cutting `k` arcs of a link diagram with `n` crossings gives
a tangle diagram with `2 n + k` arcs. -/
theorem numCycles_edgePerm_cutOpen :
    numCycles (E.cutOpen hx hxe).edgePerm = 2 * E.numCrossings + k := by
  have h := card_eq_two_mul_numOrbits (α := (E.cutOpen hx hxe).edgePerm)
    (E.cutOpen hx hxe).edge_edge (E.cutOpen hx hxe).edge_ne
  rw [← numCycles_eq_numOrbits] at h
  have hc : Fintype.card (E.cutOpen hx hxe).Dart = 4 * E.numCrossings + (k + k) := by
    change Fintype.card ((Fin E.numCrossings × ZMod 4) ⊕ (Fin k ⊕ Fin k)) = _
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card,
      Fintype.card_fin, mul_comm]
  omega

/-- **The vertices of the cut diagram.**  If at least one arc is cut, the cut diagram drawn on
the sphere has the crossings of the link diagram and one more vertex, the contracted outside of
the strip. -/
theorem numCycles_rotPerm_cutOpen (hk : 0 < k) :
    numCycles (E.cutOpen hx hxe).rotPerm = E.numCrossings + 1 := by
  rw [numCycles_eq_numOrbits]
  have key := numOrbits_singleton_eq_card_of_classifier (E.cutOpen hx hxe).rotPerm
    (fun d : (E.cutOpen hx hxe).Dart => Sum.elim (fun y => some y.1) (fun _ => none) d)
    (K := Option (Fin E.numCrossings)) ?_ ?_ ?_
  · rw [key, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
  · rintro (d | p) <;> rfl
  · rintro (_ | c)
    · exact ⟨Sum.inr (Sum.inl ⟨0, hk⟩), rfl⟩
    · exact ⟨Sum.inl (c, 0), rfl⟩
  · rintro (⟨c, i⟩ | p) (⟨c', i'⟩ | p') h
    · obtain rfl : c = c' := Option.some_injective _ h
      exact ((E.cutOpen hx hxe).sameCycle_rotPerm_inl c i).symm.trans
        ((E.cutOpen hx hxe).sameCycle_rotPerm_inl c i')
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · exact (E.cutOpen hx hxe).sameCycle_rotPerm_inr p p'

/-- A dart of the link diagram is joined, in the cut diagram, to the dart at the other end of its
arc: along the arc if it is not cut, and else along its two halves and about the contracted
outside of the strip. -/
theorem rel_cutOpen_edge (d : E.Dart) :
    (Perm.SameCycle.setoid (E.cutOpen hx hxe).rotPerm ⊔
      Perm.SameCycle.setoid (E.cutOpen hx hxe).edgePerm)
      (Sum.inl d : (E.cutOpen hx hxe).Dart) (Sum.inl (E.edge d)) := by
  have hrot : ∀ p q : (E.cutOpen hx hxe).Dart, (E.cutOpen hx hxe).rotPerm.SameCycle p q →
      (Perm.SameCycle.setoid (E.cutOpen hx hxe).rotPerm ⊔
        Perm.SameCycle.setoid (E.cutOpen hx hxe).edgePerm) p q :=
    fun p q h => (le_sup_left : Perm.SameCycle.setoid (E.cutOpen hx hxe).rotPerm ≤ _) h
  have hedge : ∀ p q : (E.cutOpen hx hxe).Dart, (E.cutOpen hx hxe).edge p = q →
      (Perm.SameCycle.setoid (E.cutOpen hx hxe).rotPerm ⊔
        Perm.SameCycle.setoid (E.cutOpen hx hxe).edgePerm) p q :=
    fun p q h => (le_sup_right : Perm.SameCycle.setoid (E.cutOpen hx hxe).edgePerm ≤ _)
      ⟨1, by rw [zpow_one]; exact h⟩
  by_cases h1 : ∃ i, x i = d
  · obtain ⟨i, rfl⟩ := h1
    exact Setoid.trans' _ (hedge _ _ (cutEdge_x E hx i))
      (Setoid.trans' _ (hrot _ _ ((E.cutOpen hx hxe).sameCycle_rotPerm_inr (Sum.inl i) (Sum.inr i)))
        (hedge (Sum.inr (Sum.inr i)) _ rfl))
  · by_cases h2 : ∃ i, E.edge (x i) = d
    · obtain ⟨i, rfl⟩ := h2
      rw [E.edge_edge]
      exact Setoid.trans' _ (hedge _ _ (cutEdge_edge_x E hx hxe i))
        (Setoid.trans' _
          (hrot _ _ ((E.cutOpen hx hxe).sameCycle_rotPerm_inr (Sum.inr i) (Sum.inl i)))
          (hedge (Sum.inr (Sum.inl i)) _ rfl))
    · exact hedge _ _ (cutEdge_of_ne E (fun i hi => h1 ⟨i, hi⟩) (fun i hi => h2 ⟨i, hi⟩))

/-- Crossings in one connected piece of the link diagram are in one connected piece of the cut
diagram. -/
theorem rel_cutOpen_of_pieceSetoid {c c' : E.Crossing} (h : E.pieceSetoid c c') :
    (Perm.SameCycle.setoid (E.cutOpen hx hxe).rotPerm ⊔
      Perm.SameCycle.setoid (E.cutOpen hx hxe).edgePerm)
      (Sum.inl (c, 0) : (E.cutOpen hx hxe).Dart) (Sum.inl (c', 0)) := by
  have hrot : ∀ (c : E.Crossing) (i : ZMod 4),
      (Perm.SameCycle.setoid (E.cutOpen hx hxe).rotPerm ⊔
        Perm.SameCycle.setoid (E.cutOpen hx hxe).edgePerm)
        (Sum.inl (c, 0) : (E.cutOpen hx hxe).Dart) (Sum.inl (c, i)) :=
    fun c i => (le_sup_left : Perm.SameCycle.setoid (E.cutOpen hx hxe).rotPerm ≤ _)
      ((E.cutOpen hx hxe).sameCycle_rotPerm_inl c i)
  change Relation.ReflTransGen E.Adj c c' at h
  induction h with
  | refl => exact Setoid.refl' _ _
  | tail _ hbc ih =>
    obtain ⟨i, rfl⟩ := hbc
    exact Setoid.trans' _ ih (Setoid.trans' _ (hrot _ i)
      (Setoid.trans' _ (E.rel_cutOpen_edge hx hxe _) (Setoid.symm' _ (hrot _ _))))

/-- Every dart of the cut diagram is joined to a dart at a crossing. -/
theorem exists_rel_cutOpen_inl (d : (E.cutOpen hx hxe).Dart) :
    ∃ c : E.Crossing, (Perm.SameCycle.setoid (E.cutOpen hx hxe).rotPerm ⊔
      Perm.SameCycle.setoid (E.cutOpen hx hxe).edgePerm) (Sum.inl (c, 0)) d := by
  have hrot : ∀ y : E.Dart,
      (Perm.SameCycle.setoid (E.cutOpen hx hxe).rotPerm ⊔
        Perm.SameCycle.setoid (E.cutOpen hx hxe).edgePerm)
        (Sum.inl (y.1, 0) : (E.cutOpen hx hxe).Dart) (Sum.inl y) :=
    fun y => (le_sup_left : Perm.SameCycle.setoid (E.cutOpen hx hxe).rotPerm ≤ _)
      ((E.cutOpen hx hxe).sameCycle_rotPerm_inl y.1 y.2)
  have hedge : ∀ (y : E.Dart) (p : Fin k ⊕ Fin k),
      (E.cutOpen hx hxe).edge (Sum.inr p) = Sum.inl y →
      (Perm.SameCycle.setoid (E.cutOpen hx hxe).rotPerm ⊔
        Perm.SameCycle.setoid (E.cutOpen hx hxe).edgePerm)
        (Sum.inl y : (E.cutOpen hx hxe).Dart) (Sum.inr p) :=
    fun y p h => Setoid.symm' _
      ((le_sup_right : Perm.SameCycle.setoid (E.cutOpen hx hxe).edgePerm ≤ _)
        ⟨1, by rw [zpow_one]; exact h⟩)
  rcases d with y | i | i
  · exact ⟨y.1, hrot y⟩
  · exact ⟨(x i).1, Setoid.trans' _ (hrot _) (hedge (x i) (Sum.inl i) rfl)⟩
  · exact ⟨(E.edge (x i)).1, Setoid.trans' _ (hrot _) (hedge (E.edge (x i)) (Sum.inr i) rfl)⟩

/-- **The pieces of the cut diagram.**  The cut diagram drawn on the sphere, with the outside of
the strip contracted to a vertex, has at most as many connected pieces as the link diagram:
every dart is joined to a crossing, and crossings joined in the link diagram stay joined. -/
theorem numPieces_cutOpen_le : (E.cutOpen hx hxe).numPieces ≤ E.numPieces := by
  classical
  have : Fintype (Quotient E.pieceSetoid) := Fintype.ofFinite _
  rw [E.numPieces_eq_card, Nat.card_eq_fintype_card, ← Finset.card_univ]
  unfold TangleB.RawPD.numPieces
  refine (Finset.card_le_card ?_).trans (Finset.card_image_le
    (f := fun q : Quotient E.pieceSetoid =>
      (E.cutOpen hx hxe).reachStep^[Fintype.card (E.cutOpen hx hxe).Dart] {Sum.inl (q.out, 0)}))
  intro S hS
  obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hS
  obtain ⟨c, hc⟩ := E.exists_rel_cutOpen_inl hx hxe d
  refine Finset.mem_image.2 ⟨Quotient.mk E.pieceSetoid c, Finset.mem_univ _, ?_⟩
  exact (E.cutOpen hx hxe).iterate_reachStep_card_eq_of_rel (Setoid.trans' _
    (E.rel_cutOpen_of_pieceSetoid hx hxe (Quotient.mk_out (s := E.pieceSetoid) c)) hc)

end PD

end Diagram
