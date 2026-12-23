/-
Circle counts of the states that switch parallel edges of the all-A state graph.
-/
import Canon.Diagram.ReducedStateGraph
import Canon.Lemmas.Diagram.AlternatingStateGraph
import Canon.Lemmas.Diagram.CheckerState
import Canon.Lemmas.Diagram.StateCount
import Canon.Lemmas.Khovanov.Torsion.StateGraphCycle
import Canon.Lemmas.SkeinStructure.StateSurface.SwitchRank

/-!
# Parallel edges of the all-A state graph of a planar diagram

Let `v` be the number of circles of the all-`A` state of an `A`-adequate diagram and let `S` be a
non-empty set of crossings.

* `SkeinStructure.StateGraph.numCircles_add_two_of_parallel`: if all crossings of `S` join the
  same two circles, the state that `B`-smooths exactly `S` has `v + |S| - 2` circles.
* `SkeinStructure.StateGraph.numCircles_add_four_le_of_not_parallel`: otherwise it has at most
  `v + |S| - 4`.
-/

noncomputable section

open Diagram StateCircles LinkPoly
open scoped symmDiff

namespace SkeinStructure.StateGraph

variable (D : PD)

/-- The two circles of the all-`A` state that a crossing joins. -/
def linkEnds (c : D.Crossing) : Sym2 (D.Circle fun _ : Fin D.numCrossings => false) :=
  s(D.dartCircle (fun _ => false) (c, 0), D.dartCircle (fun _ => false) (c, 2))

variable {D}

/-- At every crossing of an `A`-adequate diagram two different circles meet. -/
theorem dartCircle_trueState_ne (hA : D.IsAAdequate) (c : D.Crossing) :
    D.dartCircle (KhovanovB.trueState D ∅) (c, 0) ≠
      D.dartCircle (KhovanovB.trueState D ∅) (c, 2) := by
  rw [KhovanovB.trueState_empty]
  exact D.isAAdequate_iff_dartCircle_ne.1 hA c

/-- The ends of the edge of a crossing, read in the state of the empty set. -/
theorem linkEnds_eq_iff (a b : D.Crossing) :
    linkEnds D a = linkEnds D b ↔
      s(D.dartCircle (KhovanovB.trueState D ∅) (a, 0),
          D.dartCircle (KhovanovB.trueState D ∅) (a, 2)) =
        s(D.dartCircle (KhovanovB.trueState D ∅) (b, 0),
          D.dartCircle (KhovanovB.trueState D ∅) (b, 2)) := by
  rw [KhovanovB.trueState_empty]
  rfl

/-- The circles of a state with a given switched set, counted as a type. -/
theorem card_circle_trueState (S : Finset D.Crossing) :
    Fintype.card (D.Circle (KhovanovB.trueState D S)) = D.numCircles (stateOf D S) := by
  rw [← Nat.card_eq_fintype_card, D.natCard_circle_eq_numCircles]
  rfl

/-- Switching one crossing of an `A`-adequate diagram loses one circle. -/
theorem numCircles_singleton_add_one (hA : D.IsAAdequate) (a : D.Crossing) :
    D.numCircles (stateOf D {a}) + 1 = D.numCircles fun _ => false := by
  have h := KhovanovB.card_circle_singleton (KhovanovB.isMergeSplit_of_isPlanar D.isPlanar)
    (dartCircle_trueState_ne hA) a
  rw [card_circle_trueState, card_circle_trueState, stateOf_empty] at h
  exact h

/-- Switching two crossings that join the same two circles keeps the number of circles. -/
theorem numCircles_pair_of_eq (hA : D.IsAAdequate) {a b : D.Crossing} (hab : a ≠ b)
    (h : linkEnds D a = linkEnds D b) :
    D.numCircles (stateOf D {a, b}) = D.numCircles fun _ => false := by
  have hD := KhovanovB.isMergeSplit_of_isPlanar D.isPlanar
  have h' := KhovanovB.card_circle_pair_of_eq hD (dartCircle_trueState_ne hA) hab
    ((KhovanovB.dartCircle_singleton_eq_iff hD (dartCircle_trueState_ne hA) a b).2
      ((linkEnds_eq_iff a b).1 h))
  rw [card_circle_trueState, card_circle_trueState, stateOf_empty] at h'
  exact h'

/-- Switching two crossings that join different pairs of circles loses two circles. -/
theorem numCircles_pair_of_ne (hA : D.IsAAdequate) {a b : D.Crossing} (hab : a ≠ b)
    (h : linkEnds D a ≠ linkEnds D b) :
    D.numCircles (stateOf D {a, b}) + 2 = D.numCircles fun _ => false := by
  have hD := KhovanovB.isMergeSplit_of_isPlanar D.isPlanar
  have h' := KhovanovB.card_circle_pair_of_ne hD (dartCircle_trueState_ne hA) hab fun e =>
    h ((linkEnds_eq_iff a b).2
      ((KhovanovB.dartCircle_singleton_eq_iff hD (dartCircle_trueState_ne hA) a b).1 e))
  rw [card_circle_trueState, card_circle_trueState, stateOf_empty] at h'
  exact h'

/-- The graph on the all-`b` circles of a smoothing pair has one edge for each crossing. -/
theorem graphSetoid_eq_components {H C : Type*} {α a b : H → H} {cr : H → C}
    (h : IsSmoothingPair α a b cr) (σ : C → H) (hσ : ∀ c, cr (σ c) = c) (T : Finset C) :
    graphSetoid α a b cr T = SwitchRank.components
      (fun c => (Quotient.mk'' (σ c) : Quotient (circleSetoid α b)))
      (fun c => Quotient.mk'' (a (σ c))) T := by
  set S := SwitchRank.components
    (fun c => (Quotient.mk'' (σ c) : Quotient (circleSetoid α b)))
    (fun c => Quotient.mk'' (a (σ c))) T
  refine le_antisymm (Setoid.eqvGen_le ?_) (Setoid.eqvGen_le ?_)
  · rintro p q ⟨d, hd, rfl, rfl⟩
    have hS : S (Quotient.mk'' (σ (cr d))) (Quotient.mk'' (a (σ (cr d)))) :=
      SwitchRank.components_apply _ _ hd
    have hb : ∀ x, (Quotient.mk'' (b x) : Quotient (circleSetoid α b)) = Quotient.mk'' x :=
      fun x => Quotient.sound' (Setoid.symm' _ (circleSetoid_apply_right α b x))
    rcases h.fibre (σ (cr d)) d (hσ _).symm with e | e | e | e
    · rwa [← e] at hS
    · rw [e, h.a_a]; exact Setoid.symm' _ hS
    · rw [e, hb, h.a_b, hb]; exact hS
    · rw [e, h.a_a, hb, h.a_b, hb]; exact Setoid.symm' _ hS
  · rintro p q ⟨c, hc, rfl, rfl⟩
    exact Relation.EqvGen.rel _ _ ⟨σ c, (hσ c).symm ▸ hc, rfl, rfl⟩

/-- The circles of the states of a planar diagram are counted, up to a constant, by the number of
edges plus twice the number of components in a graph on which switching crossings switches
edges. -/
theorem exists_switchValue (D : PD) :
    ∃ (N : Type) (_ : Finite N) (u w : D.Crossing → N) (T₀ : Finset D.Crossing) (m : ℤ),
      ∀ S, (D.numCircles (stateOf D S) : ℤ) = SwitchRank.switchValue u w (T₀ ∆ S) + m := by
  obtain ⟨χ, h1, h2⟩ := D.isPlanar.exists_checkerboard
  set t := D.checkerState χ with ht
  set T₀ := D.checkerEquiv χ fun _ => false
  let u : D.Crossing → Quotient (StateCircles.circleSetoid D.edge (D.smooth t)) :=
    fun c => Quotient.mk'' (c, 0)
  let w : D.Crossing → Quotient (StateCircles.circleSetoid D.edge (D.smooth t)) :=
    fun c => Quotient.mk'' (D.smooth (D.compState t) (c, 0))
  refine ⟨_, inferInstance, u, w, T₀, 2 * (D.loops : ℤ) - D.numCircles t, fun S => ?_⟩
  have hstate : D.checkerFlip χ (T₀ ∆ S) = stateOf D S := by
    funext c
    have hT : c ∈ T₀ ↔ false ≠ D.checkerState χ c := by
      simp [T₀, PD.checkerEquiv]
    simp only [PD.checkerFlip, stateOf, Finset.mem_symmDiff, hT]
    cases D.checkerState χ c <;> by_cases h : c ∈ S <;> simp [h]
  have hk := D.numCircles_checkerFlip h1 h2 (T₀ ∆ S)
  rw [hstate, numComponentsB, ← ht,
    graphSetoid_eq_components (D.isSmoothingPair_not t) (fun c => (c, 0)) (fun _ => rfl)] at hk
  simp only [SwitchRank.switchValue, u, w]
  omega

/-- **A class of parallel edges.** If the non-empty set `S` consists of crossings that join the
same two circles of the all-`A` state of an `A`-adequate diagram, switching `S` leaves
`v + |S| - 2` circles. -/
theorem numCircles_add_two_of_parallel (hA : D.IsAAdequate) {S : Finset D.Crossing}
    (hne : S.Nonempty) (hS : ∀ a ∈ S, ∀ b ∈ S, linkEnds D a = linkEnds D b) :
    D.numCircles (stateOf D S) + 2 = (D.numCircles fun _ => false) + S.card := by
  obtain ⟨N, hN, u, w, T₀, m, hf⟩ := exists_switchValue D
  have h0 := hf ∅
  rw [stateOf_empty, show T₀ ∆ (∅ : Finset D.Crossing) = T₀ from symmDiff_bot T₀] at h0
  have hswitch : ∀ c, SwitchRank.switchValue u w (T₀ ∆ {c}) <
      SwitchRank.switchValue u w T₀ := fun c => by
    have h1 := hf {c}
    have h2 := numCircles_singleton_add_one hA c
    omega
  have hpair : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      SwitchRank.switchValue u w (T₀ ∆ {a, b}) = SwitchRank.switchValue u w T₀ := by
    intro a ha b hb hab
    have h1 := hf {a, b}
    rw [numCircles_pair_of_eq hA hab (hS a ha b hb)] at h1
    omega
  have h1 := SwitchRank.switchValue_symmDiff_add_two hswitch hne hpair
  have h2 := hf S
  omega

/-- **Crossings that are not parallel.** If two crossings of `S` join different pairs of circles
of the all-`A` state of an `A`-adequate diagram, switching `S` leaves at most `v + |S| - 4`
circles. -/
theorem numCircles_add_four_le_of_not_parallel (hA : D.IsAAdequate) {S : Finset D.Crossing}
    {a b : D.Crossing} (ha : a ∈ S) (hb : b ∈ S) (hab : linkEnds D a ≠ linkEnds D b) :
    D.numCircles (stateOf D S) + 4 ≤ (D.numCircles fun _ => false) + S.card := by
  have hne : a ≠ b := fun h => hab (by rw [h])
  have h1 := numCircles_pair_of_ne hA hne hab
  obtain ⟨h2, -⟩ := D.lipschitz_numCircles.of_subset
    (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))
  rw [Finset.card_pair hne] at h2
  omega

/-- The edges of the reduced state graph are the pairs of circles joined by some crossing. -/
theorem edgeSet_reducedStateGraph (D : PD) :
    (D.reducedStateGraph fun _ : Fin D.numCrossings => false).edgeSet = Set.range (linkEnds D) := by
  ext z
  constructor
  · intro hz
    obtain ⟨u, v, rfl, c, hc⟩ := Graph.exists_isLink_of_mem_edgeSet hz
    exact ⟨c, Eq.symm hc⟩
  · rintro ⟨c, rfl⟩
    exact Graph.IsLink.edge_mem ⟨rfl, c, rfl⟩

/-- The number of edges of the reduced state graph. -/
theorem ncard_edgeSet_reducedStateGraph (D : PD) :
    (D.reducedStateGraph fun _ : Fin D.numCrossings => false).edgeSet.ncard =
      (Finset.univ.image (linkEnds D)).card := by
  rw [edgeSet_reducedStateGraph D, ← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ,
    Set.image_univ]

end SkeinStructure.StateGraph
