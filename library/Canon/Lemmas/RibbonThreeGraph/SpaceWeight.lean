/-
The cross product weight on the space of 3-graphs, and the classes of the 3-graphs with three
edges.
-/
import Canon.Combinatorics.RibbonThreeGraph.Space
import Canon.Lemmas.RibbonThreeGraph.ThreeEdges
import Mathlib.Algebra.CharZero.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The cross product weight on the space of 3-graphs

The cross product weight of trivalent ribbon graphs is invariant under isomorphisms, changes
sign when the cyclic order at a vertex is reversed and satisfies the IHX relation, so it gives a
linear functional on the space of 3-graphs. It shows that the theta graph is not zero there.

## Main results

* `RibbonThreeGraph.Space.mk_eq_of_isIso`, `mk_add_mk_of_reverseAt`, `mk_sub_mk_add_mk_of_ihx`:
  the relations of the space of 3-graphs.
* `RibbonThreeGraph.Space.weight`: the weight, as a linear functional on the space.
* `RibbonThreeGraph.Space.six_smul_mk`: six times the class of a 3-graph with three edges is
  minus its weight times the class of the planar theta graph.
* `RibbonThreeGraph.Space.mk_planarTheta_ne_zero`: the class of the planar theta graph is not
  zero over a ring of characteristic zero.
-/

open FockGoncharov

namespace RibbonThreeGraph

namespace Space

variable (R : Type*) [CommRing R]

/-- Isomorphic 3-graphs have the same class. -/
theorem mk_eq_of_isIso {n n' : ℕ} (G : RibbonThreeGraph (Fin n)) (G' : RibbonThreeGraph (Fin n'))
    (h : G.IsIso G') : mk R G = mk R G' := by
  unfold mk
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inl ⟨n, n', G, G', h, rfl⟩)

/-- The antisymmetry relation: reversing the cyclic order at a vertex changes the sign of the
class. -/
theorem mk_add_mk_of_reverseAt {n : ℕ} (G G' : RibbonThreeGraph (Fin n)) (d : Fin n × Bool)
    (h : G'.toTrivalentRibbonGraph = G.toTrivalentRibbonGraph.reverseAt d) :
    mk R G + mk R G' = 0 := by
  unfold mk
  rw [← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inr (Or.inl ⟨n, G, G', d, h, rfl⟩))

/-- The IHX relation in the space of 3-graphs. -/
theorem mk_sub_mk_add_mk_of_ihx {n : ℕ} (G H X : RibbonThreeGraph (Fin n)) (d : Fin n × Bool)
    (hd : ¬G.rot.SameCycle d (otherEnd d))
    (hH : H.toTrivalentRibbonGraph = G.toTrivalentRibbonGraph.ihxH d)
    (hX : X.toTrivalentRibbonGraph = G.toTrivalentRibbonGraph.ihxX d) :
    mk R G - mk R H + mk R X = 0 := by
  unfold mk
  rw [← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inr (Or.inr ⟨n, G, H, X, d, hd, hH, hX, rfl⟩))

/-- The cross product weight on the free module on the 3-graphs. -/
noncomputable def weightFree : ((Σ n : ℕ, RibbonThreeGraph (Fin n)) →₀ R) →ₗ[R] R :=
  Finsupp.linearCombination R fun x => ((x.2.toTrivalentRibbonGraph.penrose : ℤ) : R)

/-- The cross product weight on the free module takes the basis element of a 3-graph `G` to the
cross product weight of `G`, an integer seen in `R`. -/
theorem weightFree_single {n : ℕ} (G : RibbonThreeGraph (Fin n)) :
    weightFree R (Finsupp.single ⟨n, G⟩ 1) = ((G.toTrivalentRibbonGraph.penrose : ℤ) : R) := by
  unfold weightFree
  rw [Finsupp.linearCombination_single, one_smul]

/-- The cross product weight vanishes on the relations of the space of 3-graphs. -/
theorem weightFree_relator (r : (Σ n : ℕ, RibbonThreeGraph (Fin n)) →₀ R)
    (h : r ∈ spaceRelators R) : weightFree R r = 0 := by
  rcases h with ⟨n, n', G, G', h, rfl⟩ | ⟨n, G, G', d, h, rfl⟩ | ⟨n, G, H, X, d, hd, hH, hX, rfl⟩
  · obtain ⟨f, hf, hrot⟩ := h
    rw [map_sub, weightFree_single, weightFree_single,
      G.toTrivalentRibbonGraph.penrose_eq_of_equiv G'.toTrivalentRibbonGraph f hf hrot, sub_self]
  · rw [map_add, weightFree_single, weightFree_single, h, TrivalentRibbonGraph.penrose_reverseAt,
      Int.cast_neg, add_neg_cancel]
  · rw [map_add, map_sub, weightFree_single, weightFree_single, weightFree_single, hH, hX,
      ← Int.cast_sub, ← Int.cast_add, G.toTrivalentRibbonGraph.penrose_ihx d hd, Int.cast_zero]

/-- The cross product weight, as a linear functional on the space of 3-graphs. -/
noncomputable def weight : Space R →ₗ[R] R :=
  (Submodule.span R (spaceRelators R)).liftQ (weightFree R)
    (Submodule.span_le.2 fun r hr => LinearMap.mem_ker.2 (weightFree_relator R r hr))

/-- The weight of the class of a 3-graph is the cross product weight of the 3-graph. -/
theorem weight_mk {n : ℕ} (G : RibbonThreeGraph (Fin n)) :
    weight R (mk R G) = ((G.toTrivalentRibbonGraph.penrose : ℤ) : R) := by
  unfold weight mk
  rw [Submodule.liftQ_apply]
  exact weightFree_single R G

/-- A 3-graph with a nonzero weight has a nonzero class, over a ring of characteristic zero. -/
theorem mk_ne_zero_of_penrose_ne_zero [CharZero R] {n : ℕ} (G : RibbonThreeGraph (Fin n))
    (h : G.toTrivalentRibbonGraph.penrose ≠ 0) : mk R G ≠ 0 := by
  intro h0
  have hw := weight_mk R G
  rw [h0, map_zero] at hw
  exact h (Int.cast_eq_zero.1 hw.symm)

/-- The class of the planar theta graph is not zero over a ring of characteristic zero. -/
theorem mk_planarTheta_ne_zero [CharZero R] :
    mk R (ofFinThree TrivalentRibbonGraph.planarTheta) ≠ 0 :=
  mk_ne_zero_of_penrose_ne_zero R _ (by
    change TrivalentRibbonGraph.planarTheta.penrose ≠ 0
    rw [TrivalentRibbonGraph.penrose_planarTheta]
    decide)

/-- The class of the twisted theta graph is minus the class of the planar theta graph. -/
theorem mk_twistedTheta :
    mk R (ofFinThree TrivalentRibbonGraph.twistedTheta) =
      -mk R (ofFinThree TrivalentRibbonGraph.planarTheta) := by
  have h := mk_add_mk_of_reverseAt R (ofFinThree TrivalentRibbonGraph.planarTheta)
    (ofFinThree TrivalentRibbonGraph.twistedTheta) (0, true)
    TrivalentRibbonGraph.planarTheta_reverseAt.symm
  exact eq_neg_of_add_eq_zero_right h

/-- Six times the class of a 3-graph with three edges is minus its cross product weight times
the class of the planar theta graph. -/
theorem six_smul_mk (G : RibbonThreeGraph (Fin 3)) :
    (6 : R) • mk R G = -((G.toTrivalentRibbonGraph.penrose : ℤ) : R) •
      mk R (ofFinThree TrivalentRibbonGraph.planarTheta) := by
  rcases G.toTrivalentRibbonGraph.penrose_fin_three with h | h | h
  · have hiso : G.IsIso (ofFinThree TrivalentRibbonGraph.planarTheta) :=
      isIso_of_penrose_eq _ _ (h.trans TrivalentRibbonGraph.penrose_planarTheta.symm)
    rw [mk_eq_of_isIso R _ _ hiso, h]
    norm_num
  · have hiso : G.IsIso (ofFinThree TrivalentRibbonGraph.twistedTheta) :=
      isIso_of_penrose_eq _ _ (h.trans TrivalentRibbonGraph.penrose_twistedTheta.symm)
    rw [mk_eq_of_isIso R _ _ hiso, mk_twistedTheta, h]
    norm_num
  · have hW : (G.toTrivalentRibbonGraph.reverseAt (0, false)).penrose =
        G.toTrivalentRibbonGraph.penrose := by
      rw [TrivalentRibbonGraph.penrose_reverseAt, h, neg_zero]
    have hiso : (ofFinThree (G.toTrivalentRibbonGraph.reverseAt (0, false))).IsIso G :=
      isIso_of_penrose_eq _ _ hW
    have has := mk_add_mk_of_reverseAt R G
      (ofFinThree (G.toTrivalentRibbonGraph.reverseAt (0, false))) (0, false) rfl
    rw [mk_eq_of_isIso R _ _ hiso] at has
    have h6 : (6 : R) • mk R G = (3 : R) • (mk R G + mk R G) := by
      rw [smul_add, ← add_smul]
      norm_num
    rw [h6, has, smul_zero, h, Int.cast_zero, neg_zero, zero_smul]

end Space

end RibbonThreeGraph
