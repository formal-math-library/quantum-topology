import Canon.Lemmas.StateCircles.CutEnds
import Canon.Lemmas.StateCircles.Rewire
import Canon.Lemmas.Tangle.KauffmanSum
import Canon.LinkPoly.KauffmanBracket
import Canon.Lemmas.Diagram.CircleCount

/-!
# A link diagram cut open along some of its arcs

Cutting `k` arcs of the code of a link diagram gives the code of a tangle diagram with `2 k` end
points: the arc through the dart `x i` is cut, its half at `x i` ends at the `i`-th end point of
the bottom line and its other half at the `i`-th end point of the top line
(`Diagram.PD.cutOpen`).  Whether the code can be drawn in the strip with its end points in
this order depends on the arcs and is not part of the definition.

Closing the cut diagram up by a pairing `κ` of its end points gives, for every smoothing of the
crossings, the circles of the link diagram with the cut arcs rewired by `κ`
(`Diagram.PD.numCircles_cutOpen`).  In particular, closing it up by joining the two halves of
every cut arc gives the link diagram back, with its circles
(`Diagram.PD.numCircles_cutOpen_swap`) and its Kauffman bracket
(`Diagram.PD.closedSumAt_cutOpen_swap`).
-/

namespace Diagram

namespace PD

open Sum

variable (E : PD) {k : ℕ} (x : Fin k → E.Dart)

open Classical in
/-- The arcs of a link diagram of which the arcs through the darts `x i` are cut: the dart `x i`
is joined to the end point `Sum.inl i`, the dart at the other end of its arc to the end point
`Sum.inr i`, and the other darts are joined as in the diagram. -/
noncomputable def cutEdge (d : E.Dart ⊕ (Fin k ⊕ Fin k)) : E.Dart ⊕ (Fin k ⊕ Fin k) :=
  match d with
  | inl d => if h : ∃ i, x i = d then inr (inl h.choose) else
      if h' : ∃ i, E.edge (x i) = d then inr (inr h'.choose) else inl (E.edge d)
  | inr (inl i) => inl (x i)
  | inr (inr i) => inl (E.edge (x i))

variable {x}

/-- The dart `x i` is joined to the `i`-th end point of the bottom line. -/
theorem cutEdge_x (hx : Function.Injective x) (i : Fin k) :
    E.cutEdge x (inl (x i)) = inr (inl i) := by
  have h : ∃ j, x j = x i := ⟨i, rfl⟩
  simp only [cutEdge]
  rw [dif_pos h, hx h.choose_spec]

/-- The dart at the other end of the arc at `x i` is joined to the `i`-th end point of the top
line. -/
theorem cutEdge_edge_x (hx : Function.Injective x) (hxe : ∀ i j, E.edge (x i) ≠ x j)
    (i : Fin k) : E.cutEdge x (inl (E.edge (x i))) = inr (inr i) := by
  have h : ¬ ∃ j, x j = E.edge (x i) := fun ⟨j, hj⟩ => hxe i j hj.symm
  have h' : ∃ j, E.edge (x j) = E.edge (x i) := ⟨i, rfl⟩
  simp only [cutEdge]
  rw [dif_neg h, dif_pos h']
  have e2 := congrArg E.edge h'.choose_spec
  rw [E.edge_edge, E.edge_edge] at e2
  rw [hx e2]

/-- The darts of the arcs that are not cut are joined as in the diagram. -/
theorem cutEdge_of_ne {d : E.Dart} (h1 : ∀ i, x i ≠ d) (h2 : ∀ i, E.edge (x i) ≠ d) :
    E.cutEdge x (inl d) = inl (E.edge d) := by
  simp only [cutEdge]
  rw [dif_neg fun ⟨i, hi⟩ => h1 i hi, dif_neg fun ⟨i, hi⟩ => h2 i hi]

/-- The tangle diagram obtained from a link diagram by cutting the arcs through the darts `x i`,
which are different arcs: it has the crossings of the link diagram, the `i`-th end point of the
bottom line ends the half of the `i`-th arc at `x i`, and the `i`-th end point of the top line
ends its other half. -/
noncomputable def cutOpen (hx : Function.Injective x) (hxe : ∀ i j, E.edge (x i) ≠ x j) :
    TangleB.RawPD k k where
  numCrossings := E.numCrossings
  edge := E.cutEdge x
  edge_edge := by
    rintro (d | i | i)
    · by_cases h1 : ∃ i, x i = d
      · obtain ⟨i, rfl⟩ := h1
        rw [cutEdge_x E hx]
        rfl
      · by_cases h2 : ∃ i, E.edge (x i) = d
        · obtain ⟨i, rfl⟩ := h2
          rw [cutEdge_edge_x E hx hxe]
          rfl
        · have h1' : ∀ i, x i ≠ d := fun i hi => h1 ⟨i, hi⟩
          have h2' : ∀ i, E.edge (x i) ≠ d := fun i hi => h2 ⟨i, hi⟩
          rw [cutEdge_of_ne E h1' h2', cutEdge_of_ne E, E.edge_edge]
          · intro i hi
            exact h2' i (by rw [hi, E.edge_edge])
          · intro i hi
            exact h1' i (E.edge_edge (x i) ▸ E.edge_edge d ▸ congrArg E.edge hi)
    · exact cutEdge_x E hx i
    · exact cutEdge_edge_x E hx hxe i
  edge_ne := by
    rintro (d | i | i)
    · by_cases h1 : ∃ i, x i = d
      · obtain ⟨i, rfl⟩ := h1
        rw [cutEdge_x E hx]
        exact Sum.inr_ne_inl
      · by_cases h2 : ∃ i, E.edge (x i) = d
        · obtain ⟨i, rfl⟩ := h2
          rw [cutEdge_edge_x E hx hxe]
          exact Sum.inr_ne_inl
        · rw [cutEdge_of_ne E (fun i hi => h1 ⟨i, hi⟩) (fun i hi => h2 ⟨i, hi⟩)]
          exact fun e => E.edge_ne d (Sum.inl_injective e)
    · exact Sum.inl_ne_inr
    · exact Sum.inl_ne_inr
  oddOver := E.oddOver
  loops := E.loops

variable (hx : Function.Injective x) (hxe : ∀ i j, E.edge (x i) ≠ x j)

/-- The resolutions of the cut diagram are the smoothings of the link diagram. -/
theorem cutOpen_smooth (s : E.State) : (E.cutOpen hx hxe).smooth s = E.smooth s := by
  funext d
  have h : (E.cutOpen hx hxe).isOver d = E.isOver d := (E.isOver_eq d.1 d.2).symm
  by_cases hc : E.isOver d = s d.1
  · exact (if_pos (h.trans hc)).trans (if_pos hc).symm
  · exact (if_neg fun e => hc (h.symm.trans e)).trans (if_neg hc).symm

include hx hxe in
/-- The darts at the two ends of the cut arcs are different darts. -/
theorem injective_elim_edge_comp : Function.Injective (Sum.elim x (E.edge ∘ x)) := by
  rintro (i | i) (j | j) h
  · exact congrArg inl (hx h)
  · exact absurd h.symm (hxe j i)
  · exact absurd h (hxe i j)
  · have e2 := congrArg E.edge h
    simp only [Sum.elim_inr, Function.comp_apply, E.edge_edge] at e2
    exact congrArg inr (hx e2)

/-- **The cut diagram closed up by a pairing of its end points.**  For maps `σ` of the darts
and `κ` of the end points, the cut diagram closed up by `κ` has the circles of the link diagram
in which the ends of the cut arcs are joined as `κ` says. -/
theorem numCircles_cutOpen (σ : E.Dart → E.Dart) (κ : Fin k ⊕ Fin k → Fin k ⊕ Fin k) :
    StateCircles.numCircles (E.cutOpen hx hxe).edge (Sum.map σ κ) =
      StateCircles.numCircles (StateCircles.rewire E.edge (Sum.elim x (E.edge ∘ x)) κ) σ := by
  have hatt := E.injective_elim_edge_comp hx hxe
  refine StateCircles.numCircles_sumMap_eq (E.cutEdge x) _ σ κ (Sum.elim x (E.edge ∘ x))
    ?_ ?_ ?_ (StateCircles.rewire_att E.edge hatt κ)
  · rintro (i | i)
    · exact cutEdge_x E hx i
    · exact cutEdge_edge_x E hx hxe i
  · rintro (i | i) <;> rfl
  · intro d hd
    rw [StateCircles.rewire_of_forall_ne E.edge κ hd]
    exact cutEdge_of_ne E (fun i => hd (inl i)) (fun i => hd (inr i))

/-- **The cut diagram closed up along the cut.**  Joining the two halves of every cut arc gives
the circles of the link diagram, for every state. -/
theorem numCircles_cutOpen_swap (s : E.State) :
    StateCircles.numCircles (E.cutOpen hx hxe).edge
        (Sum.map ((E.cutOpen hx hxe).smooth s) Sum.swap) =
      StateCircles.numCircles E.edge (E.smooth s) := by
  rw [cutOpen_smooth, numCircles_cutOpen,
    StateCircles.rewire_eq_self E.edge (E.injective_elim_edge_comp hx hxe)]
  rintro (i | i)
  · rfl
  · exact E.edge_edge (x i)

/-- **The Kauffman bracket of a link diagram from the diagram cut open.**  The state sum of the
cut diagram closed up by joining the two halves of every cut arc is the Kauffman bracket of the
link diagram, at every unit. -/
theorem closedSumAt_cutOpen_swap {R : Type*} [CommRing R] (A : Rˣ) :
    (E.cutOpen hx hxe).closedSumAt A Sum.swap = LinkPoly.bracketAt A E := by
  unfold TangleB.RawPD.closedSumAt LinkPoly.bracketAt
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : (E.cutOpen hx hxe).loops + StateCircles.numCircles (E.cutOpen hx hxe).edge
      (Sum.map ((E.cutOpen hx hxe).smooth s) Sum.swap) = E.numCircles s :=
    ((add_comm _ _).trans (congrArg (· + E.loops) (numCircles_cutOpen_swap E hx hxe s))).trans
      (E.numCircles_eq s).symm
  rw [h1]
  rfl

end PD

end Diagram
