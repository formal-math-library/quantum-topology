/-
The closed surface of a ribbon graph.
-/
import Canon.Combinatorics.RibbonGraph.BollobasRiordan
import Canon.Lemmas.CombinatorialMap.Realization.Genus
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ComponentEuler

/-!
# The closed surface of a ribbon graph

A ribbon graph is thickened to a surface with a disc for every vertex and a band for every edge.
When a disc is glued to each boundary circle, the result is a closed surface, of which the graph
is the 1-skeleton.  Here it is built, and the genus of the ribbon graph, which is defined by a
count of cells, is found to be the sum of the genera of its components.

## Main definitions and results

* `Combinatorics.RibbonGraph.closedMap`: the cells of the closed surface.
* `Combinatorics.RibbonGraph.exists_isOfType_part_closedMap`: the genus of a ribbon graph.
* `Combinatorics.RibbonGraph.isOfType_closedMap_iff`: the closed surface is connected of genus `g`
  exactly when the ribbon graph is connected of genus `g`.
-/

namespace Combinatorics.RibbonGraph

open Equiv.Perm Relation CombinatorialMapB

universe u

variable {V H : Type u} [Finite V] [Finite H] (G : RibbonGraph V H)

/-- The exchange of the two ends of every edge. -/
def flipPerm : Equiv.Perm H :=
  Function.Involutive.toPerm G.flip G.flip_flip

variable {G}

/-- The half-edges at one vertex are one cycle of the successor. -/
theorem vert_eq_iff_sameCycle (h h' : H) : G.vert h = G.vert h' ↔ G.next.SameCycle h h' := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · obtain ⟨n, hn⟩ := G.exists_pow_next_eq h h' e
    exact ⟨n, by simpa using hn⟩
  · obtain ⟨n, -, rfl⟩ := e.exists_pow_eq'
    clear e
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', mul_apply, G.vert_next, ih]

/-- **The closed surface** of a ribbon graph at each of whose vertices there is a half-edge, by its
cells: the vertices and edges of the graph, and a face for each boundary circle. -/
def closedMap (hV : Function.Surjective G.vert) :
    CombinatorialMapB H V G.Edge (Quotient (SameCycle.setoid (G.next⁻¹ * G.flipPerm))) where
  rot := G.next
  flip := G.flipPerm
  vert := G.vert
  edge := G.edgeOf
  face := Quotient.mk _
  flip_flip := G.flip_flip
  flip_ne := G.flip_ne
  vert_surjective := hV
  edge_surjective := Quotient.mk_surjective
  face_surjective := Quotient.mk_surjective
  vert_eq_iff := vert_eq_iff_sameCycle
  edge_eq_iff _ _ := Quotient.eq
  face_eq_iff _ _ := Quotient.eq

variable (hV : Function.Surjective G.vert)

include hV

/-- The faces are the boundary circles. -/
theorem natCard_faces :
    Nat.card (Quotient (SameCycle.setoid (G.next⁻¹ * G.flipPerm))) = G.numBoundary Set.univ := by
  have hf : G.flipOn Set.univ = G.flipPerm := Equiv.ext fun h => if_pos (Set.mem_univ _)
  have hi : G.flipPerm⁻¹ = G.flipPerm := rfl
  have hc : (G.next⁻¹ * G.flipPerm)⁻¹ = G.flipPerm * (G.next * G.flipPerm) * G.flipPerm⁻¹ := by
    rw [mul_inv_rev, inv_inv, hi, ← mul_assoc, mul_assoc]
    nth_rw 3 [← hi]
    rw [inv_mul_cancel, mul_one]
  rw [numBoundary, Set.range_eq_univ.2 hV, Set.compl_univ, Set.ncard_empty, add_zero, hf]
  refine Nat.card_congr (Quotient.congr G.flipPerm fun x y => ?_)
  change SameCycle _ _ _ ↔ SameCycle _ _ _
  rw [← sameCycle_inv, hc, sameCycle_conj, hi]

/-- Two half-edges are on one component of the closed surface exactly when a path of edges joins
their vertices. -/
theorem component_closedMap_eq_iff (d d' : H) :
    (closedMap hV).component d = (closedMap hV).component d' ↔
      EqvGen (fun u v : G.underlyingGraph.vertexSet => ∃ e, G.underlyingGraph.IsLink e u v)
        ⟨G.vert d, Set.mem_univ _⟩ ⟨G.vert d', Set.mem_univ _⟩ := by
  constructor
  · intro h
    have key : ∀ s ∈ Subgroup.closure {G.next, G.flipPerm}, ∀ d,
        EqvGen (fun u v : G.underlyingGraph.vertexSet => ∃ e, G.underlyingGraph.IsLink e u v)
          ⟨G.vert d, Set.mem_univ _⟩ ⟨G.vert (s d), Set.mem_univ _⟩ := by
      intro s hs
      induction hs using Subgroup.closure_induction with
      | mem s hs =>
        intro d
        rcases hs with rfl | rfl
        · simp only [G.vert_next]
          exact .refl _
        · exact .rel _ _ ⟨G.edgeOf d, d, rfl, rfl, rfl⟩
      | one => exact fun d => .refl _
      | mul s t _ _ hs ht => exact fun d => .trans _ _ _ (ht d) (hs (t d))
      | inv s _ hs =>
        intro d
        simpa using (hs (s⁻¹ d)).symm
    obtain ⟨⟨s, hs⟩, rfl⟩ := Quotient.exact' h
    exact (key s hs d').symm
  · intro h
    have key : ∀ u v, EqvGen
        (fun u v : G.underlyingGraph.vertexSet => ∃ e, G.underlyingGraph.IsLink e u v) u v →
        ∀ d d', G.vert d = u → G.vert d' = v →
          (closedMap hV).component d = (closedMap hV).component d' := by
      intro u v huv
      induction huv with
      | rel u v h =>
        obtain ⟨e, c, -, hu, hv⟩ := h
        intro d d' hd hd'
        rw [component_eq_of_vert_eq (M := closedMap hV) (hd.trans hu.symm),
          ← component_eq_of_vert_eq (M := closedMap hV) (hv.trans hd'.symm)]
        exact (component_flip (closedMap hV) c).symm
      | refl u => exact fun d d' hd hd' => component_eq_of_vert_eq (hd.trans hd'.symm)
      | symm u v _ h => exact fun d d' hd hd' => (h d' d hd' hd).symm
      | trans u v w _ _ h h' =>
        intro d d' hd hd'
        obtain ⟨c, hc⟩ := hV v
        exact (h d c hd hc).trans (h' c d' hc hd')
    exact key _ _ h d d' rfl rfl

/-- The components of the closed surface are those of the graph. -/
theorem natCard_component_closedMap :
    Nat.card (closedMap hV).Component = G.underlyingGraph.numComponentsB := by
  let f : (closedMap hV).Component → Quotient (EqvGen.setoid
      fun u v : G.underlyingGraph.vertexSet => ∃ e, G.underlyingGraph.IsLink e u v) :=
    Quotient.lift (fun d => Quotient.mk _ ⟨G.vert d, Set.mem_univ _⟩) fun d d' h =>
      Quotient.sound ((component_closedMap_eq_iff hV d d').1 (Quotient.sound h))
  refine Nat.card_eq_of_bijective f ⟨fun c c' h => ?_, fun q => ?_⟩
  · induction c, c' using Quotient.inductionOn₂ with
    | _ d d' => exact (component_closedMap_eq_iff hV d d').2 (Quotient.exact h)
  · induction q using Quotient.inductionOn with
    | _ u =>
      obtain ⟨d, hd⟩ := hV u
      exact ⟨(closedMap hV).component d, congrArg (Quotient.mk _) (Subtype.ext hd)⟩

omit hV in
/-- The components of the graph are those of its spanning subgraph with all edges. -/
theorem numComponentsOn_univ : G.numComponentsOn Set.univ = G.underlyingGraph.numComponentsB := by
  have h : G.underlyingGraph.vertexSet.ncard = Nat.card V := Set.ncard_univ V
  have hle : G.underlyingGraph.numComponentsB ≤ Nat.card V := by
    rw [← h, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_surjective _ Quotient.mk_surjective
  simp only [numComponentsOn, Graph.rank, h, Set.mem_univ, true_and]
  rw [← Graph.numComponentsB]
  omega

/-- **The genus of a ribbon graph** is the sum of the genera of the components of its closed
surface. -/
theorem exists_isOfType_part_closedMap : ∃ g : (closedMap hV).Component → ℕ,
    (∀ c, Surface.IsOfType ((closedMap hV).part {c}).Realization (g c) 0 0) ∧
      G.genus = ∑ᶠ c, g c := by
  have h : ∀ c, ∃ g, ((closedMap hV).part {c}).HasGenus g := fun c => by
    induction c using Quotient.inductionOn with
    | _ d => exact exists_hasGenus _ ⟨⟨d, rfl⟩⟩ (connected_part_singleton _)
  choose g hg using h
  refine ⟨g, fun c => (hasGenus_iff_isOfType _ _).1 (hg c), ?_⟩
  have := Fintype.ofFinite (closedMap hV).Component
  have hc : ∀ c, (closedMap hV).componentEulerChar c = 2 - 2 * g c := fun c => by
    have h := (hg c).2.2
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h
    exact h
  have hs := ShortProofs.TuraevViroExtended.sum_componentEulerChar (closedMap hV)
  simp only [hc, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Finset.mul_sum,
    ← Nat.card_eq_fintype_card, natCard_component_closedMap, natCard_faces hV, ← Nat.cast_sum,
    nsmul_eq_mul] at hs
  rw [finsum_eq_sum_of_fintype, genus, numComponentsOn_univ]
  omega

/-- **A connected ribbon graph.**  The closed surface is connected of genus `g` exactly when the
ribbon graph is connected of genus `g`. -/
theorem isOfType_closedMap_iff {g : ℕ} :
    Surface.IsOfType (closedMap hV).Realization g 0 0 ↔
      G.underlyingGraph.numComponentsB = 1 ∧ G.genus = g := by
  have key : ∀ g, (closedMap hV).HasGenus g →
      G.underlyingGraph.numComponentsB = 1 ∧ G.genus = g := by
    rintro g ⟨⟨d⟩, ht, hg⟩
    have h1 : G.underlyingGraph.numComponentsB = 1 := by
      rw [← natCard_component_closedMap hV, Nat.card_eq_one_iff_unique]
      refine ⟨⟨fun c c' => ?_⟩, ⟨(closedMap hV).component d⟩⟩
      induction c, c' using Quotient.inductionOn₂ with
      | _ d d' =>
        obtain ⟨s, hs, h⟩ := ht d' d
        exact Quotient.sound' ⟨⟨s, hs⟩, h⟩
    refine ⟨h1, ?_⟩
    rw [natCard_faces hV] at hg
    rw [genus, numComponentsOn_univ, h1]
    omega
  rw [← hasGenus_iff_isOfType]
  refine ⟨key g, ?_⟩
  rintro ⟨h, rfl⟩
  rw [← natCard_component_closedMap hV, Nat.card_eq_one_iff_unique] at h
  obtain ⟨_, ⟨c⟩⟩ := h
  obtain ⟨d, -⟩ := Quotient.exists_rep c
  obtain ⟨g, hg⟩ := exists_hasGenus (closedMap hV) ⟨d⟩ fun d d' => by
    obtain ⟨⟨s, hs⟩, h⟩ := Quotient.exact' (Subsingleton.elim ((closedMap hV).component d')
      ((closedMap hV).component d))
    exact ⟨s, hs, h⟩
  rwa [(key g hg).2]

end Combinatorics.RibbonGraph
