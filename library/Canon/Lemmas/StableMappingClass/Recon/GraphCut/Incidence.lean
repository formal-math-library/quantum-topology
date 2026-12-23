/-
Stable graphs from their incidences, and connected multigraphs.
-/
import Canon.AlgebraicGeometry.Moduli.StableGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Incidences of stable graphs

The valence of a vertex is the number of legs and half-edges at it, so a stable graph may be given
by incidences with stability as a bound on cardinalities.  A connected graph with loops and
multiple edges has at most one vertex more than edges.

## Main definitions

* `ofIncidence`: a stable graph from its incidences.
* `Part`: a stable graph sitting in another, its legs going to legs or half-edges.

## Main results

* `valence_eq_card`, `card_vertices_le`.
-/

noncomputable section

namespace StableMappingClass.Recon.Cut

open Function Finset

/-- The two ends of an edge are joined. -/
def Adjacent {α β : Type*} (ends : β → Bool → α) (a b : α) : Prop :=
  ∃ e, ends e false = a ∧ ends e true = b

/-- A map taking adjacent points to linked ones takes linked points to linked ones. -/
theorem eqvGen_map {α β : Type*} {r : α → α → Prop} {t : β → β → Prop} (f : α → β)
    (h : ∀ a b, r a b → Relation.EqvGen t (f a) (f b)) {a b : α} (hab : Relation.EqvGen r a b) :
    Relation.EqvGen t (f a) (f b) := by
  induction hab with
  | rel a b hab => exact h a b hab
  | refl a => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

/-- A connected graph has at most one vertex more than it has edges. -/
theorem card_vertices_le {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (ends : β → Bool → α) (h : ∀ v w, Relation.EqvGen (Adjacent ends) v w) :
    Fintype.card α ≤ Fintype.card β + 1 := by
  classical
  set G := SimpleGraph.fromEdgeSet (Set.range fun e => s(ends e false, ends e true)) with hG
  have hc : G.Connected := by
    refine SimpleGraph.Connected.mk fun v w => ?_
    induction h v w with
    | rel a b hab =>
      obtain ⟨e, rfl, rfl⟩ := hab
      by_cases he : ends e false = ends e true
      · rw [he]
      · exact SimpleGraph.Adj.reachable
          ((SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨e, rfl⟩, he⟩)
    | refl a => exact SimpleGraph.Reachable.refl a
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have h1 := hc.card_vert_le_card_edgeSet_add_one
  have h2 : Nat.card G.edgeSet ≤ Fintype.card β := by
    rw [Nat.card_coe_set_eq, hG, SimpleGraph.edgeSet_fromEdgeSet]
    refine (Set.ncard_le_ncard Set.sdiff_subset (Set.finite_range _)).trans ?_
    rw [← Set.image_univ, ← Nat.card_eq_fintype_card, ← Set.ncard_univ β]
    exact Set.ncard_image_le Set.finite_univ
  rw [Nat.card_eq_fintype_card] at h1
  omega

/-- The legs and half-edges at a vertex of given incidences, counted. -/
theorem card_incidence {n E V : ℕ} (ev : Fin E → Bool → Fin V) (lv : Fin n → Fin V) (v : Fin V) :
    ((List.finRange n).filter (lv · = v)).length +
      (((List.finRange E).flatMap fun e => [(e, false), (e, true)]).filter
        fun h => ev h.1 h.2 = v).length =
      Fintype.card {s : Fin n ⊕ Fin E × Bool // Sum.elim lv (fun h => ev h.1 h.2) s = v} := by
  classical
  have key : ∀ {γ : Type} [Fintype γ] (l : List γ), l.Nodup → (∀ x, x ∈ l) → ∀ p : γ → Prop,
      ∀ [DecidablePred p], (l.filter fun x => p x).length = Fintype.card {x // p x} := by
    intro γ _ l hl hmem p _
    rw [← List.toFinset_card_of_nodup (hl.filter _), Fintype.card_subtype]
    congr 1
    ext x
    simp [hmem]
  have hnd : ((List.finRange E).flatMap fun e => [(e, false), (e, true)]).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun e _ => by simp, (List.nodup_finRange _).imp fun {e e'} hne => ?_⟩
    intro h h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> simp_all
  rw [key _ (List.nodup_finRange n) (List.mem_finRange) (lv · = v),
    key _ hnd (fun x => by rcases x with ⟨e, _ | _⟩ <;> simp)
      (fun h : Fin E × Bool => ev h.1 h.2 = v),
    ← Fintype.card_sum]
  exact (Fintype.card_congr (Equiv.subtypeSum (p := fun s : Fin n ⊕ Fin E × Bool =>
    Sum.elim lv (fun h => ev h.1 h.2) s = v))).symm

variable {g n : ℕ}

/-- The valence of a vertex is the number of legs and half-edges at it. -/
theorem valence_eq_card (Γ : StableGraph g n) (v : Fin Γ.numVertices) :
    Γ.valence v = Fintype.card {s : Γ.Slot // Γ.slotVertex s = v} := by
  rw [StableGraph.valence, StableGraph.slots, List.length_append, List.length_map, List.length_map]
  exact card_incidence Γ.endVertex Γ.legVertex v

/-- The stable graph with the given incidences. -/
@[simps] def ofIncidence (V E : ℕ) (genus : Fin V → ℕ) (ev : Fin E → Bool → Fin V)
    (lv : Fin n → Fin V) (hV : 0 < V) (hconn : ∀ v w, Relation.EqvGen (Adjacent ev) v w)
    (hg : ∑ v, genus v + E + 1 = g + V)
    (hst : ∀ v, 2 < 2 * genus v +
      Fintype.card {s : Fin n ⊕ Fin E × Bool // Sum.elim lv (fun h => ev h.1 h.2) s = v}) :
    StableGraph g n where
  numVertices := V
  numEdges := E
  genus := genus
  endVertex := ev
  legVertex := lv
  numVertices_pos := hV
  connected := hconn
  genus_eq := hg
  stable v := by
    rw [add_assoc, card_incidence]
    exact hst v

/-- A stable graph `L` sitting in the stable graph `Γ`: its vertices and edges are some of those
of `Γ`, with the same incidences, and each leg goes to a leg or half-edge at its vertex. -/
structure Part (Γ : StableGraph g n) {h m : ℕ} (L : StableGraph h m) where
  /-- The vertices. -/
  vertex : Fin L.numVertices → Fin Γ.numVertices
  /-- The edges. -/
  edge : Fin L.numEdges → Fin Γ.numEdges
  /-- The legs. -/
  leg : Fin m → Γ.Slot
  genus_vertex : ∀ v, Γ.genus (vertex v) = L.genus v
  endVertex_edge : ∀ i b, Γ.endVertex (edge i) b = vertex (L.endVertex i b)
  slotVertex_leg : ∀ j, Γ.slotVertex (leg j) = vertex (L.legVertex j)

namespace Part

variable {Γ : StableGraph g n} {h m : ℕ} {L : StableGraph h m} (q : Part Γ L)

/-- Where a leg or half-edge of the part lies. -/
def slot : L.Slot → Γ.Slot :=
  Sum.elim q.leg fun x => Sum.inr (q.edge x.1, x.2)

/-- Slots go to slots at the image of their vertex. -/
theorem slotVertex_slot (s : L.Slot) : Γ.slotVertex (q.slot s) = q.vertex (L.slotVertex s) := by
  rcases s with j | ⟨i, b⟩
  · exact q.slotVertex_leg j
  · exact q.endVertex_edge i b

/-- A part is given by its vertices, edges and legs. -/
theorem ext' {q q' : Part Γ L} (hv : q.vertex = q'.vertex) (he : q.edge = q'.edge)
    (hl : q.leg = q'.leg) : q = q' := by
  cases q
  cases q'
  simp only at hv he hl
  subst hv he hl
  rfl

instance finite : Finite (Part Γ L) :=
  Finite.of_injective (fun q => (q.vertex, q.edge, q.leg)) fun q q' h => by
    simp only [Prod.mk.injEq] at h
    exact ext' h.1 h.2.1 h.2.2

end Part

end StableMappingClass.Recon.Cut
