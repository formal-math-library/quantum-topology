/-
Graphs with two vertices and four leaves.
-/
import Canon.FieldTheory.BVBFV.BoundaryOperator
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexThree.Model

/-!
# Graphs with two vertices and four leaves

On two vertices of `A⁰ B₀ A¹ + A⁰ B₀ B₁` and four residual variables, those of a term of the
Laplacian and `z^{0,a}`, `z⁺_{0,b}`, a graph is given by the vertices of the four leaves: each
leaf has one possible place at a vertex and the two remaining places are joined.

## Main definitions

* `QuantisationTheory.BVBFV.TwoVertexThree.testList`: the four variables.
* `QuantisationTheory.BVBFV.TwoVertexThree.graphOf`: the graph with leaves at given vertices.

## Main results

* `QuantisationTheory.BVBFV.TwoVertexThree.sum_isGraph`: **the graphs.**
* `QuantisationTheory.BVBFV.TwoVertexThree.isValid_iff`: the possible vertices of the leaves.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

noncomputable section

namespace QuantisationTheory.BVBFV.TwoVertexThree

open _root_.BVBFV

/-! ### Places -/

/-- A place of a field: a vertex and a position. -/
abbrev Slot : Type :=
  Fin 2 × Fin 3

/-- The position of a field in a monomial. -/
def slotIndex : Fin 2 ⊕ Fin 2 → Fin 3
  | Sum.inl i => if i = 0 then 0 else 2
  | Sum.inr i => if i = 0 then 1 else 2

/-- The fields of the four leaves. -/
def leafField (i : Fin 2) : Fin 4 → Fin 2 ⊕ Fin 2 :=
  ![Sum.inr i, Sum.inl i, Sum.inl 0, Sum.inr 0]

/-- The place of a leaf at a given vertex. -/
def leafSlot (i : Fin 2) (place : Fin 4 → Fin 2) (a : Fin 4) : Slot :=
  (place a, slotIndex (leafField i a))

/-- All places, in order. -/
def allSlots : List Slot :=
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)]

/-- What stands at a place: a leaf, or the edge to the other free place. -/
def graphCode (i : Fin 2) (place : Fin 4 → Fin 2) (h : Slot) : Slot ⊕ Fin 4 :=
  match (List.finRange 4).find? (fun a => decide (leafSlot i place a = h)) with
  | some a => Sum.inr a
  | none => Sum.inl ((allSlots.find? fun g =>
      decide (g ≠ h ∧ ∀ a, leafSlot i place a ≠ g)).getD h)

/-- The vertices of the leaves give a graph. -/
def IsValid (τ : Fin 2 → Bool) (i : Fin 2) (place : Fin 4 → Fin 2) : Prop :=
  (∀ a, slotField (τ (place a)) (slotIndex (leafField i a)) = leafField i a) ∧
    Function.Injective (leafSlot i place) ∧
      ∀ h, ∀ h', graphCode i place h = Sum.inl h' → h.1 ≠ h'.1 ∧
        slotField (τ h'.1) h'.2 = (slotField (τ h.1) h.2).swap

instance (τ : Fin 2 → Bool) (i : Fin 2) (place : Fin 4 → Fin 2) :
    Decidable (IsValid τ i place) := by
  unfold IsValid
  infer_instance

set_option synthInstance.maxSize 4000 in
/-- A field fixes its position. -/
theorem slot_eq_slotIndex : ∀ (t : Bool) (p : Fin 3), p = slotIndex (slotField t p) := by
  decide +kernel

set_option synthInstance.maxSize 4000 in
/-- With leaves at different places a leaf stands at its place, and the two other places are
joined. -/
theorem graphCode_spec : ∀ (i : Fin 2) (place : Fin 4 → Fin 2),
    Function.Injective (leafSlot i place) →
      (∀ a, graphCode i place (leafSlot i place a) = Sum.inr a) ∧
      (∀ h h', (∀ a, leafSlot i place a ≠ h) → (∀ a, leafSlot i place a ≠ h') → h ≠ h' →
        graphCode i place h = Sum.inl h') ∧
      (∀ h h', graphCode i place h = Sum.inl h' → graphCode i place h' = Sum.inl h) ∧
      ∀ h a, graphCode i place h = Sum.inr a → leafSlot i place a = h := by
  decide +kernel

set_option synthInstance.maxSize 4000 in
/-- **The possible vertices of the leaves**: the monomials differ, and the leaves of the same
component at one kind of place are at different vertices. -/
theorem isValid_iff : ∀ (τ : Fin 2 → Bool) (i : Fin 2) (place : Fin 4 → Fin 2),
    IsValid τ i place ↔ τ 0 ≠ τ 1 ∧
      if i = 0 then place 0 ≠ place 3 ∧ place 1 ≠ place 2
      else τ (place 0) = false ∧ τ (place 1) = true ∧ place 2 ≠ place 3 := by
  decide +kernel

set_option synthInstance.maxSize 4000 in
/-- A valid graph has one edge, from a unique place of an `A`. -/
theorem exists_tail_of_isValid : ∀ (τ : Fin 2 → Bool) (i : Fin 2) (place : Fin 4 → Fin 2),
    IsValid τ i place → ∃ h₀ : Slot, ∀ h : Slot,
      ((graphCode i place h).isLeft ∧ (slotField (τ h.1) h.2).isLeft) ↔ h = h₀ := by
  decide +kernel

set_option synthInstance.maxSize 4000 in
/-- A valid graph has two joined places. -/
theorem card_joined_of_isValid : ∀ (τ : Fin 2 → Bool) (i : Fin 2) (place : Fin 4 → Fin 2),
    IsValid τ i place →
      (Finset.univ.filter fun h : Slot => (graphCode i place h).isLeft = true).card = 2 := by
  decide +kernel

/-! ### The variables and the graphs -/

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]
  [IsManifold (𝓡∂ (2 + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
  [IsManifold (𝓡 2) ∞ N]
  {G : GaugeData 2 M N}

variable (G) in
/-- The variables: a term of the Laplacian, then `z^{0,a}` and `z⁺_{0,b}`. -/
abbrev testList (i : Fin 2) (r ra rb : G.Res) : List (G.variables (Fin 2)).Point :=
  [residualPoint G false i r, residualPoint G true i r, residualPoint G true 0 ra,
    residualPoint G false 0 rb]

variable {τ : Fin 2 → Bool} {i : Fin 2} {r ra rb : G.Res}

variable (G τ i r ra rb) in
/-- The insertions at two vertices and the four variables. -/
abbrev Insertion : Type :=
  HalfEdge (interaction M) G τ (testList G i r ra rb)

/-- The place of an insertion. -/
def toSlot : Insertion G τ i r ra rb → Slot
  | Sum.inl h => (h.1, h.2)
  | Sum.inr g => Fin.elim0 (show Fin 0 from g.1)

/-- The insertion at a place. -/
def ofSlot (h : Slot) : Insertion G τ i r ra rb :=
  Sum.inl ⟨h.1, h.2⟩

omit [IsManifold (𝓡∂ (2 + 1)) ∞ M] in
theorem ofSlot_toSlot (h : Insertion G τ i r ra rb) : ofSlot (toSlot h) = h := by
  rcases h with h | g
  · rfl
  · exact Fin.elim0 (show Fin 0 from g.1)

omit [IsManifold (𝓡∂ (2 + 1)) ∞ M] in
theorem toSlot_ofSlot (h : Slot) : toSlot (ofSlot h : Insertion G τ i r ra rb) = h :=
  rfl

omit [IsManifold (𝓡∂ (2 + 1)) ∞ M] in
/-- The field at an insertion. -/
theorem field_eq (h : Insertion G τ i r ra rb) :
    h.field = slotField (τ (toSlot h).1) (toSlot h).2 := by
  rcases h with h | g
  · rfl
  · exact Fin.elim0 (show Fin 0 from g.1)

omit [IsManifold (𝓡∂ (2 + 1)) ∞ M] in
/-- A leaf is any insertion of its field. -/
theorem canBeLeaf_iff (h : Insertion G τ i r ra rb) (a : Fin 4) :
    h.CanBeLeaf (show Fin (testList G i r ra rb).length from a) ↔ h.field = leafField i a := by
  constructor
  · rintro ⟨j, s, ⟨hf, hl⟩ | ⟨hf, hl⟩⟩ <;> fin_cases a <;>
      (have h2 := Sum.inl_injective (hl :)
       simp_all [leafField, Prod.ext_iff])
  · intro hf
    fin_cases a
    · exact ⟨i, r, Or.inr ⟨hf, rfl⟩⟩
    · exact ⟨i, r, Or.inl ⟨hf, rfl⟩⟩
    · exact ⟨0, ra, Or.inl ⟨hf, rfl⟩⟩
    · exact ⟨0, rb, Or.inr ⟨hf, rfl⟩⟩

omit [IsManifold (𝓡∂ (2 + 1)) ∞ M] in
/-- All four variables are residual. -/
theorem block?_testList (a : Fin (testList G i r ra rb).length) :
    CompositeIndex.block? ((testList G i r ra rb).get a).1 = none := by
  revert a
  show ∀ a : Fin 4, _
  intro a
  fin_cases a <;> rfl

variable (G τ r ra rb) in
/-- The graph with leaves at given vertices. -/
def graphOf (i : Fin 2) (place : Fin 4 → Fin 2) (h : Insertion G τ i r ra rb) :
    Insertion G τ i r ra rb ⊕ Fin (testList G i r ra rb).length :=
  (graphCode i place (toSlot h)).map ofSlot id

omit [IsManifold (𝓡∂ (2 + 1)) ∞ M] in
/-- Valid vertices give graphs. -/
theorem isGraph_graphOf {place : Fin 4 → Fin 2} (hv : IsValid τ i place) :
    IsGraph (interaction M) G τ (testList G i r ra rb) (graphOf G τ r ra rb i place) := by
  obtain ⟨hleaf, hinj, hedge⟩ := hv
  obtain ⟨hat, -, hback, hinv⟩ := graphCode_spec i place hinj
  refine ⟨fun h h' e => ?_, fun h a e => ?_, fun a _ => ?_⟩
  · unfold graphOf at e ⊢
    rcases hc : graphCode i place (toSlot h) with g | a
    · rw [hc, Sum.map_inl, Sum.inl.injEq] at e
      subst e
      obtain ⟨hne, hf⟩ := hedge _ _ hc
      refine ⟨by rw [toSlot_ofSlot, hback _ _ hc, Sum.map_inl, ofSlot_toSlot], ?_, ?_⟩
      · rw [field_eq, field_eq, toSlot_ofSlot, hf]
        rcases slotField (τ (toSlot h).1) (toSlot h).2 with j | j
        · exact Or.inl ⟨j, rfl, rfl⟩
        · exact Or.inr ⟨j, rfl, rfl⟩
      · rintro g₁ g₂ rfl h₂
        exact fun e => hne (e.trans (congrArg Prod.fst (congrArg toSlot h₂)).symm)
    · rw [hc, Sum.map_inr] at e
      exact absurd e Sum.inr_ne_inl
  · unfold graphOf at e
    rcases hc : graphCode i place (toSlot h) with g | b
    · rw [hc, Sum.map_inl] at e
      exact absurd e Sum.inl_ne_inr
    · rw [hc, Sum.map_inr, Sum.inr.injEq] at e
      subst e
      refine (canBeLeaf_iff h b).2 ?_
      rw [field_eq, ← hinv _ _ hc]
      exact hleaf b
  · refine ⟨ofSlot (leafSlot i place a), ?_, fun h e => ?_⟩
    · show (graphCode i place (toSlot (ofSlot _))).map ofSlot id = _
      rw [toSlot_ofSlot, hat, Sum.map_inr]
      rfl
    · simp only [graphOf] at e
      rcases hc : graphCode i place (toSlot h) with g | b
      · rw [hc, Sum.map_inl] at e
        exact absurd e Sum.inl_ne_inr
      · rw [hc, Sum.map_inr, Sum.inr.injEq] at e
        subst e
        rw [id_eq, hinv _ _ hc, ofSlot_toSlot]

omit [IsManifold (𝓡∂ (2 + 1)) ∞ M] in
/-- Every graph has leaves at valid vertices. -/
theorem exists_eq_graphOf
    {Q : Insertion G τ i r ra rb → Insertion G τ i r ra rb ⊕ Fin (testList G i r ra rb).length}
    (hQ : IsGraph (interaction M) G τ (testList G i r ra rb) Q) :
    ∃ place, IsValid τ i place ∧ graphOf G τ r ra rb i place = Q := by
  choose at' hat huniq using fun a : Fin 4 =>
    hQ.2.2 (show Fin (testList G i r ra rb).length from a) (block?_testList _)
  set place : Fin 4 → Fin 2 := fun a => (toSlot (at' a)).1 with hplace
  have hfield : ∀ a, (at' a).field = leafField i a := fun a =>
    (canBeLeaf_iff _ a).1 (hQ.2.1 _ _ (hat a))
  have hslot : ∀ a, leafSlot i place a = toSlot (at' a) := fun a => by
    refine Prod.ext rfl ?_
    show slotIndex (leafField i a) = _
    rw [← hfield, field_eq]
    exact (slot_eq_slotIndex _ _).symm
  have hinj : Function.Injective (leafSlot i place) := fun a b e => by
    rw [hslot, hslot] at e
    have h := congrArg (ofSlot (G := G) (τ := τ) (i := i) (r := r) (ra := ra) (rb := rb)) e
    rw [ofSlot_toSlot, ofSlot_toSlot] at h
    exact Sum.inr_injective ((hat a).symm.trans ((congrArg Q h).trans (hat b)))
  have hfree : ∀ h h', Q h = Sum.inl h' → ∀ a, leafSlot i place a ≠ toSlot h :=
    fun h h' e a ea => by
    rw [hslot] at ea
    have h1 : at' a = h := by rw [← ofSlot_toSlot (at' a), ea, ofSlot_toSlot]
    rw [← h1, hat a] at e
    exact Sum.inr_ne_inl e
  obtain ⟨hcat, hjoin, hback, -⟩ := graphCode_spec i place hinj
  have hcode : ∀ h, graphCode i place (toSlot h) = (Q h).map toSlot id := fun h => by
    rcases e : Q h with h' | a
    · obtain ⟨e', hj⟩ := hQ.1 h h' e
      refine hjoin _ _ (hfree h h' e) (hfree h' h e') fun es => ?_
      have hh : h = h' := by rw [← ofSlot_toSlot h, es, ofSlot_toSlot]
      subst hh
      rcases h with g | g
      · exact hj.2 g g rfl rfl rfl
      · exact Fin.elim0 (show Fin 0 from g.1)
    · have ha : h = at' a := huniq a h e
      subst ha
      rw [← hslot]
      exact hcat a
  refine ⟨place, ⟨fun a => ?_, hinj, fun g g' e => ?_⟩, funext fun h => ?_⟩
  · conv_rhs => rw [← hfield a, field_eq, ← hslot]
    rfl
  · obtain ⟨h, rfl⟩ : ∃ h : Insertion G τ i r ra rb, toSlot h = g := ⟨_, toSlot_ofSlot g⟩
    rw [hcode] at e
    rcases eQ : Q h with h' | a
    · rw [eQ, Sum.map_inl, Sum.inl.injEq] at e
      subst e
      obtain ⟨-, hj⟩ := hQ.1 h h' eQ
      rw [← field_eq, ← field_eq]
      refine ⟨?_, ?_⟩
      · rcases h with g | g <;> rcases h' with g' | g'
        · exact hj.2 g g' rfl rfl
        all_goals first
          | exact Fin.elim0 (show Fin 0 from g.1)
          | exact Fin.elim0 (show Fin 0 from g'.1)
      · rcases hj.1 with ⟨j, h1, h2⟩ | ⟨j, h1, h2⟩ <;> rw [h1, h2] <;> rfl
    · rw [eQ, Sum.map_inr] at e
      exact absurd e Sum.inr_ne_inl
  · show (graphCode i place (toSlot h)).map ofSlot id = Q h
    rw [hcode]
    rcases Q h with h' | a
    · exact congrArg Sum.inl (ofSlot_toSlot h')
    · rfl

omit [IsManifold (𝓡∂ (2 + 1)) ∞ M] in
/-- Different valid vertices give different graphs. -/
theorem graphOf_injective {place place' : Fin 4 → Fin 2} (hv : IsValid τ i place)
    (hv' : IsValid τ i place')
    (e : graphOf G τ r ra rb i place = graphOf G τ r ra rb i place') : place = place' := by
  funext a
  have h := congrFun e (ofSlot (leafSlot i place a))
  simp only [graphOf, toSlot_ofSlot, (graphCode_spec i place hv.2.1).1 a, Sum.map_inr] at h
  rcases hc : graphCode i place' (leafSlot i place a) with g | b
  · rw [hc, Sum.map_inl] at h
    exact absurd h Sum.inr_ne_inl
  · rw [hc, Sum.map_inr, Sum.inr.injEq, id_eq, id_eq] at h
    subst h
    exact (congrArg Prod.fst ((graphCode_spec i place' hv'.2.1).2.2.2 _ _ hc)).symm

omit [IsManifold (𝓡∂ (2 + 1)) ∞ M] in
open Classical in
/-- **The graphs are given by the valid vertices of the leaves.** -/
theorem sum_isGraph {R : Type*} [AddCommMonoid R]
    (f : (Insertion G τ i r ra rb → Insertion G τ i r ra rb ⊕ Fin (testList G i r ra rb).length) →
      R) :
    ∑ Q ∈ Finset.univ.filter (IsGraph (interaction M) G τ (testList G i r ra rb)), f Q =
      ∑ place ∈ Finset.univ.filter (IsValid τ i), f (graphOf G τ r ra rb i place) := by
  have himage : Finset.univ.filter (IsGraph (interaction M) G τ (testList G i r ra rb)) =
      (Finset.univ.filter (IsValid τ i)).image (graphOf G τ r ra rb i) := by
    ext Q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨exists_eq_graphOf, fun ⟨place, hv, e⟩ => e ▸ isGraph_graphOf hv⟩
  rw [himage, Finset.sum_image]
  intro p hp p' hp' e
  exact graphOf_injective (Finset.mem_filter.1 hp).2 (Finset.mem_filter.1 hp').2 e

omit [IsManifold (𝓡∂ (2 + 1)) ∞ M] in
/-- A graph of these has one edge. -/
theorem edgeCount_graphOf {place : Fin 4 → Fin 2} (hv : IsValid τ i place) :
    edgeCount (interaction M) G τ (testList G i r ra rb) (graphOf G τ r ra rb i place) = 1 := by
  have h : (Finset.univ.filter fun h : Insertion G τ i r ra rb =>
      (graphOf G τ r ra rb i place h).isLeft = true).card = 2 := by
    refine (Finset.card_bij (fun h _ => toSlot h) (fun h hh => ?_) (fun h _ h' _ e => ?_)
      fun g hg => ?_).trans (card_joined_of_isValid τ i place hv)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      revert hh
      unfold graphOf
      rcases graphCode i place (toSlot h) with g | a <;> exact id
    · rw [← ofSlot_toSlot h, e, ofSlot_toSlot]
    · refine ⟨ofSlot g, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      revert hg
      unfold graphOf
      rw [toSlot_ofSlot]
      rcases graphCode i place g with g' | a <;> exact id
  simp only [edgeCount, h, Nat.div_self two_pos]

end QuantisationTheory.BVBFV.TwoVertexThree

end
