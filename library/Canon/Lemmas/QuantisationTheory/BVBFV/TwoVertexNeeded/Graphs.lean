/-
The graphs on two vertices and the two ends of the interval.
-/
import Canon.Lemmas.FieldTheory.BVBFV.IntervalBoundary
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.MasterFaces
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexNeeded.Model

/-!
# The graphs that see the triple edge

Put a composite field of the word `1, 2, 5` at the left end and one of the word `3, 4` at the
right end.  For either order of the constant monomial and one with coefficient `dt` there is one
graph.  Only for the monomial `dt B₀ A¹ B₁ A² B₂ A⁵` do all its edges between the bulk vertices
have one direction, and then there are three.

## Main definitions

* `QuantisationTheory.BVBFV.TwoVertexNeeded.ends`: the two variables.
* `QuantisationTheory.BVBFV.TwoVertexNeeded.partner`: the graph.

## Main results

* `QuantisationTheory.BVBFV.TwoVertexNeeded.isGraph_iff`: there is no other graph.
* `QuantisationTheory.BVBFV.TwoVertexNeeded.graphSign_reversed`: the two orders have opposite signs.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.TwoVertexNeeded

open _root_.BVBFV Manifold IntervalForms IntervalModel IntervalPropagator IntervalBoundary

section Joins

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  {ι : Type} [DecidableEq ι] {V : Interaction n M ι} {G : GaugeData n M N} {k : ℕ}
  {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}

/-- The test for two insertions that may be joined. -/
def joins (h h' : HalfEdge V G τ l) : Bool :=
  decide (h'.field = h.field.swap) &&
    match h, h' with
    | Sum.inl g, Sum.inl g' => decide (g.1 ≠ g'.1)
    | _, _ => true

/-- The test is that of joining. -/
theorem joins_iff (h h' : HalfEdge V G τ l) : joins h h' = true ↔ h.CanJoin h' := by
  have hfield : h'.field = h.field.swap ↔
      (∃ i, h.field = Sum.inl i ∧ h'.field = Sum.inr i) ∨
        ∃ i, h.field = Sum.inr i ∧ h'.field = Sum.inl i := by
    rcases h.field with i | i <;> rcases h'.field with j | j <;> simp [eq_comm]
  rw [HalfEdge.CanJoin, ← hfield]
  rcases h with g | g <;> rcases h' with g' | g'
  · simp only [joins, Bool.and_eq_true, decide_eq_true_eq]
    exact and_congr_right fun _ => ⟨fun hne _ _ e e' =>
        Sum.inl_injective e ▸ Sum.inl_injective e' ▸ hne,
      fun hne => hne g g' rfl rfl⟩
  all_goals
    simp only [joins, Bool.and_eq_true, decide_eq_true_eq]
    exact and_congr_right fun _ => ⟨fun _ a b e e' => by simp at e e', fun _ => trivial⟩

end Joins

/-- The function one at the left end. -/
def leftMark : sideForms 0 space.N data.aPart 0 :=
  ⟨endFun 1 0, isSmoothForm_endFun 1 0, fun _ hy => endFun_eq_zero_right 1 hy⟩

/-- The function one at the right end. -/
def rightMark : sideForms 0 space.N data.aPartᶜ 0 :=
  ⟨endFun 0 1, isSmoothForm_endFun 0 1, fun _ hy => endFun_eq_zero_left 1 (not_not.1 hy)⟩

/-- The composite fields at the two ends. -/
abbrev ends : List (data.variables (Fin 6)).Point :=
  [⟨Sum.inr (true, ⟨[1, 2, 5], List.cons_ne_nil _ _⟩, 0), leftMark⟩,
    ⟨Sum.inr (false, ⟨[3, 4], List.cons_ne_nil _ _⟩, 0), rightMark⟩]

/-- The two orders of the constant monomial and one with coefficient `dt`. -/
abbrev choice : Bool → Fin 2 × Fin 2 → Fin 2 → interaction.Monomial
  | true, z => ![(none : Option (Fin 2 × Fin 2)), some z]
  | false, z => ![(some z : Option (Fin 2 × Fin 2)), none]

/-- The insertions of a choice of two monomials. -/
abbrev Insertion (τ : Fin 2 → interaction.Monomial) : Type :=
  HalfEdge interaction data τ ends

/-- The insertion stands at a vertex with coefficient `dt`. -/
def atLength {τ : Fin 2 → interaction.Monomial} : Insertion τ → Bool
  | Sum.inl g => Option.isSome (show Option (Fin 2 × Fin 2) from τ g.1)
  | Sum.inr _ => false

/-- The partner of an insertion, preferably at the vertex with coefficient `dt`. -/
def partner {τ : Fin 2 → interaction.Monomial} (h : Insertion τ) : Insertion τ :=
  (((insertionList interaction data τ ends).filter atLength ++
    insertionList interaction data τ ends).find? (joins h)).getD h

/-- The graph of the partners. -/
def graph (τ : Fin 2 → interaction.Monomial) (h : Insertion τ) : Insertion τ ⊕ Fin ends.length :=
  Sum.inl (partner h)

/-- The partners are mutual, and every insertion or its partner has no other. -/
theorem partner_data : ∀ (o : Bool) (z : Fin 2 × Fin 2) (h : Insertion (choice o z)),
    partner (partner h) = h ∧ joins h (partner h) = true ∧
      ((∀ h', joins h h' = true → h' = partner h) ∨
        ∀ h', joins (partner h) h' = true → h' = h) := by
  decide +kernel

/-- No residual variable is carried. -/
theorem not_canBeLeaf {τ : Fin 2 → interaction.Monomial} (h : Insertion τ) (a : Fin ends.length) :
    ¬ h.CanBeLeaf a := fun ⟨_, r, _⟩ => IsEmpty.false r

/-- **There is one graph** for each order. -/
theorem isGraph_iff (o : Bool) (z : Fin 2 × Fin 2)
    (Γ : Insertion (choice o z) → Insertion (choice o z) ⊕ Fin ends.length) :
    IsGraph interaction data (choice o z) ends Γ ↔ Γ = graph (choice o z) := by
  constructor
  · intro hΓ
    have hleft : ∀ h, ∃ h', Γ h = Sum.inl h' := fun h => by
      rcases hh : Γ h with h' | a
      · exact ⟨h', rfl⟩
      · exact absurd (hΓ.2.1 h a hh) (not_canBeLeaf h a)
    funext h
    obtain ⟨h', hh⟩ := hleft h
    obtain ⟨hinv, -, huniq⟩ := partner_data o z h
    rcases huniq with hu | hu
    · exact hh.trans (congrArg Sum.inl (hu h' ((joins_iff h h').2 (hΓ.1 h h' hh).2)))
    · obtain ⟨g, hg⟩ := hleft (partner h)
      obtain rfl := hu g ((joins_iff _ g).2 (hΓ.1 _ g hg).2)
      exact (hΓ.1 _ _ hg).1
  · rintro rfl
    refine ⟨fun h h' e => ?_, fun h a e => Sum.inl_ne_inr.elim e, fun a ha => ?_⟩
    · obtain rfl := Sum.inl_injective e
      exact ⟨congrArg Sum.inl (partner_data o z h).1,
        (joins_iff _ _).1 (partner_data o z h).2.1⟩
    · fin_cases a <;> exact Option.some_ne_none _ |>.elim ha

/-- The edge between the bulk vertices from the constant monomial, or towards it. -/
def directed {τ : Fin 2 → interaction.Monomial} (forward : Bool) (h : Insertion τ) : Bool :=
  h.field.isLeft &&
    match h, partner h with
    | Sum.inl g, Sum.inl g' =>
        (atLength (Sum.inl g : Insertion τ) == !forward) &&
          (atLength (Sum.inl g' : Insertion τ) == forward)
    | _, _ => false

/-- The directions of the edges between the two vertices. -/
theorem directed_data : ∀ (o : Bool) (z : Fin 2 × Fin 2),
    (∃ h : Insertion (choice o z), directed true h = true) ∧
      ((∃ h : Insertion (choice o z), directed false h = true) ↔ z ≠ (0, 0)) := by
  decide +kernel

/-- Each of the two graphs has eight edges. -/
theorem edgeCount_graph : ∀ o : Bool,
    edgeCount interaction data (choice o (0, 0)) ends (graph (choice o (0, 0))) = 8 := by
  decide +kernel

/-- **The two orders have opposite signs.** -/
theorem graphSign_reversed :
    graphSign (graph (choice false (0, 0))) = -graphSign (graph (choice true (0, 0))) := by
  decide +kernel

end QuantisationTheory.BVBFV.TwoVertexNeeded

end
