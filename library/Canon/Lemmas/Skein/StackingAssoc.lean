/-
The stacking product of relative graphs is associative: the relative graphs `(f.stack g).stack h`
and `f.stack (g.stack h)` have the same class.  Their graphs are isomorphic, and the isomorphism
carries the map of the first, with the heights `[0, 1/4]`, `[1/4, 1/2]`, `[1/2, 1]` changed to
`[0, 1/2]`, `[1/2, 3/4]`, `[3/4, 1]`, to the map of the second up to a reparametrisation of the
edge made of three edges.  Used by the tests of the relative graph algebra.
-/
import Canon.Lemmas.Skein.StackingUnit

universe u

open unitInterval

noncomputable section

namespace Skein

open SikoraGraph CellMap

variable {X : Type u} [TopologicalSpace X] {x₀ : X} {n : ℕ}

/-- The map of the unit interval that carries `[0, 1/4]`, `[1/4, 1/2]` and `[1/2, 1]` linearly
onto `[0, 1/2]`, `[1/2, 3/4]` and `[3/4, 1]`. -/
def assocHeight : C(I, I) :=
  ⟨fun t ↦ Set.projIcc 0 1 zero_le_one
    (min (2 * (t : ℝ)) (min ((t : ℝ) + 1 / 4) ((t : ℝ) / 2 + 1 / 2))), by fun_prop⟩

/-- The reparametrisation of heights for associativity carries the first quarter of the unit
interval to the first half. -/
theorem assocHeight_lower_lower (t : I) :
    assocHeight (lowerHalf (lowerHalf t)) = lowerHalf t := by
  have h : min (2 * (lowerHalf (lowerHalf t) : ℝ)) (min ((lowerHalf (lowerHalf t) : ℝ) + 1 / 4)
      ((lowerHalf (lowerHalf t) : ℝ) / 2 + 1 / 2)) = (lowerHalf t : ℝ) := by
    rw [coe_lowerHalf (lowerHalf t), coe_lowerHalf t, min_eq_left]
    · ring
    · exact le_min (by linarith [t.2.2]) (by linarith [t.2.1, t.2.2])
  exact (congrArg (Set.projIcc 0 1 zero_le_one) h).trans (Set.projIcc_val zero_le_one _)

/-- The reparametrisation of heights for associativity carries the second quarter of the unit
interval to the third quarter. -/
theorem assocHeight_lower_upper (t : I) :
    assocHeight (lowerHalf (upperHalf t)) = upperHalf (lowerHalf t) := by
  have h : min (2 * (lowerHalf (upperHalf t) : ℝ)) (min ((lowerHalf (upperHalf t) : ℝ) + 1 / 4)
      ((lowerHalf (upperHalf t) : ℝ) / 2 + 1 / 2)) = (upperHalf (lowerHalf t) : ℝ) := by
    rw [coe_lowerHalf (upperHalf t), coe_upperHalf t, coe_upperHalf (lowerHalf t),
      coe_lowerHalf t, min_eq_right, min_eq_left]
    · ring
    · linarith [t.2.2]
    · exact le_trans (min_le_left _ _) (by linarith [t.2.1])
  exact (congrArg (Set.projIcc 0 1 zero_le_one) h).trans (Set.projIcc_val zero_le_one _)

/-- The reparametrisation of heights for associativity carries the second half of the unit interval
to the last quarter. -/
theorem assocHeight_upper (t : I) : assocHeight (upperHalf t) = upperHalf (upperHalf t) := by
  have h : min (2 * (upperHalf t : ℝ)) (min ((upperHalf t : ℝ) + 1 / 4)
      ((upperHalf t : ℝ) / 2 + 1 / 2)) = (upperHalf (upperHalf t) : ℝ) := by
    rw [coe_upperHalf (upperHalf t), coe_upperHalf t, min_eq_right, min_eq_right]
    · linarith [t.2.1]
    · exact le_trans (min_le_right _ _) (by linarith [t.2.1])
  exact (congrArg (Set.projIcc 0 1 zero_le_one) h).trans (Set.projIcc_val zero_le_one _)

/-- The reparametrisation of heights for associativity fixes `0`. -/
theorem assocHeight_zero : assocHeight 0 = 0 :=
  (congrArg assocHeight ((congrArg lowerHalf lowerHalf_zero).trans lowerHalf_zero).symm).trans
    ((assocHeight_lower_lower 0).trans lowerHalf_zero)

/-- The reparametrisation of heights for associativity fixes `1`. -/
theorem assocHeight_one : assocHeight 1 = 1 :=
  (congrArg assocHeight upperHalf_one.symm).trans
    ((assocHeight_upper 1).trans ((congrArg upperHalf upperHalf_one).trans upperHalf_one))

/-- An element of the first summand lies in the pair `{inl a, inr b}` if and only if it is `a`. -/
theorem inl_mem_pair {α β : Type*} {x a : α} {b : β} :
    (.inl x : α ⊕ β) ∈ ({.inl a, .inr b} : Set (α ⊕ β)) ↔ x = a :=
  ⟨fun H ↦ H.elim (fun H' ↦ Sum.inl_injective H') fun H' ↦ absurd H' Sum.inl_ne_inr,
    fun H ↦ Or.inl (congrArg Sum.inl H)⟩

/-- An element of the second summand lies in the pair `{inl a, inr b}` if and only if it is `b`. -/
theorem inr_mem_pair {α β : Type*} {y : β} {a : α} {b : β} :
    (.inr y : α ⊕ β) ∈ ({.inl a, .inr b} : Set (α ⊕ β)) ↔ y = b :=
  ⟨fun H ↦ H.elim (fun H' ↦ absurd H' Sum.inr_ne_inl) fun H' ↦ Sum.inr_injective H',
    fun H ↦ Or.inr (congrArg Sum.inr H)⟩

/-- Reassociating a triple sum commutes with the maps of the three summands. -/
theorem sumAssoc_map {α β γ α' β' γ' : Type*} (F : α → α') (G : β → β') (H : γ → γ')
    (w : (α ⊕ β) ⊕ γ) :
    Sum.map F (Sum.map G H) (Equiv.sumAssoc α β γ w) =
      Equiv.sumAssoc α' β' γ' (Sum.map (Sum.map F G) H w) := by
  rcases w with (a | b) | c <;> rfl

namespace RelGraphRep

variable (f g h : RelGraphRep X x₀ n)

/-! ### The stacking product is associative -/

/-- The vertex of `f.stack (g.stack h)` that is a given vertex of `(f.stack g).stack h`. -/
def assocVertFun : ((f.stack g).stackGraph h).V → (f.stackGraph (g.stack h)).V
  | ⟨.inl ⟨.inl a, ha⟩, _⟩ => ⟨.inl a, fun H ↦ ha (inl_mem_pair.2 (inl_mem_pair.1 H))⟩
  | ⟨.inl ⟨.inr b, hb⟩, hu⟩ =>
    ⟨.inr ⟨.inl b, fun H ↦ hu (inl_mem_pair.2
        (Subtype.ext (congrArg Sum.inr (inl_mem_pair.1 H))))⟩,
      fun H ↦ hb (inr_mem_pair.2 (Sum.inl_injective (congrArg Subtype.val (inr_mem_pair.1 H))))⟩
  | ⟨.inr c, hu⟩ =>
    ⟨.inr ⟨.inr c, fun H ↦ hu (inr_mem_pair.2 (inr_mem_pair.1 H))⟩,
      fun H ↦ Sum.inr_ne_inl (congrArg Subtype.val (inr_mem_pair.1 H))⟩

/-- The map of vertices for associativity is the reassociation of the triple sum of the vertices of
the three graphs. -/
theorem assocVertFun_val (u : ((f.stack g).stackGraph h).V) :
    Sum.map id Subtype.val (assocVertFun f g h u).1 =
      Equiv.sumAssoc f.graph.V g.graph.V h.graph.V (Sum.map Subtype.val id u.1) := by
  obtain ⟨⟨a | b, h1⟩ | c, h2⟩ := u <;> rfl

/-- The vertices of `(f.stack g).stack h` are the vertices of `f.stack (g.stack h)`. -/
def assocVert : ((f.stack g).stackGraph h).V ≃ (f.stackGraph (g.stack h)).V :=
  Equiv.ofBijective (assocVertFun f g h) <| by
    constructor
    · intro u u' H
      have H' := (assocVertFun_val f g h u).symm.trans ((congrArg
        (fun w : (f.stackGraph (g.stack h)).V ↦ Sum.map id Subtype.val w.1) H).trans
          (assocVertFun_val f g h u'))
      exact Subtype.ext (Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩
        ((Equiv.sumAssoc _ _ _).injective H'))
    · rintro ⟨a | ⟨b | c, h1⟩, h2⟩
      · exact ⟨⟨.inl ⟨.inl a, fun H ↦ h2 (inl_mem_pair.2 (inl_mem_pair.1 H))⟩,
          fun H ↦ Sum.inl_ne_inr (congrArg Subtype.val (inl_mem_pair.1 H))⟩, rfl⟩
      · exact ⟨⟨.inl ⟨.inr b, fun H ↦ h2 (inr_mem_pair.2
            (Subtype.ext (congrArg Sum.inl (inr_mem_pair.1 H))))⟩,
          fun H ↦ h1 (inl_mem_pair.2 (Sum.inr_injective
            (congrArg Subtype.val (inl_mem_pair.1 H))))⟩, rfl⟩
      · exact ⟨⟨.inr c, fun H ↦ h1 (inr_mem_pair.2 (inr_mem_pair.1 H))⟩, rfl⟩

/-- The edge of `f.stack (g.stack h)` that is a given edge of `(f.stack g).stack h`. -/
def assocEdgeFun : ((f.stack g).stackGraph h).E → (f.stackGraph (g.stack h)).E
  | ⟨.inl ⟨.inl a, _⟩, _⟩ => ⟨.inl a, Sum.inl_ne_inr⟩
  | ⟨.inl ⟨.inr b, hb⟩, _⟩ =>
    ⟨.inr ⟨.inl b, Sum.inl_ne_inr⟩, fun H ↦ hb (congrArg Sum.inr (Sum.inl_injective
      ((congrArg (fun e : (g.stackGraph h).E ↦ e.1) (Sum.inr_injective H)).trans
        (g.firstEdge_stack_val h))))⟩
  | ⟨.inr c, hc⟩ =>
    ⟨.inr ⟨.inr c, fun H ↦ hc (congrArg Sum.inr (Sum.inr_injective H))⟩,
      fun H ↦ Sum.inr_ne_inl ((congrArg (fun e : (g.stackGraph h).E ↦ e.1)
        (Sum.inr_injective H)).trans (g.firstEdge_stack_val h))⟩

/-- The map of edges for associativity is the reassociation of the triple sum of the edges of the
three graphs. -/
theorem assocEdgeFun_val (e : ((f.stack g).stackGraph h).E) :
    Sum.map id Subtype.val (assocEdgeFun f g h e).1 =
      Equiv.sumAssoc f.graph.E g.graph.E h.graph.E (Sum.map Subtype.val id e.1) := by
  obtain ⟨⟨a | b, h1⟩ | c, h2⟩ := e <;> rfl

/-- The edges of `(f.stack g).stack h` are the edges of `f.stack (g.stack h)`. -/
def assocEdge : ((f.stack g).stackGraph h).E ≃ (f.stackGraph (g.stack h)).E :=
  Equiv.ofBijective (assocEdgeFun f g h) <| by
    constructor
    · intro e e' H
      have H' := (assocEdgeFun_val f g h e).symm.trans ((congrArg
        (fun w : (f.stackGraph (g.stack h)).E ↦ Sum.map id Subtype.val w.1) H).trans
          (assocEdgeFun_val f g h e'))
      exact Subtype.ext (Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩
        ((Equiv.sumAssoc _ _ _).injective H'))
    · rintro ⟨a | ⟨b | c, h1⟩, h2⟩
      · exact ⟨⟨.inl ⟨.inl a, Sum.inl_ne_inr⟩, Sum.inl_ne_inr⟩, rfl⟩
      · exact ⟨⟨.inl ⟨.inr b, fun H ↦ h2 (congrArg Sum.inr (Subtype.ext
          ((congrArg Sum.inl (Sum.inr_injective H)).trans (g.firstEdge_stack_val h).symm)))⟩,
          Sum.inl_ne_inr⟩, rfl⟩
      · exact ⟨⟨.inr c, fun H ↦ h1 (congrArg Sum.inr (Sum.inr_injective H))⟩, rfl⟩

/-- The six kinds of edges of `(f.stack g).stack h`: an edge of `h`; an edge of `f` other than
its last edge; an edge of `g` other than its last edge; the last edge of `g`, if it is not its
first edge; and the last edge of `f`, joined to the first edge of `g`, which is or is not the last
edge of `g`. -/
theorem assoc_cases (e : ((f.stack g).stackGraph h).E) :
    (∃ (c : h.graph.E) (hc : (.inr c : (f.stackGraph g).E ⊕ h.graph.E) ≠ .inr h.firstEdge),
      e = ⟨.inr c, hc⟩) ∨
    (∃ (a : f.graph.E) (h1 : (.inl a : f.graph.E ⊕ g.graph.E) ≠ .inr g.firstEdge)
      (h2 : (.inl ⟨.inl a, h1⟩ : (f.stackGraph g).E ⊕ h.graph.E) ≠ .inr h.firstEdge),
      a ≠ f.lastEdge ∧ e = ⟨.inl ⟨.inl a, h1⟩, h2⟩) ∨
    (∃ (b : g.graph.E) (h1 : (.inr b : f.graph.E ⊕ g.graph.E) ≠ .inr g.firstEdge)
      (h2 : (.inl ⟨.inr b, h1⟩ : (f.stackGraph g).E ⊕ h.graph.E) ≠ .inr h.firstEdge),
      b ≠ g.lastEdge ∧ e = ⟨.inl ⟨.inr b, h1⟩, h2⟩) ∨
    (∃ (h1 : (.inr g.lastEdge : f.graph.E ⊕ g.graph.E) ≠ .inr g.firstEdge)
      (h2 : (.inl ⟨.inr g.lastEdge, h1⟩ : (f.stackGraph g).E ⊕ h.graph.E) ≠ .inr h.firstEdge),
      g.firstEdge ≠ g.lastEdge ∧ e = ⟨.inl ⟨.inr g.lastEdge, h1⟩, h2⟩) ∨
    (∃ (h1 : (.inl f.lastEdge : f.graph.E ⊕ g.graph.E) ≠ .inr g.firstEdge)
      (h2 : (.inl ⟨.inl f.lastEdge, h1⟩ : (f.stackGraph g).E ⊕ h.graph.E) ≠ .inr h.firstEdge),
      g.firstEdge ≠ g.lastEdge ∧ e = ⟨.inl ⟨.inl f.lastEdge, h1⟩, h2⟩) ∨
    (∃ (h1 : (.inl f.lastEdge : f.graph.E ⊕ g.graph.E) ≠ .inr g.firstEdge)
      (h2 : (.inl ⟨.inl f.lastEdge, h1⟩ : (f.stackGraph g).E ⊕ h.graph.E) ≠ .inr h.firstEdge),
      g.firstEdge = g.lastEdge ∧ e = ⟨.inl ⟨.inl f.lastEdge, h1⟩, h2⟩) := by
  obtain ⟨⟨a | b, h1⟩ | c, h2⟩ := e
  · by_cases ha : a = f.lastEdge
    · subst ha
      by_cases hg : g.firstEdge = g.lastEdge
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, hg, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, hg, rfl⟩))))
    · exact Or.inr (Or.inl ⟨a, h1, h2, ha, rfl⟩)
  · by_cases hb : b = g.lastEdge
    · subst hb
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, fun H ↦ h1 (congrArg Sum.inr H.symm), rfl⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨b, h1, h2, hb, rfl⟩))
  · exact Or.inl ⟨c, h2, rfl⟩

/-- The last of the edges of `f`, `g` and `h` on an edge of `(f.stack g).stack h` is the last of
them on the corresponding edge of `f.stack (g.stack h)`. -/
theorem stackEdge_assocEdge (e : ((f.stack g).stackGraph h).E) :
    Sum.map id (g.stackEdge h true) (f.stackEdge (g.stack h) true (assocEdge f g h e)) =
      Equiv.sumAssoc f.graph.E g.graph.E h.graph.E
        (Sum.map (f.stackEdge g true) id ((f.stack g).stackEdge h true e)) := by
  rcases assoc_cases f g h e with ⟨c, hc, rfl⟩ | ⟨a, h1, h2, ha, rfl⟩ | ⟨b, h1, h2, hb, rfl⟩ |
    ⟨h1, h2, hg, rfl⟩ | ⟨h1, h2, hg, rfl⟩ | ⟨h1, h2, hg, rfl⟩
  · have hA : (f.stack g).stackEdge h true ⟨.inr c, hc⟩ = .inr c :=
      (f.stack g).stackEdge_true_of_ne h (e := ⟨.inr c, hc⟩) fun H ↦ Sum.inr_ne_inl H
    have hB : f.stackEdge (g.stack h) true (assocEdge f g h ⟨.inr c, hc⟩) =
        (assocEdge f g h ⟨.inr c, hc⟩).1 :=
      f.stackEdge_true_of_ne (g.stack h) fun H ↦ Sum.inr_ne_inl H
    refine (congrArg (Sum.map id (g.stackEdge h true)) hB).trans (Eq.trans ?_ (congrArg
      (fun w ↦ Equiv.sumAssoc f.graph.E g.graph.E h.graph.E (Sum.map (f.stackEdge g true) id w))
      hA).symm)
    exact congrArg Sum.inr (g.stackEdge_true_of_ne h fun H ↦ Sum.inr_ne_inl H)
  · have hA : (f.stack g).stackEdge h true ⟨.inl ⟨.inl a, h1⟩, h2⟩ = .inl ⟨.inl a, h1⟩ :=
      (f.stack g).stackEdge_true_of_ne h (e := ⟨.inl ⟨.inl a, h1⟩, h2⟩) fun H ↦
        f.lastEdge_stack_val_ne_inl g ha (congrArg Subtype.val (Sum.inl_injective H)).symm
    have hA' : f.stackEdge g true ⟨.inl a, h1⟩ = .inl a :=
      f.stackEdge_true_of_ne g (e := ⟨.inl a, h1⟩) fun H ↦ ha (Sum.inl_injective H)
    have hB : f.stackEdge (g.stack h) true (assocEdge f g h ⟨.inl ⟨.inl a, h1⟩, h2⟩) =
        (assocEdge f g h ⟨.inl ⟨.inl a, h1⟩, h2⟩).1 :=
      f.stackEdge_true_of_ne (g.stack h) fun H ↦ ha (Sum.inl_injective H)
    refine (congrArg (Sum.map id (g.stackEdge h true)) hB).trans (Eq.trans ?_ (congrArg
      (fun w ↦ Equiv.sumAssoc f.graph.E g.graph.E h.graph.E (Sum.map (f.stackEdge g true) id w))
      hA).symm)
    exact congrArg (fun w ↦ Equiv.sumAssoc f.graph.E g.graph.E h.graph.E (Sum.inl w)) hA'.symm
  · have hA : (f.stack g).stackEdge h true ⟨.inl ⟨.inr b, h1⟩, h2⟩ = .inl ⟨.inr b, h1⟩ :=
      (f.stack g).stackEdge_true_of_ne h (e := ⟨.inl ⟨.inr b, h1⟩, h2⟩) fun H ↦
        f.lastEdge_stack_val_ne_inr g hb (congrArg Subtype.val (Sum.inl_injective H)).symm
    have hA' : f.stackEdge g true ⟨.inr b, h1⟩ = .inr b :=
      f.stackEdge_true_of_ne g (e := ⟨.inr b, h1⟩) fun H ↦ Sum.inr_ne_inl H
    have hB : f.stackEdge (g.stack h) true (assocEdge f g h ⟨.inl ⟨.inr b, h1⟩, h2⟩) =
        (assocEdge f g h ⟨.inl ⟨.inr b, h1⟩, h2⟩).1 :=
      f.stackEdge_true_of_ne (g.stack h) fun H ↦ Sum.inr_ne_inl H
    have hB' : g.stackEdge h true ⟨.inl b, Sum.inl_ne_inr⟩ = .inl b :=
      g.stackEdge_true_of_ne h (e := ⟨.inl b, Sum.inl_ne_inr⟩) fun H ↦ hb (Sum.inl_injective H)
    refine (congrArg (Sum.map id (g.stackEdge h true)) hB).trans (Eq.trans ?_ (congrArg
      (fun w ↦ Equiv.sumAssoc f.graph.E g.graph.E h.graph.E (Sum.map (f.stackEdge g true) id w))
      hA).symm)
    exact (congrArg Sum.inr hB').trans
      (congrArg (fun w ↦ Equiv.sumAssoc f.graph.E g.graph.E h.graph.E (Sum.inl w)) hA'.symm)
  · have hA : (f.stack g).stackEdge h true ⟨.inl ⟨.inr g.lastEdge, h1⟩, h2⟩ =
        .inr h.firstEdge :=
      (f.stack g).stackEdge_true_of_eq h (e := ⟨.inl ⟨.inr g.lastEdge, h1⟩, h2⟩)
        (congrArg Sum.inl (Subtype.ext (f.lastEdge_stack_val_of_ne g hg).symm))
    have hB : f.stackEdge (g.stack h) true (assocEdge f g h ⟨.inl ⟨.inr g.lastEdge, h1⟩, h2⟩) =
        (assocEdge f g h ⟨.inl ⟨.inr g.lastEdge, h1⟩, h2⟩).1 :=
      f.stackEdge_true_of_ne (g.stack h) fun H ↦ Sum.inr_ne_inl H
    have hB' : g.stackEdge h true ⟨.inl g.lastEdge, Sum.inl_ne_inr⟩ = .inr h.firstEdge :=
      g.stackEdge_true_of_eq h (e := ⟨.inl g.lastEdge, Sum.inl_ne_inr⟩) rfl
    refine (congrArg (Sum.map id (g.stackEdge h true)) hB).trans (Eq.trans ?_ (congrArg
      (fun w ↦ Equiv.sumAssoc f.graph.E g.graph.E h.graph.E (Sum.map (f.stackEdge g true) id w))
      hA).symm)
    exact congrArg Sum.inr hB'
  · have hA : (f.stack g).stackEdge h true ⟨.inl ⟨.inl f.lastEdge, h1⟩, h2⟩ =
        .inl ⟨.inl f.lastEdge, h1⟩ :=
      (f.stack g).stackEdge_true_of_ne h (e := ⟨.inl ⟨.inl f.lastEdge, h1⟩, h2⟩) fun H ↦
        Sum.inl_ne_inr ((congrArg Subtype.val (Sum.inl_injective H)).trans
          (f.lastEdge_stack_val_of_ne g hg))
    have hA' : f.stackEdge g true ⟨.inl f.lastEdge, h1⟩ = .inr g.firstEdge :=
      f.stackEdge_true_of_eq g (e := ⟨.inl f.lastEdge, h1⟩) rfl
    have hB : f.stackEdge (g.stack h) true (assocEdge f g h ⟨.inl ⟨.inl f.lastEdge, h1⟩, h2⟩) =
        .inr (g.stack h).firstEdge :=
      f.stackEdge_true_of_eq (g.stack h) rfl
    have hB' : g.stackEdge h true (g.stack h).firstEdge = .inl g.firstEdge :=
      (g.stackEdge_true_of_ne h fun H ↦ hg (Sum.inl_injective
        ((g.firstEdge_stack_val h).symm.trans H))).trans (g.firstEdge_stack_val h)
    refine (congrArg (Sum.map id (g.stackEdge h true)) hB).trans (Eq.trans ?_ (congrArg
      (fun w ↦ Equiv.sumAssoc f.graph.E g.graph.E h.graph.E (Sum.map (f.stackEdge g true) id w))
      hA).symm)
    exact (congrArg Sum.inr hB').trans
      (congrArg (fun w ↦ Equiv.sumAssoc f.graph.E g.graph.E h.graph.E (Sum.inl w)) hA'.symm)
  · have hA : (f.stack g).stackEdge h true ⟨.inl ⟨.inl f.lastEdge, h1⟩, h2⟩ =
        .inr h.firstEdge :=
      (f.stack g).stackEdge_true_of_eq h (e := ⟨.inl ⟨.inl f.lastEdge, h1⟩, h2⟩)
        (congrArg Sum.inl (Subtype.ext (f.lastEdge_stack_val_of_eq g hg).symm))
    have hB : f.stackEdge (g.stack h) true (assocEdge f g h ⟨.inl ⟨.inl f.lastEdge, h1⟩, h2⟩) =
        .inr (g.stack h).firstEdge :=
      f.stackEdge_true_of_eq (g.stack h) rfl
    have hB' : g.stackEdge h true (g.stack h).firstEdge = .inr h.firstEdge :=
      g.stackEdge_true_of_eq h ((g.firstEdge_stack_val h).trans (congrArg Sum.inl hg))
    refine (congrArg (Sum.map id (g.stackEdge h true)) hB).trans (Eq.trans ?_ (congrArg
      (fun w ↦ Equiv.sumAssoc f.graph.E g.graph.E h.graph.E (Sum.map (f.stackEdge g true) id w))
      hA).symm)
    exact congrArg Sum.inr hB'

/-- The graph of `(f.stack g).stack h` is the graph of `f.stack (g.stack h)`. -/
def assocIso : Iso ((f.stack g).stackGraph h) (f.stackGraph (g.stack h)) where
  V := assocVert f g h
  E := assocEdge f g h
  L := Equiv.sumAssoc f.graph.L g.graph.L h.graph.L
  src_comm := by
    rintro ⟨⟨a | b, h1⟩ | c, h2⟩ <;> rfl
  tgt_comm e := by
    refine Subtype.ext (Sum.map_injective.2 ⟨Function.injective_id, Subtype.val_injective⟩ ?_)
    refine Eq.trans ?_ (assocVertFun_val f g h _).symm
    have hB : Sum.map id Subtype.val
        (Sum.map f.graph.tgt (g.stackGraph h).tgt
          (f.stackEdge (g.stack h) true (assocEdge f g h e))) =
        Sum.map f.graph.tgt (Sum.map g.graph.tgt h.graph.tgt)
          (Sum.map id (g.stackEdge h true)
            (f.stackEdge (g.stack h) true (assocEdge f g h e))) := by
      generalize f.stackEdge (g.stack h) true (assocEdge f g h e) = w
      rcases w with a | e'' <;> rfl
    have hA : Sum.map Subtype.val id
        (Sum.map (f.stackGraph g).tgt h.graph.tgt ((f.stack g).stackEdge h true e)) =
        Sum.map (Sum.map f.graph.tgt g.graph.tgt) h.graph.tgt
          (Sum.map (f.stackEdge g true) id ((f.stack g).stackEdge h true e)) := by
      generalize (f.stack g).stackEdge h true e = w
      rcases w with e' | c <;> rfl
    exact hB.trans ((congrArg (Sum.map f.graph.tgt (Sum.map g.graph.tgt h.graph.tgt))
      (stackEdge_assocEdge f g h e)).trans ((sumAssoc_map _ _ _ _).trans
        (congrArg (Equiv.sumAssoc f.graph.V g.graph.V h.graph.V) hA).symm))
  index_comm := by
    rintro ⟨e, b⟩
    cases b
    · obtain ⟨⟨a | b, h1⟩ | c, h2⟩ := e <;> rfl
    · have hB : (f.graph.sum (g.stackGraph h)).incidenceIndex
          (f.stackEdge (g.stack h) true (assocEdge f g h e), true) =
          Sum.elim (fun a ↦ f.graph.incidenceIndex (a, true))
            (Sum.elim (fun b ↦ g.graph.incidenceIndex (b, true))
              fun c ↦ h.graph.incidenceIndex (c, true))
            (Sum.map id (g.stackEdge h true)
              (f.stackEdge (g.stack h) true (assocEdge f g h e))) := by
        generalize f.stackEdge (g.stack h) true (assocEdge f g h e) = w
        rcases w with a | e'' <;> rfl
      have hA : ((f.stackGraph g).sum h.graph).incidenceIndex
          ((f.stack g).stackEdge h true e, true) =
          Sum.elim (Sum.elim (fun a ↦ f.graph.incidenceIndex (a, true))
              fun b ↦ g.graph.incidenceIndex (b, true))
            (fun c ↦ h.graph.incidenceIndex (c, true))
            (Sum.map (f.stackEdge g true) id ((f.stack g).stackEdge h true e)) := by
        generalize (f.stack g).stackEdge h true e = w
        rcases w with e' | c <;> rfl
      refine hB.trans ((congrArg _ (stackEdge_assocEdge f g h e)).trans (Eq.trans ?_ hA.symm))
      generalize Sum.map (f.stackEdge g true) id ((f.stack g).stackEdge h true e) = w
      rcases w with (a | b) | c <;> rfl

/-- **The stacking product is associative**: the relative graphs `(f.stack g).stack h` and
`f.stack (g.stack h)` have the same class. -/
theorem mk_stack_assoc :
    (Quot.mk _ ((f.stack g).stack h) : RelGraphIn X x₀ n) = Quot.mk _ (f.stack (g.stack h)) := by
  classical
  refine mk_eq_of_height_reparam (h := f.stack (g.stack h)) (h' := (f.stack g).stack h)
    (assocIso f g h) assocHeight assocHeight_zero assocHeight_one
    (fun a ↦ if a.1 = .inl (f.stack g).lastEdge ∧ g.firstEdge = g.lastEdge then assocHeight
      else ContinuousMap.id I) ?_ ?_ ?_ ?_ ?_
  · intro a
    by_cases H : a.1 = .inl (f.stack g).lastEdge ∧ g.firstEdge = g.lastEdge
    · exact (congrArg (fun r : C(I, I) ↦ r 0) (if_pos H)).trans assocHeight_zero
    · exact congrArg (fun r : C(I, I) ↦ r 0) (if_neg H)
  · intro a
    by_cases H : a.1 = .inl (f.stack g).lastEdge ∧ g.firstEdge = g.lastEdge
    · exact (congrArg (fun r : C(I, I) ↦ r 1) (if_pos H)).trans assocHeight_one
    · exact congrArg (fun r : C(I, I) ↦ r 1) (if_neg H)
  · rintro ⟨⟨a | b, h1⟩ | c, h2⟩
    · exact Prod.ext rfl (assocHeight_lower_lower _)
    · exact Prod.ext rfl (assocHeight_lower_upper _)
    · exact Prod.ext rfl (assocHeight_upper _)
  · intro e u
    rcases assoc_cases f g h e with ⟨c, hc, rfl⟩ | ⟨a, h1, h2, ha, rfl⟩ | ⟨b, h1, h2, hb, rfl⟩ |
      ⟨h1, h2, hg, rfl⟩ | ⟨h1, h2, hg, rfl⟩ | ⟨h1, h2, hg, rfl⟩
    · -- an edge of `h`
      have hρ : (if (⟨.inr c, hc⟩ : ((f.stack g).stackGraph h).E).1 = .inl (f.stack g).lastEdge ∧
          g.firstEdge = g.lastEdge then assocHeight else ContinuousMap.id I) u = u :=
        congrArg (fun r : C(I, I) ↦ r u) (if_neg fun H ↦ Sum.inr_ne_inl H.1)
      have hc' : (.inr c : g.graph.E ⊕ h.graph.E) ≠ .inr h.firstEdge :=
        fun H ↦ hc (congrArg Sum.inr (Sum.inr_injective H))
      refine (congrArg (heightMap assocHeight)
        ((f.stack g).stack_map_edge_inr h c hc u)).trans ?_
      refine Eq.trans ?_ (congrArg (fun s ↦ (f.stack (g.stack h)).map
        ((f.stack (g.stack h)).graph.cellPoint (.inl ((assocIso f g h).E ⟨.inr c, hc⟩)) s))
        hρ.symm)
      refine Eq.trans ?_ (f.stack_map_edge_inr (g.stack h) ⟨.inr c, hc'⟩ _ u).symm
      refine Eq.trans ?_ (congrArg upperMap (g.stack_map_edge_inr h c hc' u)).symm
      exact Prod.ext rfl (assocHeight_upper _)
    · -- an edge of `f` other than its last edge
      have hρ : (if (⟨.inl ⟨.inl a, h1⟩, h2⟩ : ((f.stack g).stackGraph h).E).1 =
          .inl (f.stack g).lastEdge ∧ g.firstEdge = g.lastEdge then assocHeight
          else ContinuousMap.id I) u = u :=
        congrArg (fun r : C(I, I) ↦ r u) (if_neg fun H ↦ f.lastEdge_stack_val_ne_inl g ha
          (congrArg Subtype.val (Sum.inl_injective H.1)).symm)
      have hne : (⟨.inl a, h1⟩ : (f.stackGraph g).E) ≠ (f.stack g).lastEdge :=
        fun H ↦ f.lastEdge_stack_val_ne_inl g ha (congrArg Subtype.val H).symm
      refine (congrArg (heightMap assocHeight)
        ((f.stack g).stack_map_edge_inl h hne h2 u)).trans ?_
      refine (congrArg (fun y ↦ heightMap assocHeight (lowerMap y))
        (f.stack_map_edge_inl g ha h1 u)).trans ?_
      refine Eq.trans ?_ (congrArg (fun s ↦ (f.stack (g.stack h)).map
        ((f.stack (g.stack h)).graph.cellPoint
          (.inl ((assocIso f g h).E ⟨.inl ⟨.inl a, h1⟩, h2⟩)) s)) hρ.symm)
      refine Eq.trans ?_ (f.stack_map_edge_inl (g.stack h) ha Sum.inl_ne_inr u).symm
      exact Prod.ext rfl (assocHeight_lower_lower _)
    · -- an edge of `g` other than its last edge
      have hρ : (if (⟨.inl ⟨.inr b, h1⟩, h2⟩ : ((f.stack g).stackGraph h).E).1 =
          .inl (f.stack g).lastEdge ∧ g.firstEdge = g.lastEdge then assocHeight
          else ContinuousMap.id I) u = u :=
        congrArg (fun r : C(I, I) ↦ r u) (if_neg fun H ↦ f.lastEdge_stack_val_ne_inr g hb
          (congrArg Subtype.val (Sum.inl_injective H.1)).symm)
      have hne : (⟨.inr b, h1⟩ : (f.stackGraph g).E) ≠ (f.stack g).lastEdge :=
        fun H ↦ f.lastEdge_stack_val_ne_inr g hb (congrArg Subtype.val H).symm
      refine (congrArg (heightMap assocHeight)
        ((f.stack g).stack_map_edge_inl h hne h2 u)).trans ?_
      refine (congrArg (fun y ↦ heightMap assocHeight (lowerMap y))
        (f.stack_map_edge_inr g b h1 u)).trans ?_
      refine Eq.trans ?_ (congrArg (fun s ↦ (f.stack (g.stack h)).map
        ((f.stack (g.stack h)).graph.cellPoint
          (.inl ((assocIso f g h).E ⟨.inl ⟨.inr b, h1⟩, h2⟩)) s)) hρ.symm)
      refine Eq.trans ?_ (f.stack_map_edge_inr (g.stack h) ⟨.inl b, Sum.inl_ne_inr⟩ _ u).symm
      refine Eq.trans ?_ (congrArg upperMap (g.stack_map_edge_inl h hb Sum.inl_ne_inr u)).symm
      exact Prod.ext rfl (assocHeight_lower_upper _)
    · -- the last edge of `g`, joined to the first edge of `h`
      have hρ : ∀ s : I, (if (⟨.inl ⟨.inr g.lastEdge, h1⟩, h2⟩ :
          ((f.stack g).stackGraph h).E).1 = .inl (f.stack g).lastEdge ∧
          g.firstEdge = g.lastEdge then assocHeight else ContinuousMap.id I) s = s :=
        fun s ↦ congrArg (fun r : C(I, I) ↦ r s) (if_neg fun H ↦ hg H.2)
      have heq : (⟨.inl ⟨.inr g.lastEdge, h1⟩, h2⟩ : ((f.stack g).stackGraph h).E).1 =
          .inl (f.stack g).lastEdge :=
        congrArg Sum.inl (Subtype.ext (f.lastEdge_stack_val_of_ne g hg).symm)
      have hlast : (f.stack g).lastEdge = (⟨.inr g.lastEdge, h1⟩ : (f.stackGraph g).E) :=
        Subtype.ext (f.lastEdge_stack_val_of_ne g hg)
      rcases le_total (u : ℝ) (1 / 2) with hu | hu
      · obtain ⟨t, rfl⟩ := exists_lowerHalf_eq hu
        refine (congrArg (heightMap assocHeight)
          (stack_map_edge_lowerHalf (f := f.stack g) (g := h) heq t)).trans ?_
        refine (congrArg (fun e' ↦ heightMap assocHeight (lowerMap ((f.stack g).map
          ((f.stack g).graph.cellPoint (.inl e') t)))) hlast).trans ?_
        refine (congrArg (fun y ↦ heightMap assocHeight (lowerMap y))
          (f.stack_map_edge_inr g g.lastEdge h1 t)).trans ?_
        refine Eq.trans ?_ (congrArg (fun s ↦ (f.stack (g.stack h)).map
          ((f.stack (g.stack h)).graph.cellPoint
            (.inl ((assocIso f g h).E ⟨.inl ⟨.inr g.lastEdge, h1⟩, h2⟩)) s)) (hρ _).symm)
        refine Eq.trans ?_ (f.stack_map_edge_inr (g.stack h) ⟨.inl g.lastEdge, Sum.inl_ne_inr⟩ _
          (lowerHalf t)).symm
        refine Eq.trans ?_ (congrArg upperMap (stack_map_edge_lowerHalf (f := g) (g := h)
          (e := ⟨.inl g.lastEdge, Sum.inl_ne_inr⟩) rfl t)).symm
        exact Prod.ext rfl (assocHeight_lower_upper _)
      · obtain ⟨t, rfl⟩ := exists_upperHalf_eq hu
        refine (congrArg (heightMap assocHeight)
          (stack_map_edge_upperHalf (f := f.stack g) (g := h) heq t)).trans ?_
        refine Eq.trans ?_ (congrArg (fun s ↦ (f.stack (g.stack h)).map
          ((f.stack (g.stack h)).graph.cellPoint
            (.inl ((assocIso f g h).E ⟨.inl ⟨.inr g.lastEdge, h1⟩, h2⟩)) s)) (hρ _).symm)
        refine Eq.trans ?_ (f.stack_map_edge_inr (g.stack h) ⟨.inl g.lastEdge, Sum.inl_ne_inr⟩ _
          (upperHalf t)).symm
        refine Eq.trans ?_ (congrArg upperMap (stack_map_edge_upperHalf (f := g) (g := h)
          (e := ⟨.inl g.lastEdge, Sum.inl_ne_inr⟩) rfl t)).symm
        exact Prod.ext rfl (assocHeight_upper _)
    · -- the last edge of `f`, joined to the first edge of `g`, which is not its last edge
      have hρ : ∀ s : I, (if (⟨.inl ⟨.inl f.lastEdge, h1⟩, h2⟩ :
          ((f.stack g).stackGraph h).E).1 = .inl (f.stack g).lastEdge ∧
          g.firstEdge = g.lastEdge then assocHeight else ContinuousMap.id I) s = s :=
        fun s ↦ congrArg (fun r : C(I, I) ↦ r s) (if_neg fun H ↦ hg H.2)
      have hne : (⟨.inl f.lastEdge, h1⟩ : (f.stackGraph g).E) ≠ (f.stack g).lastEdge :=
        fun H ↦ Sum.inl_ne_inr ((congrArg Subtype.val H).trans (f.lastEdge_stack_val_of_ne g hg))
      have hfirst : (g.stack h).firstEdge =
          (⟨.inl g.firstEdge, Sum.inl_ne_inr⟩ : (g.stackGraph h).E) :=
        Subtype.ext (g.firstEdge_stack_val h)
      rcases le_total (u : ℝ) (1 / 2) with hu | hu
      · obtain ⟨t, rfl⟩ := exists_lowerHalf_eq hu
        refine (congrArg (heightMap assocHeight)
          ((f.stack g).stack_map_edge_inl h hne h2 (lowerHalf t))).trans ?_
        refine (congrArg (fun y ↦ heightMap assocHeight (lowerMap y))
          (stack_map_edge_lowerHalf (f := f) (g := g) (e := ⟨.inl f.lastEdge, h1⟩) rfl
            t)).trans ?_
        refine Eq.trans ?_ (congrArg (fun s ↦ (f.stack (g.stack h)).map
          ((f.stack (g.stack h)).graph.cellPoint
            (.inl ((assocIso f g h).E ⟨.inl ⟨.inl f.lastEdge, h1⟩, h2⟩)) s)) (hρ _).symm)
        refine Eq.trans ?_ (stack_map_edge_lowerHalf (f := f) (g := g.stack h)
          (e := (assocIso f g h).E ⟨.inl ⟨.inl f.lastEdge, h1⟩, h2⟩) rfl t).symm
        exact Prod.ext rfl (assocHeight_lower_lower _)
      · obtain ⟨t, rfl⟩ := exists_upperHalf_eq hu
        refine (congrArg (heightMap assocHeight)
          ((f.stack g).stack_map_edge_inl h hne h2 (upperHalf t))).trans ?_
        refine (congrArg (fun y ↦ heightMap assocHeight (lowerMap y))
          (stack_map_edge_upperHalf (f := f) (g := g) (e := ⟨.inl f.lastEdge, h1⟩) rfl
            t)).trans ?_
        refine Eq.trans ?_ (congrArg (fun s ↦ (f.stack (g.stack h)).map
          ((f.stack (g.stack h)).graph.cellPoint
            (.inl ((assocIso f g h).E ⟨.inl ⟨.inl f.lastEdge, h1⟩, h2⟩)) s)) (hρ _).symm)
        refine Eq.trans ?_ (stack_map_edge_upperHalf (f := f) (g := g.stack h)
          (e := (assocIso f g h).E ⟨.inl ⟨.inl f.lastEdge, h1⟩, h2⟩) rfl t).symm
        refine Eq.trans ?_ (congrArg (fun e' ↦ upperMap ((g.stack h).map
          ((g.stack h).graph.cellPoint (.inl e') t))) hfirst).symm
        refine Eq.trans ?_ (congrArg upperMap
          (g.stack_map_edge_inl h hg Sum.inl_ne_inr t)).symm
        exact Prod.ext rfl (assocHeight_lower_upper _)
    · -- the last edge of `f`, joined to the only edge of `g` and to the first edge of `h`
      have hρ : ∀ s : I, (if (⟨.inl ⟨.inl f.lastEdge, h1⟩, h2⟩ :
          ((f.stack g).stackGraph h).E).1 = .inl (f.stack g).lastEdge ∧
          g.firstEdge = g.lastEdge then assocHeight else ContinuousMap.id I) s =
            assocHeight s :=
        fun s ↦ congrArg (fun r : C(I, I) ↦ r s) (if_pos
          ⟨congrArg Sum.inl (Subtype.ext (f.lastEdge_stack_val_of_eq g hg).symm), hg⟩)
      have heq : (⟨.inl ⟨.inl f.lastEdge, h1⟩, h2⟩ : ((f.stack g).stackGraph h).E).1 =
          .inl (f.stack g).lastEdge :=
        congrArg Sum.inl (Subtype.ext (f.lastEdge_stack_val_of_eq g hg).symm)
      have hfirst : ((g.stack h).firstEdge : (g.stackGraph h).E).1 = .inl g.lastEdge :=
        (g.firstEdge_stack_val h).trans (congrArg Sum.inl hg)
      rcases le_total (u : ℝ) (1 / 2) with hu | hu
      · obtain ⟨t, rfl⟩ := exists_lowerHalf_eq hu
        refine (congrArg (heightMap assocHeight)
          (stack_map_edge_lowerHalf (f := f.stack g) (g := h) heq t)).trans ?_
        rcases le_total (t : ℝ) (1 / 2) with ht | ht
        · obtain ⟨t', rfl⟩ := exists_lowerHalf_eq ht
          refine (congrArg (fun y ↦ heightMap assocHeight (lowerMap y))
            (stack_map_edge_lowerHalf (f := f) (g := g) (f.lastEdge_stack_val_of_eq g hg)
              t')).trans ?_
          refine Eq.trans ?_ (congrArg (fun s ↦ (f.stack (g.stack h)).map
            ((f.stack (g.stack h)).graph.cellPoint
              (.inl ((assocIso f g h).E ⟨.inl ⟨.inl f.lastEdge, h1⟩, h2⟩)) s))
            ((hρ _).trans (assocHeight_lower_lower t')).symm)
          refine Eq.trans ?_ (stack_map_edge_lowerHalf (f := f) (g := g.stack h)
            (e := (assocIso f g h).E ⟨.inl ⟨.inl f.lastEdge, h1⟩, h2⟩) rfl t').symm
          exact Prod.ext rfl (assocHeight_lower_lower _)
        · obtain ⟨t', rfl⟩ := exists_upperHalf_eq ht
          refine (congrArg (fun y ↦ heightMap assocHeight (lowerMap y))
            (stack_map_edge_upperHalf (f := f) (g := g) (f.lastEdge_stack_val_of_eq g hg)
              t')).trans ?_
          refine Eq.trans ?_ (congrArg (fun s ↦ (f.stack (g.stack h)).map
            ((f.stack (g.stack h)).graph.cellPoint
              (.inl ((assocIso f g h).E ⟨.inl ⟨.inl f.lastEdge, h1⟩, h2⟩)) s))
            ((hρ _).trans (assocHeight_lower_upper t')).symm)
          refine Eq.trans ?_ (stack_map_edge_upperHalf (f := f) (g := g.stack h)
            (e := (assocIso f g h).E ⟨.inl ⟨.inl f.lastEdge, h1⟩, h2⟩) rfl
            (lowerHalf t')).symm
          refine Eq.trans ?_ (congrArg upperMap
            (stack_map_edge_lowerHalf (f := g) (g := h) hfirst t')).symm
          refine Eq.trans ?_ (congrArg (fun b ↦ upperMap (lowerMap
            (g.map (g.graph.cellPoint (.inl b) t')))) hg)
          exact Prod.ext rfl (assocHeight_lower_upper _)
      · obtain ⟨t, rfl⟩ := exists_upperHalf_eq hu
        refine (congrArg (heightMap assocHeight)
          (stack_map_edge_upperHalf (f := f.stack g) (g := h) heq t)).trans ?_
        refine Eq.trans ?_ (congrArg (fun s ↦ (f.stack (g.stack h)).map
          ((f.stack (g.stack h)).graph.cellPoint
            (.inl ((assocIso f g h).E ⟨.inl ⟨.inl f.lastEdge, h1⟩, h2⟩)) s))
          ((hρ _).trans (assocHeight_upper t)).symm)
        refine Eq.trans ?_ (stack_map_edge_upperHalf (f := f) (g := g.stack h)
          (e := (assocIso f g h).E ⟨.inl ⟨.inl f.lastEdge, h1⟩, h2⟩) rfl (upperHalf t)).symm
        refine Eq.trans ?_ (congrArg upperMap
          (stack_map_edge_upperHalf (f := g) (g := h) hfirst t)).symm
        exact Prod.ext rfl (assocHeight_upper _)
  · rintro ((l | l) | l) u
    · exact Prod.ext rfl (assocHeight_lower_lower _)
    · exact Prod.ext rfl (assocHeight_lower_upper _)
    · exact Prod.ext rfl (assocHeight_upper _)

end RelGraphRep

end Skein

end
