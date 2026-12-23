import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.MarkNames

/-!
# Marks named by slots and free circles, with extra marks

Each edge has a mark at both ends, named by its slots, and each free circle one named by the
circle; extra marks follow the first of these on the edge or circle.

## Main definitions

* `extraNames`: these names; `plainNames`: those without extra marks.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

variable {D : LinkDiagram} {E : Type*}

variable (D) in
/-- The names of the usual marks: the slots and the free circles. -/
abbrev PlainName : Type := (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles

variable (extras : Mark D → List E) (place : E → Mark D)
  (hnodup : ∀ z, (extras z).Nodup) (hmem : ∀ e z, e ∈ extras z ↔ place e = z)

/-- The marks named by slots and circles, with the extra marks in the given order. -/
def extraNames : MarkNames D (PlainName D ⊕ E) where
  list := Sum.elim
    (fun y => .inl (.inl y.1) :: (extras (.inl y)).map .inr ++ [.inl (.inl (D.edge y.1))])
    fun f => .inl (.inr f) :: (extras (.inr f)).map .inr
  owner := Sum.elim (pointMark D) place
  list_ne_nil := by rintro (y | f) <;> simp
  nodup := by
    rintro (y | f)
    · simpa [List.nodup_cons, List.nodup_append, (hnodup _).map Sum.inr_injective]
        using fun h : y.1 = D.edge y.1 => D.edge_ne y.1 h.symm
    · simpa [List.nodup_cons] using (hnodup _).map Sum.inr_injective
  mem_list := by
    rintro ((w | g) | e) (y | f)
    · simp only [Sum.elim_inl, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
        reduceCtorEq, and_false, exists_false, Sum.inl.injEq, List.not_mem_nil, or_false,
        false_or, pointMark, markAt_eq_inl_iff]
      constructor <;> rintro (h | h)
      exacts [.inl h.symm, .inr (by rw [h, D.edge_edge]), .inl h.symm,
        .inr (by rw [h, D.edge_edge])]
    · simp [pointMark, markAt]
      split <;> simp
    · simp [pointMark]
    · simp [pointMark, eq_comm]
    · simp [hmem]
    · simp [hmem]

lemma extraNames_slotName (y : Fin D.numCrossings × Fin 4) :
    (extraNames extras place hnodup hmem).slotName y = .inl (.inl y) := by
  by_cases h : D.isOutgoing y = true
  · simp only [MarkNames.slotName, h, ↓reduceIte, markAt_of_isOutgoing h]
    simp [extraNames]
  · have h' : D.isOutgoing (D.edge y) = true := by simpa [D.isOutgoing_edge] using h
    have hm : markAt D y = .inl ⟨D.edge y, h'⟩ := by
      rw [← markAt_edge D y, markAt_of_isOutgoing h']
    simp only [MarkNames.slotName, h, hm]
    simp [extraNames, D.edge_edge]

/-- The arcs of the marks named by slots, circles and extra names. -/
lemma extraNames_isArc {a b : PlainName D ⊕ E} :
    (extraNames extras place hnodup hmem).IsArc a b ↔
      (∃ y : {x // D.isOutgoing x = true}, (a, b) ∈
        ((extras (.inl y)).map Sum.inr ++ [Sum.inl (Sum.inl (D.edge y.1))]).zip
          (Sum.inl (Sum.inl y.1) :: (extras (.inl y)).map Sum.inr ++
            [Sum.inl (Sum.inl (D.edge y.1))])) ∨
      ∃ f, (a, b) ∈ ((extras (.inr f)).map Sum.inr ++ [Sum.inl (Sum.inr f)]).zip
        (Sum.inl (Sum.inr f) :: (extras (.inr f)).map Sum.inr) := by
  refine or_congr Iff.rfl (exists_congr fun f => ?_)
  simp [extraNames, List.rotate_cons_succ]

/-- An edge without extra marks has one arc, from its first end to its last. -/
lemma isArc_edge {y : {x // D.isOutgoing x = true}} (h : extras (.inl y) = []) :
    (extraNames extras place hnodup hmem).IsArc (.inl (.inl (D.edge y.1))) (.inl (.inl y.1)) :=
  (extraNames_isArc extras place hnodup hmem).2 (.inl ⟨y, by simp [h]⟩)

/-- A circle without extra marks has one arc. -/
lemma isArc_circle {f : Fin D.numFreeCircles} (h : extras (.inr f) = []) :
    (extraNames extras place hnodup hmem).IsArc (.inl (.inr f)) (.inl (.inr f)) :=
  (extraNames_isArc extras place hnodup hmem).2 (.inr ⟨f, by simp [h]⟩)

/-- The arcs of the edges and circles without extra marks, and those of one other edge or circle. -/
lemma isArc_cases {a b : PlainName D ⊕ E} (h : (extraNames extras place hnodup hmem).IsArc a b) :
    (∃ y, ∃ hy : D.isOutgoing y = true, extras (.inl ⟨y, hy⟩) = [] ∧
        a = .inl (.inl (D.edge y)) ∧ b = .inl (.inl y)) ∨
      (∃ f, extras (.inr f) = [] ∧ a = .inl (.inr f) ∧ b = .inl (.inr f)) ∨
      ∃ z, extras z ≠ [] ∧
        (a, b) ∈ Sum.elim
          (fun y : {x // D.isOutgoing x = true} =>
            ((extras z).map Sum.inr ++ [Sum.inl (Sum.inl (D.edge y.1))]).zip
              (Sum.inl (Sum.inl y.1) :: (extras z).map Sum.inr ++
                [Sum.inl (Sum.inl (D.edge y.1))]))
          (fun f => ((extras z).map Sum.inr ++ [Sum.inl (Sum.inr f)]).zip
            (Sum.inl (Sum.inr f) :: (extras z).map Sum.inr)) z := by
  rcases (extraNames_isArc extras place hnodup hmem).1 h with ⟨y, hy⟩ | ⟨f, hf⟩
  · by_cases he : extras (.inl y) = []
    · simp only [he, List.map_nil, List.nil_append, List.cons_append, List.zip_cons_cons,
        List.zip_nil_left, List.mem_singleton, Prod.mk.injEq] at hy
      exact .inl ⟨y.1, y.2, he, hy⟩
    · exact .inr (.inr ⟨.inl y, he, hy⟩)
  · by_cases he : extras (.inr f) = []
    · simp only [he, List.map_nil, List.nil_append, List.zip_cons_cons, List.zip_nil_left,
        List.mem_singleton, Prod.mk.injEq] at hf
      exact .inr (.inl ⟨f, he, hf⟩)
    · exact .inr (.inr ⟨.inr f, he, hf⟩)

/-- The arcs of an edge with extra marks. -/
lemma isArc_of_edge {y : {x // D.isOutgoing x = true}} {l : List E} (h : extras (.inl y) = l)
    {a b : PlainName D ⊕ E}
    (hab : (a, b) ∈ (l.map Sum.inr ++ [Sum.inl (Sum.inl (D.edge y.1))]).zip
      (Sum.inl (Sum.inl y.1) :: l.map Sum.inr ++ [Sum.inl (Sum.inl (D.edge y.1))])) :
    (extraNames extras place hnodup hmem).IsArc a b := by
  subst h
  exact (extraNames_isArc extras place hnodup hmem).2 (.inl ⟨y, hab⟩)

/-- The arcs of a circle with extra marks. -/
lemma isArc_of_circle {f : Fin D.numFreeCircles} {l : List E} (h : extras (.inr f) = l)
    {a b : PlainName D ⊕ E}
    (hab : (a, b) ∈ (l.map Sum.inr ++ [Sum.inl (Sum.inr f)]).zip
      (Sum.inl (Sum.inr f) :: l.map Sum.inr)) :
    (extraNames extras place hnodup hmem).IsArc a b := by
  subst h
  exact (extraNames_isArc extras place hnodup hmem).2 (.inr ⟨f, hab⟩)

variable (D) in
/-- The marks named by slots and circles alone. -/
def plainNames : MarkNames D (PlainName D ⊕ Empty) :=
  extraNames (fun _ => []) (fun e => e.elim) (fun _ => List.nodup_nil) (fun e => e.elim)

lemma plainNames_slotName (y : Fin D.numCrossings × Fin 4) :
    (plainNames D).slotName y = .inl (.inl y) :=
  extraNames_slotName _ _ _ _ y

lemma plainNames_isArc {a b : PlainName D ⊕ Empty} : (plainNames D).IsArc a b ↔
    (∃ y, D.isOutgoing y = true ∧ a = .inl (.inl (D.edge y)) ∧ b = .inl (.inl y)) ∨
      ∃ f, a = .inl (.inr f) ∧ b = .inl (.inr f) := by
  refine (extraNames_isArc _ _ _ _).trans (or_congr ?_ (exists_congr fun f => by simp))
  simp only [List.map_nil, List.nil_append, List.cons_append, List.zip_cons_cons,
    List.zip_nil_left, List.mem_singleton, Prod.mk.injEq]
  exact ⟨fun ⟨y, h⟩ => ⟨y.1, y.2, h⟩, fun ⟨y, hy, h⟩ => ⟨⟨y, hy⟩, h⟩⟩

end Canon.LinkHomology.KhovanovRozansky
