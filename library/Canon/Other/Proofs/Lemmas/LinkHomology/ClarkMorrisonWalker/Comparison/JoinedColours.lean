import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.SeamWeight

/-!
# Colours of joined cells

In a coloured surface between states cells of joined points have one colour. So the two sides of
a mark cannot both be joined to cells of one colour, and a surface spanned from below has at most
one colouring of its upper end over each colouring of the lower one.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.IsColouredBy.eq_of_join`;
* `ClarkMorrisonWalker.not_isColouredBy_of_joined_upper`,
  `ClarkMorrisonWalker.not_isColouredBy_of_joined_lower`;
* `ClarkMorrisonWalker.DisorientedSurface.SpansFromBelow.eq_upper`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open LinkHomology Function Sum DisorientedSurface

namespace DisorientedSurface

variable {S T : DisorientedSmoothing} {f : DisorientedSurface S T}
  {cS cS' : S.Circle ⊕ S.Mark × Bool → Bool} {cT cT' : T.Circle ⊕ T.Mark × Bool → Bool}

/-- Two colourings differ by a labelling. -/
theorem IsColouredBy.isLabelledBy_xor (h : f.IsColouredBy cS cT) (h' : f.IsColouredBy cS' cT') :
    f.IsLabelledBy (fun a : S.Circle ⊕ S.Mark =>
        cS (a.map id fun m => (m, true)) ^^ cS' (a.map id fun m => (m, true)))
      fun a : T.Circle ⊕ T.Mark =>
        cT (a.map id fun m => (m, true)) ^^ cT' (a.map id fun m => (m, true)) := by
  obtain ⟨c, hc, hcS, hcT⟩ := h
  obtain ⟨c', hc', hcS', hcT'⟩ := h'
  have key : ∀ a, atomLabel (fun a => cS (a.map id fun m => (m, true)) ^^
      cS' (a.map id fun m => (m, true))) (fun a => cT (a.map id fun m => (m, true)) ^^
      cT' (a.map id fun m => (m, true))) (fun z => c z ^^ c' z) a =
        (atomColour cS cT c a ^^ atomColour cS' cT' c' a) := by
    rintro (a | a | ⟨z, _ | _⟩) <;> simp [atomLabel, atomColour]
  refine ⟨fun z => c z ^^ c' z, fun R hR a ha b hb => ?_,
    fun m => congrArg₂ _ (hcS m true) (hcS' m true),
    fun m => congrArg₂ _ (hcT m true) (hcT' m true)⟩
  rw [key, key, hc R hR a ha b hb, hc' R hR a ha b hb]

/-- The two sides of a mark have different colours. -/
theorem IsColouredBy.upper_mark_not (h : f.IsColouredBy cS cT) (m : T.Mark) :
    cT (inr (m, false)) = !cT (inr (m, true)) := by
  obtain ⟨c, -, -, hcT⟩ := h
  exact (hcT m false).symm.trans (congrArg (!·) (hcT m true))

/-- The two sides of a mark below have different colours. -/
theorem IsColouredBy.lower_mark_not (h : f.IsColouredBy cS cT) (m : S.Mark) :
    cS (inr (m, false)) = !cS (inr (m, true)) := by
  obtain ⟨c, -, hcS, -⟩ := h
  exact (hcS m false).symm.trans (congrArg (!·) (hcS m true))

/-- Over one colouring of the lower end a surface spanned from below has one of the upper. -/
theorem SpansFromBelow.eq_upper (hf : f.SpansFromBelow) (h : f.IsColouredBy cS cT)
    (h' : f.IsColouredBy cS cT') : cT' = cT := by
  have hb := hf.eq_false _ (by simpa using h'.isLabelledBy_xor h)
  have key : ∀ a : T.Circle ⊕ T.Mark,
      cT' (a.map id fun m => (m, true)) = cT (a.map id fun m => (m, true)) :=
    fun a => by simpa using congrFun hb a
  funext a
  rcases a with a | ⟨m, _ | _⟩
  · exact key (inl a)
  · rw [h.upper_mark_not, h'.upper_mark_not]
    exact congrArg (!·) (key (inr m))
  · exact key (inr m)

end DisorientedSurface

variable {D D' : LinkDiagram} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)}
  {mate : StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B'}
  {hm : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B') mate}
  {join : EndPoint D D' → EndPoint D D' → Prop}
  {cS : (disorientedSmoothing D B).Circle ⊕ StateMark D B × Bool → Bool}
  {cT : (disorientedSmoothing D' B').Circle ⊕ StateMark D' B' × Bool → Bool}

/-- Cells of joined points have one colour. -/
theorem DisorientedSurface.IsColouredBy.eq_of_join
    (h : (stateSurface hm join).IsColouredBy cS cT) {p q : EndPoint D D'} (hpq : join p q)
    {a b : ((disorientedSmoothing D B).Circle ⊕ StateMark D B × Bool) ⊕
      ((disorientedSmoothing D' B').Circle ⊕ StateMark D' B' × Bool)}
    (ha : EndLiesOn B B' p a) (hb : EndLiesOn B B' q b) :
    Sum.elim cS cT a = Sum.elim cS cT b := by
  obtain ⟨c, hc, hcS, hcT⟩ := h
  have hcell : ∀ x, atomColour cS cT c (endAtom B B' hm.seamOf x) = Sum.elim cS cT x := by
    rintro ((_ | ⟨m, s⟩) | (_ | ⟨m, s⟩))
    exacts [rfl, hcS m s, rfl, hcT m s]
  obtain ⟨P, hP, hu⟩ := exists_mem_region (stateSurface hm join) (endAtom B B' hm.seamOf a)
  refine (hcell a).symm.trans ((hc P hP _ hu _ ?_).trans (hcell b))
  obtain ⟨K, -, rfl⟩ := Multiset.mem_map.1 hP
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Eq.trans ?_ (Finset.mem_filter.1 hu).2⟩
  have e : Relation.EqvGen (fun u v => IntervalStep hm.seamOf u v ∨ ∃ p q x y, join p q ∧
      EndLiesOn B B' p x ∧ EndLiesOn B B' q y ∧ endAtom B B' hm.seamOf x = u ∧
        endAtom B B' hm.seamOf y = v) (endAtom B B' hm.seamOf a) (endAtom B B' hm.seamOf b) :=
    .rel _ _ (.inr ⟨p, q, a, b, hpq, ha, hb, rfl, rfl⟩)
  refine Finset.ext fun w => ?_
  simp only [linkPiece, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hw => .trans _ _ _ e hw, fun hw => .trans _ _ _ (.symm _ _ e) hw⟩

/-- No colours of the upper end extend colours of the lower one that are equal at cells joined
to the two sides of an upper mark. -/
theorem not_isColouredBy_of_joined_upper (m : StateMark D' B')
    {P : Bool → MarkedPoint D.toUnorientedDiagram}
    (hjoin : ∀ b, join (inl (P b)) (inr (inl (markSlot D' B' m b))))
    {a : Bool → (disorientedSmoothing D B).Circle ⊕ StateMark D B × Bool}
    (ha : ∀ b, LiesOn D B (P b) (a b)) (he : cS (a true) = cS (a false)) :
    ¬(stateSurface hm join).IsColouredBy cS cT := fun h => by
  have key : ∀ b, cS (a b) = cT (inr (m, b)) := fun b =>
    h.eq_of_join (a := inl (a b)) (b := inr (inr (m, b))) (hjoin b) (ha b) (liesOn_markSlot (m, b))
  rw [key, key] at he
  exact Bool.not_ne_self _ (((h.upper_mark_not m).symm).trans he.symm)

/-- No colours of the lower end extend colours of the upper one that are equal at cells joined
to the two sides of a lower mark. -/
theorem not_isColouredBy_of_joined_lower (m : StateMark D B)
    {Q : Bool → MarkedPoint D'.toUnorientedDiagram}
    (hjoin : ∀ b, join (inl (inl (markSlot D B m b))) (inr (Q b)))
    {a : Bool → (disorientedSmoothing D' B').Circle ⊕ StateMark D' B' × Bool}
    (ha : ∀ b, LiesOn D' B' (Q b) (a b)) (he : cT (a true) = cT (a false)) :
    ¬(stateSurface hm join).IsColouredBy cS cT := fun h => by
  have key : ∀ b, cS (inr (m, b)) = cT (a b) := fun b =>
    h.eq_of_join (a := inl (inr (m, b))) (b := inr (a b)) (hjoin b) (liesOn_markSlot (m, b)) (ha b)
  rw [← key, ← key] at he
  exact Bool.not_ne_self _ (((h.lower_mark_not m).symm).trans he.symm)

end Canon.ClarkMorrisonWalker

end
