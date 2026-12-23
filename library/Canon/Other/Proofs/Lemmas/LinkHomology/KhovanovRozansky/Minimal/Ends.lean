import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Renaming.Points

/-!
# The ends at a mark

A strand runs into each mark once and out of it once: from a slot out of which it runs or as the
head of an arc, and into a slot or as the tail of an arc. So a mark of a replacement has both of
these ends outside exactly when the mark matched with it does.

## Main definitions

* `LinkMarking.endVariable`, `LinkMarking.isIncoming`: the ends of crossings and arcs;
* `DiagramMatching.IsBoundary`, `DiagramMatching.IsInnerAt`: a mark with an end inside.

## Main results

* `LinkMarking.existsUnique_end`;
* `DiagramMatching.isInnerAt_iff`, `DiagramMatching.isBoundary_iff`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

namespace LinkMarking

variable {D : LinkDiagram} (μ : LinkMarking D)

/-- The ends of crossings and arcs: the slots, and the head and tail of each arc. -/
abbrev End : Type := (Fin D.numCrossings × Fin 4) ⊕ Fin μ.arcs.length × Bool

/-- The variable at an end, `true` standing for the head of an arc. -/
def endVariable : μ.End → μ.Ring :=
  Sum.elim μ.slotVariable fun j => if j.2 then (μ.arcs.get j.1).1 else (μ.arcs.get j.1).2

/-- A strand runs into the mark at this end: out of a slot, or along an arc to its head. -/
def isIncoming : μ.End → Bool :=
  Sum.elim (fun y => isSource (VirtualTangleDiagram.ofLinkDiagram D) (.inl y)) Prod.snd

/-- A mark at a slot into which a strand runs is the last on its edge. -/
lemma slotVariable_of_not_isSource {y : Fin D.numCrossings × Fin 4}
    (h : ¬isSource (VirtualTangleDiagram.ofLinkDiagram D) (.inl y) = true)
    (x : DiagramEdge (VirtualTangleDiagram.ofLinkDiagram D))
    (hx : x.1 = .inl (D.edge y)) :
    μ.slotVariable y = X (.inl ⟨x, ⟨μ.edgeMarks x - 1,
      Nat.sub_lt (μ.edgeMarks_pos_of_link x) one_pos⟩⟩) := by
  obtain ⟨x₀, hx₀⟩ := x
  obtain rfl : x₀ = .inl (D.edge y) := hx
  refine (dif_neg h).trans ?_
  simp only [μ.edgePoints_ofLink, List.getLast_eq_getElem, List.getElem_ofFn, List.length_ofFn]
  rfl

/-- The arc of a mark that has one. -/
lemma exists_get_eq_arcOfMark {m : μ.InternalMark} (h : μ.HasArc m) :
    ∃ j, μ.arcs.get j = μ.arcOfMark m :=
  List.mem_iff_get.1 (μ.mem_arcs.2 ⟨m, h, rfl⟩)

/-- Each end is at a mark. -/
lemma exists_endVariable_eq (e : μ.End) : ∃ m, μ.endVariable e = X m := by
  rcases e with y | ⟨j, q⟩
  · obtain ⟨x, k, h⟩ := μ.exists_slotVariable_eq y
    exact ⟨_, h⟩
  · obtain ⟨a, b, h, -⟩ := μ.exists_arc_eq j
    cases q
    · exact ⟨b, congrArg Prod.snd h⟩
    · exact ⟨a, congrArg Prod.fst h⟩

/-- The mark of an arc at one of its ends. -/
lemma arc_of_end {j : Fin μ.arcs.length} {q : Bool} {m : μ.InternalMark}
    (h : μ.endVariable (.inr (j, q)) = X m) :
    ∃ l, μ.HasArc l ∧ μ.arcs.get j = μ.arcOfMark l ∧
      m = (if q then Sum.elim (fun p => (.inl p : μ.InternalMark)) (fun p => μ.neighbour (.inr p)) l
        else Sum.elim (fun p => μ.neighbour (.inl p)) (fun p => .inr p) l) := by
  obtain ⟨l, hl, e⟩ := μ.mem_arcs.1 (List.get_mem μ.arcs j)
  refine ⟨l, hl, e, X_injective (h.symm.trans ?_)⟩
  show (if q then (μ.arcs.get j).1 else (μ.arcs.get j).2) = _
  cases q <;> rcases l with l | l <;> simp only [e, arcOfMark] <;> rfl

/-- No mark has a slot and the head or tail of an arc on one side. -/
lemma slot_ne_arcEnd {y : Fin D.numCrossings × Fin 4} {j : Fin μ.arcs.length} {q₁ : Bool}
    {m : μ.InternalMark} (he : μ.endVariable (.inl y) = X m)
    (hq : isSource (VirtualTangleDiagram.ofLinkDiagram D) (.inl y) = q₁)
    (he' : μ.endVariable (.inr (j, q₁)) = X m) : False := by
  obtain ⟨l, hl, -, rfl⟩ := μ.arc_of_end he'
  change μ.slotVariable y = _ at he
  cases q₁
  · obtain ⟨h₁, -⟩ := μ.exists_slotVariable_of_not_isSource (Bool.eq_false_iff.1 hq)
    rw [μ.slotVariable_of_not_isSource (Bool.eq_false_iff.1 hq) ⟨_, h₁⟩ rfl] at he
    have h := X_injective he
    rcases l with ⟨x, i⟩ | p <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Sum.elim_inl, Sum.elim_inr, neighbour,
        Sum.inl.injEq, reduceCtorEq] at h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj h
    have h₁ := congrArg Fin.val (eq_of_heq h)
    have h₂ : (i : ℕ) ≠ 0 := hl
    have h₃ := i.2
    simp only at h₁
    omega
  · rw [μ.slotVariable_of_isSource hq] at he
    have h := X_injective he
    rcases l with ⟨x, i⟩ | p <;>
      simp only [↓reduceIte, Sum.elim_inl, Sum.elim_inr, neighbour, Sum.inl.injEq,
        reduceCtorEq] at h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj h
    exact hl (congrArg Fin.val (eq_of_heq h)).symm

/-- A strand runs into each mark once and out of it once. -/
theorem existsUnique_end (hμ : ∀ k, 0 < μ.circleMarks k) (m : μ.InternalMark) (q : Bool) :
    ∃! e, μ.endVariable e = X m ∧ μ.isIncoming e = q := by
  classical
  have huniq : ∀ j j' : Fin μ.arcs.length, μ.arcs.get j = μ.arcs.get j' → j = j' :=
    fun _ _ h => μ.nodup_arcs.injective_get h
  refine existsUnique_of_exists_of_unique ?_ ?_
  · rcases m with ⟨⟨y | i, hy⟩, k⟩ | ⟨f, k⟩
    swap
    · exact i.elim0
    · cases q
      · by_cases hk : (k : ℕ) + 1 < μ.edgeMarks ⟨.inl y, hy⟩
        · obtain ⟨j, hj⟩ := μ.exists_get_eq_arcOfMark
            (m := .inl ⟨⟨.inl y, hy⟩, ⟨k + 1, hk⟩⟩) (Nat.succ_ne_zero _)
          exact ⟨.inr (j, false), congrArg Prod.snd hj, rfl⟩
        · have hs : ¬isSource (VirtualTangleDiagram.ofLinkDiagram D) (.inl (D.edge y)) = true := by
            show ¬isSource _ ((VirtualTangleDiagram.ofLinkDiagram D).edge (.inl y)) = true
            simp [isSource_edge, hy]
          refine ⟨.inl (D.edge y), ?_, Bool.eq_false_iff.2 hs⟩
          refine (μ.slotVariable_of_not_isSource hs ⟨.inl y, hy⟩
            (congrArg Sum.inl (D.edge_edge y).symm)).trans (congrArg X ?_)
          refine congrArg (fun i => Sum.inl (Sigma.mk _ i)) (Fin.ext ?_)
          simp only
          omega
      · by_cases hk : (k : ℕ) = 0
        · exact ⟨.inl y, (μ.slotVariable_of_isSource hy).trans (congrArg X
            (congrArg (fun i => Sum.inl (Sigma.mk _ i)) (Fin.ext hk.symm))), hy⟩
        · obtain ⟨j, hj⟩ := μ.exists_get_eq_arcOfMark (m := .inl ⟨⟨.inl y, hy⟩, k⟩) hk
          exact ⟨.inr (j, true), congrArg Prod.fst hj, rfl⟩
    · cases q
      · obtain ⟨j, hj⟩ := μ.exists_get_eq_arcOfMark (m := .inr ⟨f, k⟩) trivial
        exact ⟨.inr (j, false), congrArg Prod.snd hj, rfl⟩
      · obtain ⟨j, hj⟩ := μ.exists_get_eq_arcOfMark
          (m := .inr ⟨f, ⟨((k : ℕ) + μ.circleMarks f - 1) % μ.circleMarks f,
            Nat.mod_lt _ (hμ f)⟩⟩) trivial
        refine ⟨.inr (j, true), (congrArg Prod.fst hj).trans (congrArg X ?_), rfl⟩
        refine congrArg (fun i => Sum.inr (Sigma.mk f i)) (Fin.ext ?_)
        show (((k : ℕ) + μ.circleMarks f - 1) % μ.circleMarks f + 1) % μ.circleMarks f = k
        rw [Nat.mod_add_mod, show (k : ℕ) + μ.circleMarks f - 1 + 1 = k + μ.circleMarks f by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
  · rintro (y | ⟨j, q₁⟩) (y' | ⟨j', q₁'⟩) ⟨he, hq⟩ ⟨he', hq'⟩ <;>
      simp only [isIncoming, Sum.elim_inl, Sum.elim_inr] at hq hq'
    · change μ.slotVariable y = _ at he
      change μ.slotVariable y' = _ at he'
      cases q
      · obtain ⟨h₁, -⟩ := μ.exists_slotVariable_of_not_isSource (Bool.eq_false_iff.1 hq)
        obtain ⟨h₂, -⟩ := μ.exists_slotVariable_of_not_isSource (Bool.eq_false_iff.1 hq')
        rw [μ.slotVariable_of_not_isSource (Bool.eq_false_iff.1 hq) ⟨_, h₁⟩ rfl] at he
        rw [μ.slotVariable_of_not_isSource (Bool.eq_false_iff.1 hq') ⟨_, h₂⟩ rfl] at he'
        have h := congrArg Sigma.fst (Sum.inl.inj (X_injective (he.trans he'.symm)))
        exact congrArg Sum.inl (D.edge.injective (Sum.inl.inj (congrArg Subtype.val h)))
      · rw [μ.slotVariable_of_isSource hq] at he
        rw [μ.slotVariable_of_isSource hq'] at he'
        have h := congrArg Sigma.fst (Sum.inl.inj (X_injective (he.trans he'.symm)))
        exact congrArg Sum.inl (Sum.inl.inj (congrArg Subtype.val h))
    · exact absurd hq' (fun hq' => μ.slot_ne_arcEnd he (hq.trans hq'.symm) he')
    · exact absurd hq (fun hq => μ.slot_ne_arcEnd he' (hq'.trans hq.symm) he)
    · obtain rfl : q₁ = q := hq
      obtain rfl : q₁' = q₁ := hq'
      obtain ⟨l, hl, e, h⟩ := μ.arc_of_end he
      obtain ⟨l', hl', e', h'⟩ := μ.arc_of_end he'
      suffices hll : l = l' by rw [huniq j j' (e.trans ((congrArg _ hll).trans e'.symm))]
      rw [h] at h'
      cases q₁' <;> rcases l with ⟨x, i⟩ | ⟨g, i⟩ <;> rcases l' with ⟨x', i'⟩ | ⟨g', i'⟩ <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Sum.elim_inl, Sum.elim_inr, neighbour,
          Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h' ⊢
      · obtain ⟨rfl, h'⟩ := Sigma.mk.inj h'
        have h₁ : (i : ℕ) - 1 = i' - 1 := congrArg Fin.val (eq_of_heq h')
        have h₂ : (i : ℕ) ≠ 0 := hl
        have h₃ : (i' : ℕ) ≠ 0 := hl'
        rw [show i = i' from Fin.ext (by omega)]
      · exact h'
      · exact h'
      · obtain ⟨rfl, h'⟩ := Sigma.mk.inj h'
        have h₁ : ((i : ℕ) + 1) % μ.circleMarks g = ((i' : ℕ) + 1) % μ.circleMarks g :=
          congrArg Fin.val (eq_of_heq h')
        have h₂ : (i : ℕ) % μ.circleMarks g = (i' : ℕ) % μ.circleMarks g :=
          Nat.ModEq.add_right_cancel' 1 h₁
        rw [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt i'.2] at h₂
        rw [Fin.ext h₂]

end LinkMarking

namespace DiagramMatching

variable {D D' : LinkDiagram} (L : DiagramMatching D D')

/-- The end is one of what is inside. -/
def IsInnerEnd : L.marking.End → Prop :=
  Sum.elim (fun y => L.crossings y.1 = none) fun j => L.arcs j.1 = none

/-- The mark has an end inside. -/
def IsBoundary (m : L.marking.InternalMark) : Prop :=
  ∃ e, L.IsInnerEnd e ∧ L.marking.endVariable e = X m

/-- The end inside of an end of what is inside. -/
lemma innerEnd_eq_endVariable
    (e : {y : Fin D.numCrossings × Fin 4 // L.crossings y.1 = none} ⊕
      {j : Fin L.marking.arcs.length // L.arcs j = none} × Bool) :
    L.innerEnd e = L.marking.endVariable (e.map Subtype.val (Prod.map Subtype.val id)) := by
  rcases e with y | j <;> rfl

/-- A replacement keeps the direction of the slots outside. -/
lemma isSource_eq {c : Fin D.numCrossings} {c' : Fin D'.numCrossings} (h : c' ∈ L.crossings c)
    (k : Fin 4) :
    isSource (VirtualTangleDiagram.ofLinkDiagram D') (.inl (c', k)) =
      isSource (VirtualTangleDiagram.ofLinkDiagram D) (.inl (c, k)) := by
  show (![false, D'.isPositive c', true, !D'.isPositive c'] : Fin 4 → Bool) k =
    (![false, D.isPositive c, true, !D.isPositive c] : Fin 4 → Bool) k
  rw [L.isPositive_eq c c' h]

/-- An end outside has one corresponding to it, at the matched mark. -/
lemma exists_end_of_not_isInnerEnd {e : L.marking.End} (he : ¬L.IsInnerEnd e)
    {m : L.marking.InternalMark} (hm : L.marking.endVariable e = X m) :
    ∃ e' m', m' ∈ L.marks m ∧ L.marking'.endVariable e' = X m' ∧
      ¬L.symm.IsInnerEnd e' ∧ L.marking'.isIncoming e' = L.marking.isIncoming e := by
  rcases e with ⟨c, k⟩ | ⟨j, q⟩
  · obtain ⟨c', hc⟩ := Option.ne_none_iff_exists'.1 he
    obtain ⟨a, a', ha, e₁, e₂⟩ := L.slot_eq c c' hc k
    obtain rfl : a = m := X_injective (e₁.symm.trans hm)
    refine ⟨.inl (c', k), a', ha, e₂, fun h => ?_, L.isSource_eq hc k⟩
    exact absurd ((PEquiv.eq_some_iff _).2 hc)
      (by rw [show L.crossings.symm c' = none from h]; simp)
  · obtain ⟨j', hj⟩ := Option.ne_none_iff_exists'.1 he
    obtain ⟨a, a', b, b', ha, hb, e₁, e₂⟩ := L.arc_eq j j' hj
    have hn : ¬L.symm.IsInnerEnd (.inr (j', q)) := fun h =>
      absurd ((PEquiv.eq_some_iff _).2 hj) (by rw [show L.arcs.symm j' = none from h]; simp)
    cases q
    · obtain rfl : b = m := X_injective ((congrArg Prod.snd e₁).symm.trans hm)
      exact ⟨.inr (j', false), b', hb, congrArg Prod.snd e₂, hn, rfl⟩
    · obtain rfl : a = m := X_injective ((congrArg Prod.fst e₁).symm.trans hm)
      exact ⟨.inr (j', true), a', ha, congrArg Prod.fst e₂, hn, rfl⟩

/-- A mark with no end inside is matched. -/
lemma exists_mem_of_not_isBoundary {m : L.marking.InternalMark} (h : ¬L.IsBoundary m) :
    ∃ m', m' ∈ L.marks m := by
  obtain ⟨e, ⟨he, -⟩, -⟩ := L.marking.existsUnique_end L.circleMarks_pos m true
  obtain ⟨e', m', hm, -⟩ := L.exists_end_of_not_isInnerEnd (fun hi => h ⟨e, hi, he⟩) he
  exact ⟨m', hm⟩

/-- The mark has an end inside at which a strand runs into it, or out of it. -/
def IsInnerAt (m : L.marking.InternalMark) (q : Bool) : Prop :=
  ∃ e, L.IsInnerEnd e ∧ L.marking.endVariable e = X m ∧ L.marking.isIncoming e = q

lemma isBoundary_iff_exists_isInnerAt {m : L.marking.InternalMark} :
    L.IsBoundary m ↔ ∃ q, L.IsInnerAt m q :=
  ⟨fun ⟨e, he, hv⟩ => ⟨_, e, he, hv, rfl⟩, fun ⟨_, e, he, hv, _⟩ => ⟨e, he, hv⟩⟩

/-- Matched marks have their ends inside on the same sides. -/
theorem isInnerAt_iff {m : L.marking.InternalMark} {m' : L.marking'.InternalMark}
    (hm : m' ∈ L.marks m) (q : Bool) : L.symm.IsInnerAt m' q ↔ L.IsInnerAt m q := by
  have key : ∀ {D₁ D₂ : LinkDiagram} (M : DiagramMatching D₁ D₂) {a : M.marking.InternalMark}
      {a' : M.marking'.InternalMark}, a' ∈ M.marks a → M.symm.IsInnerAt a' q →
        M.IsInnerAt a q := by
    rintro D₁ D₂ M a a' ha ⟨e', he', hv', hin'⟩
    by_contra h
    obtain ⟨e, ⟨he, hin⟩, -⟩ := M.marking.existsUnique_end M.circleMarks_pos a q
    obtain ⟨e₁, a₁, ha₁, hv₁, hn, hin₁⟩ :=
      M.exists_end_of_not_isInnerEnd (fun hi => h ⟨e, hi, he, hin⟩) he
    obtain rfl : a₁ = a' := Option.some.inj (ha₁.symm.trans ha)
    have h₁ : e₁ = e' := (M.marking'.existsUnique_end M.circleMarks_pos' a₁ q).unique
      ⟨hv₁, hin₁.trans hin⟩ ⟨hv', hin'⟩
    exact hn (h₁ ▸ he')
  exact ⟨key L hm, key L.symm ((PEquiv.mem_iff_mem L.marks).2 hm)⟩

/-- Matched marks have ends inside together. -/
theorem isBoundary_iff {m : L.marking.InternalMark} {m' : L.marking'.InternalMark}
    (hm : m' ∈ L.marks m) : L.symm.IsBoundary m' ↔ L.IsBoundary m :=
  L.symm.isBoundary_iff_exists_isInnerAt.trans
    ((exists_congr (L.isInnerAt_iff hm)).trans L.isBoundary_iff_exists_isInnerAt.symm)

/-- Where the boundary has different marks, a matched mark has at most one end inside. -/
lemma HasDistinctBoundary.end_unique (h : L.HasDistinctBoundary) {e e' : L.marking.End}
    (he : L.IsInnerEnd e) (he' : L.IsInnerEnd e') {m : L.marking.InternalMark}
    {m' : L.marking'.InternalMark} (hm : m' ∈ L.marks m)
    (hv : L.marking.endVariable e = X m) (hv' : L.marking.endVariable e' = X m) : e = e' := by
  have hlift : ∀ e : L.marking.End, L.IsInnerEnd e →
      ∃ e₀ : {y : Fin D.numCrossings × Fin 4 // L.crossings y.1 = none} ⊕
        {j : Fin L.marking.arcs.length // L.arcs j = none} × Bool,
        e₀.map Subtype.val (Prod.map Subtype.val id) = e := by
    rintro (y | ⟨j, q⟩) hy
    · exact ⟨.inl ⟨y, hy⟩, rfl⟩
    · exact ⟨.inr (⟨j, hy⟩, q), rfl⟩
  obtain ⟨a, rfl⟩ := hlift e he
  obtain ⟨b, rfl⟩ := hlift e' he'
  rw [h a b m m' hm ((L.innerEnd_eq_endVariable a).trans hv)
    ((L.innerEnd_eq_endVariable b).trans hv')]

end DiagramMatching

end Canon.LinkHomology.KhovanovRozansky

end
