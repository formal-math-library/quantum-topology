import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.Compare

/-!
# The marking on a side without arcs inside

Where the arcs inside a least replacement join only marks inside, an edge of the first diagram has
two marks just when both its ends are inside and it is no side of the step, and otherwise one; so
have the circles. So such a marking is determined by the crossings and the sides inside.

## Main results

* `DiagramMatching.IsLeast.symm`;
* `DiagramMatching.IsLeast.marking_eq`;
* `DiagramMatching.exists_rightComparison`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

variable {D D' : LinkDiagram}

namespace DiagramMatching

/-- A least replacement read backwards is least. -/
theorem IsLeast.symm {L : DiagramMatching D D'} (h : L.IsLeast) : L.symm.IsLeast := by
  intro j' a' b' hj hget
  obtain ⟨j, hj₀⟩ := Option.ne_none_iff_exists'.1 hj
  have hj' : j' ∈ L.arcs j := (PEquiv.eq_some_iff _).1 hj₀
  obtain ⟨b, b₁, a, a₁, hb, ha, e, e'⟩ := L.arc_eq j j' hj'
  have h' : L.marking'.arcs.get j' = (X b', X a') := hget
  obtain rfl : b₁ = b' := X_injective (congrArg Prod.fst (e'.symm.trans h'))
  obtain rfl : a₁ = a' := X_injective (congrArg Prod.snd (e'.symm.trans h'))
  have hne : L.arcs j ≠ none := fun h => by
    have := hj'.symm.trans h
    cases this
  rcases h j a b hne e with rfl | ⟨h₁, h₂⟩
  · exact .inl (Option.some.inj (ha.symm.trans hb))
  · exact .inr ⟨(L.isBoundary_iff ha).2 h₁, (L.isBoundary_iff hb).2 h₂⟩

variable {L : DiagramMatching D D'}

/-- Marks inside the first diagram are one on each edge or circle of a side. -/
lemma eq_of_sides {sides : List ((Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles)}
    (hside : ∀ m, L.marks m = none ↔ ∃ z ∈ sides, L.marking.MarkLiesOn m z)
    (hone : ∀ z ∈ sides, ∀ m l, L.marking.MarkLiesOn m z → L.marking.MarkLiesOn l z → m = l)
    {m l : L.marking.InternalMark} (hm : L.marks m = none)
    (h : L.marking.toMark m = L.marking.toMark l) : m = l := by
  obtain ⟨z, hz, hmz⟩ := (hside m).1 hm
  refine hone z hz m l hmz ((L.marking.markLiesOn_iff l z).2 ?_)
  rw [← h, ← L.marking.markLiesOn_iff]
  exact hmz

/-- The two different marks of an arc outside a least replacement. -/
lemma IsLeast.two_ends (h : L.IsLeast)
    (harc : ∀ j m l, L.arcs j = none → L.marking.arcs.get j = (X m, X l) →
      L.marks m = none ∧ L.marks l = none)
    {j : Fin L.marking.arcs.length} {a b : L.marking.InternalMark}
    (hj : L.marking.arcs.get j = (X b, X a)) (hne : a ≠ b)
    (hone : L.marks a = none → L.marks b = none → a = b) :
    ∃ y y' : Fin D.numCrossings × Fin 4, L.crossings y.1 = none ∧ L.crossings y'.1 = none ∧
      L.marking.slotVariable y = X a ∧ L.marking.isIncoming (.inl y) = true ∧
      L.marking.slotVariable y' = X b ∧ L.marking.isIncoming (.inl y') = false ∧
      L.marks a ≠ none ∧ L.marks b ≠ none := by
  have hout : L.arcs j ≠ none := fun hn =>
    have := harc j b a hn hj
    hne (hone this.2 this.1)
  obtain ⟨ha, hb⟩ := (h j a b hout hj).resolve_left hne
  obtain ⟨j', hj'⟩ := Option.ne_none_iff_exists'.1 hout
  obtain ⟨b₁, b', a₁, a', hbm, ham, e, -⟩ := L.arc_eq j j' hj'
  obtain rfl : b₁ = b := X_injective (congrArg Prod.fst (e.symm.trans hj))
  obtain rfl : a₁ = a := X_injective (congrArg Prod.snd (e.symm.trans hj))
  have hsome : ∀ {m m'}, m' ∈ L.marks m → L.marks m ≠ none := fun {m m'} hm h => by
    rw [h] at hm; cases hm
  have key : ∀ m q, L.marks m ≠ none → L.IsBoundary m →
      L.marking.endVariable (.inr (j, !q)) = X m → ∃ y, L.crossings y.1 = none ∧
        L.marking.slotVariable y = X m ∧ L.marking.isIncoming (.inl y) = q := by
    intro m q hm ⟨e₀, he₀, hv⟩ harcend
    rcases e₀ with y | ⟨i, q₀⟩
    · refine ⟨y, he₀, hv, ?_⟩
      by_contra hne'
      have := (L.marking.existsUnique_end L.circleMarks_pos m (!q)).unique
        (y₁ := .inl y) (y₂ := .inr (j, !q))
        ⟨hv, by cases q <;> simpa using hne'⟩ ⟨harcend, rfl⟩
      cases this
    · obtain ⟨x, z, hxz, -⟩ := L.marking.exists_arc_eq i
      obtain ⟨hx, hz⟩ := harc i x z he₀ hxz
      refine absurd ?_ hm
      cases q₀
      · obtain rfl : z = m := X_injective ((congrArg Prod.snd hxz).symm.trans hv)
        exact hz
      · obtain rfl : x = m := X_injective ((congrArg Prod.fst hxz).symm.trans hv)
        exact hx
  obtain ⟨y, hy, hys, hyq⟩ := key a₁ true (hsome ham) ha (congrArg Prod.snd hj)
  obtain ⟨y', hy', hys', hyq'⟩ := key b₁ false (hsome hbm) hb (congrArg Prod.fst hj)
  exact ⟨y, y', hy, hy', hys, hyq, hys', hyq', hsome ham, hsome hbm⟩

variable {sides : List ((Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles)}
  (h : L.IsLeast)
  (hside : ∀ m, L.marks m = none ↔ ∃ z ∈ sides, L.marking.MarkLiesOn m z)
  (hone : ∀ z ∈ sides, ∀ m l, L.marking.MarkLiesOn m z → L.marking.MarkLiesOn l z → m = l)
  (harc : ∀ j m l, L.arcs j = none → L.marking.arcs.get j = (X m, X l) →
    L.marks m = none ∧ L.marks l = none)
include h hside hone harc

/-- Each circle has one mark. -/
lemma IsLeast.circleMarks_eq_one (f : Fin D.numFreeCircles) : L.marking.circleMarks f = 1 := by
  by_contra hne
  have hpos := L.circleMarks_pos f
  have hlt : 1 < L.marking.circleMarks f := lt_of_le_of_ne hpos (Ne.symm hne)
  obtain ⟨j, hj⟩ := L.marking.exists_get_eq_arcOfMark (m := .inr ⟨f, ⟨0, hpos⟩⟩) trivial
  have hab : (.inr ⟨f, ⟨0, hpos⟩⟩ : L.marking.InternalMark) ≠
      L.marking.neighbour (.inr ⟨f, ⟨0, hpos⟩⟩) := fun e => by
    have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj (Sum.inr.inj e)).2)
    simp [Nat.mod_eq_of_lt hlt] at this
  obtain ⟨y, -, -, -, hy, -⟩ := h.two_ends harc hj hab fun ha _ => eq_of_sides hside hone ha rfl
  obtain ⟨x, k, hk⟩ := L.marking.exists_slotVariable_eq y
  exact Sum.inl_ne_inr (X_injective (hk.symm.trans hy))

/-- An edge has one mark, or two if both its ends are inside and it is no side. -/
lemma IsLeast.edgeMarks_eq (hd : L.HasDistinctBoundary) (y : Fin D.numCrossings × Fin 4)
    (hy : isSource (VirtualTangleDiagram.ofLinkDiagram D) (.inl y) = true)
    [Decidable (L.crossings y.1 = none ∧ L.crossings (D.edge y).1 = none ∧
      ∀ z ∈ sides, pointMark D z ≠ .inl ⟨y, hy⟩)] :
    L.marking.edgeMarks ⟨.inl y, hy⟩ =
      if L.crossings y.1 = none ∧ L.crossings (D.edge y).1 = none ∧
        ∀ z ∈ sides, pointMark D z ≠ .inl ⟨y, hy⟩ then 2 else 1 := by
  set x : DiagramEdge (VirtualTangleDiagram.ofLinkDiagram D) := ⟨.inl y, hy⟩
  have hpos := L.marking.edgeMarks_pos_of_link x
  have hy' : ¬isSource (VirtualTangleDiagram.ofLinkDiagram D) (.inl (D.edge y)) = true := by
    show ¬isSource _ ((VirtualTangleDiagram.ofLinkDiagram D).edge (.inl y)) = true
    simp [isSource_edge, hy]
  have hfirst := L.marking.slotVariable_of_isSource hy
  have hlast := L.marking.slotVariable_of_not_isSource hy' x
    (congrArg Sum.inl (D.edge_edge y).symm)
  have hmatched : ∀ m, L.marking.toMark m = .inl ⟨y, hy⟩ → L.marks m ≠ none →
      ∀ z ∈ sides, pointMark D z ≠ .inl ⟨y, hy⟩ := fun m hm hn z hz he =>
    hn ((hside m).2 ⟨z, hz, (L.marking.markLiesOn_iff m z).2 (hm.trans he.symm)⟩)
  by_cases hn : L.marking.edgeMarks x = 1
  · rw [hn, if_neg]
    rintro ⟨h₁, h₂, h₃⟩
    obtain ⟨m', hm'⟩ : ∃ m', m' ∈ L.marks (.inl ⟨x, ⟨0, hpos⟩⟩) := by
      refine Option.ne_none_iff_exists'.1 fun hnone => ?_
      obtain ⟨z, hz, hlies⟩ := (hside _).1 hnone
      exact h₃ z hz ((L.marking.markLiesOn_iff _ z).1 hlies).symm
    have := HasDistinctBoundary.end_unique L hd (e := .inl y) (e' := .inl (D.edge y)) h₁ h₂ hm'
      hfirst (hlast.trans (congrArg (fun k => X (Sum.inl (Sigma.mk x k)))
        (Fin.ext (by simp only; omega))))
    exact D.edge_ne y (Sum.inl.inj this).symm
  · obtain ⟨j, hj⟩ := L.marking.exists_get_eq_arcOfMark (m := .inl ⟨x, ⟨1, by omega⟩⟩) one_ne_zero
    have hab : L.marking.neighbour (.inl ⟨x, ⟨1, by omega⟩⟩) ≠ .inl ⟨x, ⟨1, by omega⟩⟩ :=
        fun e => by
      have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj (Sum.inl.inj e)).2)
      simp at this
    obtain ⟨z, z', hz, hz', hzs, hzq, hzs', hzq', hna, -⟩ :=
      h.two_ends harc hj hab fun ha _ => eq_of_sides hside hone ha rfl
    rw [L.marking.slotVariable_of_isSource hzq] at hzs
    have e₁ := congrArg Sigma.fst (Sum.inl.inj (X_injective hzs))
    obtain rfl : z = y := Sum.inl.inj (congrArg Subtype.val e₁)
    obtain ⟨hz₀, -⟩ := L.marking.exists_slotVariable_of_not_isSource (Bool.eq_false_iff.1 hzq')
    rw [L.marking.slotVariable_of_not_isSource (Bool.eq_false_iff.1 hzq') ⟨_, hz₀⟩ rfl] at hzs'
    have e₂ := Sum.inl.inj (X_injective hzs')
    have e₃ : D.edge z' = z := Sum.inl.inj (congrArg Subtype.val (congrArg Sigma.fst e₂))
    subst e₃
    have e₄ : L.marking.edgeMarks x - 1 = 1 :=
      congrArg Fin.val (eq_of_heq (Sigma.mk.inj e₂).2)
    rw [if_pos ⟨hz, (D.edge_edge z').symm ▸ hz', hmatched _ rfl hna⟩]
    omega

omit h hside hone harc in
/-- Least replacements with the same crossings and sides inside the first diagram, where the arcs
inside join only marks inside, mark it equally. -/
theorem IsLeast.marking_eq {M : DiagramMatching D D'} (hL : L.IsLeast) (hM : M.IsLeast)
    (hLd : L.HasDistinctBoundary) (hMd : M.HasDistinctBoundary)
    (hcr : M.crossings = L.crossings)
    (hside : ∀ m, L.marks m = none ↔ ∃ z ∈ sides, L.marking.MarkLiesOn m z)
    (hside' : ∀ m, M.marks m = none ↔ ∃ z ∈ sides, M.marking.MarkLiesOn m z)
    (hone : ∀ z ∈ sides, ∀ m l, L.marking.MarkLiesOn m z → L.marking.MarkLiesOn l z → m = l)
    (hone' : ∀ z ∈ sides, ∀ m l, M.marking.MarkLiesOn m z → M.marking.MarkLiesOn l z → m = l)
    (harc : ∀ j m l, L.arcs j = none → L.marking.arcs.get j = (X m, X l) →
      L.marks m = none ∧ L.marks l = none)
    (harc' : ∀ j m l, M.arcs j = none → M.marking.arcs.get j = (X m, X l) →
      M.marks m = none ∧ M.marks l = none) : L.marking = M.marking := by
  classical
  have he : L.marking.edgeMarks = M.marking.edgeMarks := by
    funext x
    obtain ⟨y | i, hy⟩ := x
    · rw [hL.edgeMarks_eq hside hone harc hLd y hy, hM.edgeMarks_eq hside' hone' harc' hMd y hy,
        hcr]
    · exact i.elim0
  have hc : L.marking.circleMarks = M.marking.circleMarks := by
    funext f
    exact (hL.circleMarks_eq_one hside hone harc f).trans
      (hM.circleMarks_eq_one hside' hone' harc' f).symm
  generalize L.marking = μ at he hc ⊢
  generalize M.marking = ν at he hc ⊢
  obtain ⟨a, b, c⟩ := μ
  obtain ⟨a', b', c'⟩ := ν
  obtain rfl : a = a' := he
  obtain rfl : b = b' := hc
  rfl

omit h hside hone harc in
/-- Where the arcs inside the second diagram join only marks inside, least replacements with the
same crossings and sides inside compare there. -/
theorem exists_rightComparison {M : DiagramMatching D D'}
    {sides' : List ((Fin D'.numCrossings × Fin 4) ⊕ Fin D'.numFreeCircles)}
    (hL : L.IsLeast) (hM : M.IsLeast)
    (hLd : L.symm.HasDistinctBoundary) (hMd : M.symm.HasDistinctBoundary)
    (hcr : M.crossings = L.crossings)
    (hside : ∀ m, L.marks.symm m = none ↔ ∃ z ∈ sides', L.marking'.MarkLiesOn m z)
    (hside' : ∀ m, M.marks.symm m = none ↔ ∃ z ∈ sides', M.marking'.MarkLiesOn m z)
    (hone : ∀ z ∈ sides', ∀ m l, L.marking'.MarkLiesOn m z → L.marking'.MarkLiesOn l z → m = l)
    (hone' : ∀ z ∈ sides', ∀ m l, M.marking'.MarkLiesOn m z → M.marking'.MarkLiesOn l z → m = l)
    (harc : ∀ j m l, L.arcs.symm j = none → L.marking'.arcs.get j = (X m, X l) →
      L.marks.symm m = none ∧ L.marks.symm l = none)
    (harc' : ∀ j m l, M.arcs.symm j = none → M.marking'.arcs.get j = (X m, X l) →
      M.marks.symm m = none ∧ M.marks.symm l = none) :
    Nonempty (L.RightComparison M) := by
  have e : L.marking' = M.marking' := IsLeast.marking_eq (L := L.symm) (M := M.symm) hL.symm
    hM.symm hLd hMd (congrArg PEquiv.symm hcr) hside hside' hone hone' harc harc'
  obtain ⟨R, hR⟩ : ∃ R : Marking.Relabelling L.marking' M.marking',
      LinkMarking.Follows R D'.identityRelabelling := by
    have key : ∀ ν : LinkMarking D', L.marking' = ν → ∃ R : Marking.Relabelling L.marking' ν,
        LinkMarking.Follows R D'.identityRelabelling := by
      rintro _ rfl
      exact ⟨_, L.marking'.follows_rotation 0 L.circleMarks_pos'⟩
    exact key _ e
  have hto : ∀ m, M.marking'.toMark (R.mark m) = L.marking'.toMark m := fun m =>
    (hR.toMark m).trans (by rcases L.marking'.toMark m with ⟨y, hy⟩ | f <;> rfl)
  have hmarks : ∀ m, M.marks.symm (R.mark m) = none ↔ L.marks.symm m = none := fun m => by
    simp only [hside', hside, LinkMarking.markLiesOn_iff, hto]
  have htail : ∀ {N : DiagramMatching D D'},
      (∀ j m l, N.arcs.symm j = none → N.marking'.arcs.get j = (X m, X l) →
        N.marks.symm m = none ∧ N.marks.symm l = none) →
      ∀ j m l, N.marking'.arcs.get j = (X m, X l) →
        (N.arcs.symm j = none ↔ N.marks.symm l = none) := by
    intro N hN j m l e
    refine ⟨fun h => (hN j m l h e).2, fun h => ?_⟩
    by_contra hne
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨_, m', b, l', -, hb, -, e'⟩ := N.arc_eq i j ((PEquiv.eq_some_iff _).1 hi)
    obtain rfl : l' = l := X_injective (congrArg Prod.snd (e'.symm.trans e))
    rw [(PEquiv.eq_some_iff _).2 hb] at h
    cases h
  refine ⟨⟨R, hR, hcr, hmarks, fun j => ?_⟩⟩
  obtain ⟨m, l, e₀, -⟩ := L.marking'.exists_arc_eq j
  rw [htail harc j m l e₀, htail harc' (R.arc j) (R.mark m) (R.mark l)
    ((R.get_arc j).trans (by rw [e₀, Prod.map_apply, rename_X, rename_X])), hmarks]

end DiagramMatching

end Canon.LinkHomology.KhovanovRozansky

end
