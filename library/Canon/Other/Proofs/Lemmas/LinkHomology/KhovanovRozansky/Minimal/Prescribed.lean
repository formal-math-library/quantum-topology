import Canon.Other.Proofs.Lemmas.Knot.Reidemeister
import Canon.Other.Proofs.Lemmas.LinkHomology.StateSaddle
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.Circles
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.Counts
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.Saddles

/-!
# Least replacements of relabellings, moves and births

A relabelling, a Reidemeister move or a birth leaves no arc between boundary marks inside the
second diagram, so it determines a least replacement up to renaming the marks.

## Main results

* `DiagramMatching.nonempty_renamed_of_isPrescribed`;
* `DiagramMatching.IsLeast.nonempty_renamed_relabel`,
  `DiagramMatching.IsLeast.nonempty_renamed_birth`,
  `DiagramMatching.IsLeast.nonempty_renamed_move`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

variable {D D' : LinkDiagram}

/-- Points of one edge or circle lie on one circle of every state. -/
lemma markedCircle_eq_of_pointMark_eq (B : Finset (Fin D.numCrossings))
    {z w : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles}
    (h : pointMark D z = pointMark D w) :
    markedCircle (D := D.toUnorientedDiagram) z B = markedCircle w B := by
  rcases z with y | f <;> rcases w with y' | g
  · obtain ⟨x, hx⟩ := exists_markAt_eq y
    have hx' : markAt D y' = .inl x := (show markAt D y = markAt D y' from h).symm.trans hx
    have key : ∀ z, markAt D z = .inl x → D.circleThrough B z = D.circleThrough B x.1 :=
      fun z hz => by
        rcases (markAt_eq_inl_iff z x).1 hz with e | e <;> rw [e]
        exact (D.toUnorientedDiagram.circleThrough_edge B z).symm
    exact (key y hx).trans (key y' hx').symm
  · exact absurd h (owner_inl_ne_inr y g)
  · exact absurd h.symm (owner_inl_ne_inr y' f)
  · exact congrArg Sum.inr (Sum.inr.inj h)

/-- Different free circles go to different places in a first move. -/
lemma kinkPoint_injective (M : ReidemeisterOneData D D') {f g : Fin D.numFreeCircles}
    (h : pointMark D' (kinkPoint M.crossing M.s f) = pointMark D' (kinkPoint M.crossing M.s g)) :
    f = g := by
  have hn : D.numFreeCircles ≤ D'.numFreeCircles + 1 := by
    by_cases hl : D'.edge (M.crossing, M.s + 2) = (M.crossing, M.s + 3)
    · have := M.isKink.numFreeCircles_of_loop M.isErasure hl; omega
    · have := M.isKink.numFreeCircles_eq M.isErasure hl; omega
  have := f.isLt
  have := g.isLt
  unfold kinkPoint at h
  split_ifs at h
  · exact Fin.ext (congrArg (fun i : Fin D'.numFreeCircles => (i : ℕ)) (Sum.inr.inj h))
  · exact absurd h.symm (owner_inl_ne_inr _ _)
  · exact absurd h (owner_inl_ne_inr _ _)
  · exact Fin.ext (by omega)

namespace DiagramMatching

variable {L M : DiagramMatching D D'}

/-- The slots of a crossing inside follow, as their marks outside do. -/
lemma RightComparison.Carries.slotVariable_of_follows {C : L.RightComparison M}
    {σ : L.marking.InternalMark ≃ M.marking.InternalMark} (hσ : C.Carries σ)
    {τ : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4}
    {ρ : Fin D.numCrossings × Fin 4 → Fin D'.numCrossings × Fin 4}
    (hτ : Function.Surjective τ)
    (hL : ∀ x m m' l, m' ∈ L.marks m → L.marking.slotVariable (τ x) = X m →
      L.marking'.slotVariable (ρ x) = X l → m' = l)
    (hM : ∀ x m m' l, m' ∈ M.marks m → M.marking.slotVariable (τ x) = X m →
      M.marking'.slotVariable (ρ x) = X l → m' = l)
    {sides : List ((Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles)}
    (hside : ∀ m, L.marks m = none ↔ ∃ z ∈ sides, L.marking.MarkLiesOn m z)
    (hside' : ∀ m, M.marks m = none ↔ ∃ z ∈ sides, M.marking.MarkLiesOn m z)
    (hone' : ∀ z ∈ sides, ∀ m l, M.marking.MarkLiesOn m z → M.marking.MarkLiesOn l z → m = l)
    (y : Fin D.numCrossings × Fin 4) :
    M.marking.slotVariable y = rename σ (L.marking.slotVariable y) := by
  obtain ⟨x, rfl⟩ := hτ y
  obtain ⟨m, hm⟩ := L.marking.exists_endVariable_eq (.inl (τ x))
  obtain ⟨a, ha⟩ := M.marking.exists_endVariable_eq (.inl (τ x))
  change L.marking.slotVariable (τ x) = X m at hm
  change M.marking.slotVariable (τ x) = X a at ha
  rw [ha, hm, rename_X]
  refine congrArg X ?_
  have hto : M.marking.toMark a = L.marking.toMark m :=
    (LinkMarking.toMark_of_slotVariable ha).trans (LinkMarking.toMark_of_slotVariable hm).symm
  have hnone : M.marks a = none ↔ L.marks m = none := by
    simp only [hside', hside, LinkMarking.markLiesOn_iff, hto]
  cases h : L.marks m with
  | none =>
    exact eq_of_sides hside' hone' (hnone.2 h) (hto.trans (hσ.inner m h).2.symm)
  | some m' =>
    obtain ⟨l, hl⟩ := L.marking'.exists_endVariable_eq (.inl (ρ x))
    change L.marking'.slotVariable (ρ x) = X l at hl
    obtain ⟨a', ha'⟩ := Option.ne_none_iff_exists'.1 fun e => by
      rw [hnone.1 e] at h
      cases h
    obtain rfl := hL x m m' l h hm hl
    obtain rfl := hM x a a' (C.right.mark m') ha' ha
      ((C.slotVariable_right (ρ x)).trans
        ((congrArg (rename C.right.mark) hl).trans (rename_X _ _)))
    exact hσ.eq_of_mem h ha'

variable {S : Finset (Fin D.numCrossings)} {old : Fin D.numCrossings → Fin D'.numCrossings}
  {point : Fin D.numFreeCircles → (Fin D'.numCrossings × Fin 4) ⊕ Fin D'.numFreeCircles → Prop}
  {sides : List ((Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles)}
  {sides' : List ((Fin D'.numCrossings × Fin 4) ⊕ Fin D'.numFreeCircles)} {k k' : ℕ}

/-- Least replacements that differ as prescribed are renamings of each other if the arcs inside
the second diagram join only marks inside, the slots inside the first follow, and different
circles go to different places. -/
theorem nonempty_renamed_of_isPrescribed (hL : L.IsLeast) (hM : M.IsLeast)
    (h : L.IsPrescribed S old point sides sides' k k')
    (h' : M.IsPrescribed S old point sides sides' k k')
    (harc : ∀ j m l, L.arcs.symm j = none → L.marking'.arcs.get j = (X m, X l) →
      L.marks.symm m = none ∧ L.marks.symm l = none)
    (harc' : ∀ j m l, M.arcs.symm j = none → M.marking'.arcs.get j = (X m, X l) →
      M.marks.symm m = none ∧ M.marks.symm l = none)
    (hk : k = 0 ∨ S = ∅ ∧ sides = [] ∧ k ≤ 2)
    (hslot : ∀ (C : L.RightComparison M) σ, C.Carries σ → ∀ c i, L.crossings c = none →
      M.marking.slotVariable (c, i) = rename σ (L.marking.slotVariable (c, i)))
    (hsides : ∀ z ∈ sides, ∀ f, pointMark D z ≠ .inr f)
    (hinj : ∀ f g z w, point f z → point g w → pointMark D' z = pointMark D' w → f = g) :
    Nonempty (L.Renamed M) := by
  obtain ⟨h₁, h₂, -, h₄, h₅, h₆, h₇, h₈, h₉, -⟩ := h
  obtain ⟨h₁', h₂', -, h₄', h₅', h₆', h₇', h₈', h₉', -⟩ := h'
  have hcr : M.crossings = L.crossings :=
    PEquiv.ext fun c => Option.ext fun c' => (h₁' c c').trans (h₁ c c').symm
  obtain ⟨C⟩ := exists_rightComparison hL hM h₄ h₄' hcr h₆ h₆' h₈ h₈' harc harc'
  have hex : ∀ {N N' : DiagramMatching D D'},
      (∀ m, N.marks m = none ↔ ∃ z ∈ sides, N.marking.MarkLiesOn m z) →
      (∀ m, N'.marks m = none ↔ ∃ z ∈ sides, N'.marking.MarkLiesOn m z) →
      ∀ m, N.marks m = none → ∃ x, N'.marks x = none ∧
        N'.marking.toMark x = N.marking.toMark m := by
    intro N N' hN hN' m hm
    obtain ⟨z, hz, hmz⟩ := (hN m).1 hm
    refine ⟨_, (hN' _).2 ⟨z, hz, ?_⟩, N'.marking.toMark_firstMark N'.circleMarks_pos _⟩
    rw [LinkMarking.markLiesOn_iff, LinkMarking.toMark_firstMark]
    exact (N.marking.markLiesOn_iff m z).1 hmz
  obtain ⟨σ, hσ⟩ := C.exists_carries (hex h₅ h₅')
    (fun x hx => (hex h₅' h₅ x hx).imp fun m hm => ⟨hm.1, hm.2.symm⟩)
    (fun _ _ hm _ e => eq_of_sides h₅ h₇ hm e) (fun _ _ hm _ e => eq_of_sides h₅' h₇' hm e)
  refine hσ.nonempty_renamed_of_point (hslot C σ hσ) (fun j hj => ?_) (h₉.trans h₉'.symm)
    (fun m f hm hn => ?_) h₂ h₂' hinj
  · rcases hk with rfl | ⟨rfl, rfl, hk⟩
    · have : Nonempty {j // L.arcs j = none} := ⟨⟨j, hj⟩⟩
      exact absurd h₉ Nat.card_pos.ne'
    · refine hσ.arc_mem_of_card_le (fun c hc => ?_) (fun m hm => ?_) (h₉.trans_le hk)
        (h₉.trans h₉'.symm) hj
      · have := (h₁ c (old c)).2 ⟨Finset.notMem_empty c, rfl⟩
        rw [hc] at this
        cases this
      · obtain ⟨z, hz, -⟩ := (h₅ m).1 hm
        cases hz
  · obtain ⟨z, hz, hmz⟩ := (h₅ m).1 hn
    exact hsides z hz f (((L.marking.markLiesOn_iff m z).1 hmz).symm.trans hm)

/-- No arc lies inside the second diagram. -/
lemma false_of_arc_inside (h : L.IsPrescribed S old point sides sides' k 0)
    {j : Fin L.marking'.arcs.length} (hj : L.arcs.symm j = none) : False := by
  have : Nonempty {j // L.arcs.symm j = none} := ⟨⟨j, hj⟩⟩
  exact Nat.card_pos.ne' h.2.2.2.2.2.2.2.2.2

/-- A crossing outside the set of those inside has no slot inside. -/
lemma IsPrescribed.crossings_ne_none (h : L.IsPrescribed ∅ old point sides sides' k k')
    (c : Fin D.numCrossings) : L.crossings c ≠ none := fun hc => by
  have := (h.1 c (old c)).2 ⟨Finset.notMem_empty c, rfl⟩
  rw [hc] at this
  cases this

/-- Least replacements of one relabelling are renamings of each other. -/
theorem IsLeast.nonempty_renamed_relabel (hL : L.IsLeast) (hM : M.IsLeast) {e : D.Relabelling D'}
    (h : L.IsMadeBy (.relabel e)) (h' : M.IsMadeBy (.relabel e)) : Nonempty (L.Renamed M) :=
  nonempty_renamed_of_isPrescribed hL hM h h'
    (fun _ _ _ hj _ => (false_of_arc_inside h hj).elim)
    (fun _ _ _ hj _ => (false_of_arc_inside h' hj).elim)
    (.inl rfl) (fun _ _ _ c _ hc => absurd hc (h.crossings_ne_none c)) (fun z hz => by cases hz)
    fun f g z w hz hw e' => by
      subst hz hw
      exact e.circle.injective (Sum.inr.inj e')

/-- Least replacements of one move are renamings of each other. -/
theorem IsLeast.nonempty_renamed_move (hL : L.IsLeast) (hM : M.IsLeast)
    {m : ReidemeisterMove D D'} (h : L.IsMove m) (h' : M.IsMove m) :
    Nonempty (L.Renamed M) := by
  cases m with
  | one m =>
    exact nonempty_renamed_of_isPrescribed hL hM h h'
      (fun _ _ _ hj _ => (false_of_arc_inside h hj).elim)
      (fun _ _ _ hj _ => (false_of_arc_inside h' hj).elim)
      (.inr ⟨rfl, rfl, by omega⟩) (fun _ _ _ c _ hc => absurd hc (h.crossings_ne_none c))
      (fun z hz => by cases hz)
      fun f g z w hz hw e => by subst hz hw; exact kinkPoint_injective m e
  | two m =>
    exact nonempty_renamed_of_isPrescribed hL hM h h'
      (fun _ _ _ hj _ => (false_of_arc_inside h hj).elim)
      (fun _ _ _ hj _ => (false_of_arc_inside h' hj).elim)
      (.inr ⟨rfl, rfl, le_rfl⟩) (fun _ _ _ c _ hc => absurd hc (h.crossings_ne_none c))
      (fun z hz => by cases hz)
      fun f g z w hz hw e =>
        m.freeCircle_injective (hz.symm.trans ((markedCircle_eq_of_pointMark_eq _ e).trans hw))
  | three m =>
    refine nonempty_renamed_of_isPrescribed hL hM h.1 h'.1
      (fun _ _ _ hj _ => (false_of_arc_inside h.1 hj).elim)
      (fun _ _ _ hj _ => (false_of_arc_inside h'.1 hj).elim)
      (.inl rfl) (fun C σ hσ c i _ => ?_) (fun z hz f => ?_)
      fun f g z w hz hw e => by subst hz hw; exact Fin.cast_injective _ (Sum.inr.inj e)
    · exact hσ.slotVariable_of_follows (τ := id) Function.surjective_id h.2 h'.2
        h.1.2.2.2.2.1 h'.1.2.2.2.2.1 h'.1.2.2.2.2.2.2.1 (c, i)
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz
      exact owner_inl_ne_inr y f
  | mirrorThree m =>
    refine nonempty_renamed_of_isPrescribed hL hM h.1 h'.1
      (fun _ _ _ hj _ => (false_of_arc_inside h.1 hj).elim)
      (fun _ _ _ hj _ => (false_of_arc_inside h'.1 hj).elim)
      (.inl rfl) (fun C σ hσ c i _ => ?_) (fun z hz f => ?_)
      fun f g z w hz hw e => by subst hz hw; exact Fin.cast_injective _ (Sum.inr.inj e)
    · exact hσ.slotVariable_of_follows (Equiv.surjective _) h.2 h'.2
        h.1.2.2.2.2.1 h'.1.2.2.2.2.1 h'.1.2.2.2.2.2.2.1 (c, i)
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz
      exact owner_inl_ne_inr y f

/-- Least replacements of one birth are renamings of each other. -/
theorem IsLeast.nonempty_renamed_birth {E : LinkDiagram} {L M : DiagramMatching E E.addCircle}
    (hL : L.IsLeast) (hM : M.IsLeast) (h : IsBirth E L) (h' : IsBirth E M) :
    Nonempty (L.Renamed M) := by
  have key : ∀ {N : DiagramMatching E E.addCircle}, IsBirth E N → ∀ j m l,
      N.arcs.symm j = none → N.marking'.arcs.get j = (X m, X l) →
        N.marks.symm m = none ∧ N.marks.symm l = none := by
    intro N hN j m l hj e
    obtain ⟨-, -, -, -, -, h₆, -, h₈, -, h₁₀⟩ := hN
    let z : (Fin E.addCircle.numCrossings × Fin 4) ⊕ Fin E.addCircle.numFreeCircles :=
      .inr (Fin.last E.numFreeCircles)
    let x := N.marking'.firstMark N.circleMarks_pos' (.inr (Fin.last E.numFreeCircles))
    have hxz : N.marking'.MarkLiesOn x z := (N.marking'.markLiesOn_iff x z).2
      (N.marking'.toMark_firstMark N.circleMarks_pos' _)
    have hx : N.marks.symm x = none := (h₆ x).2 ⟨z, List.mem_singleton_self _, hxz⟩
    obtain ⟨i, hi⟩ := N.marking'.exists_get_eq_arcOfMark (m := x) trivial
    have hn : N.marking'.neighbour x = x := h₈ z (List.mem_singleton_self _) _ _
      ((N.marking'.markLiesOn_iff _ z).2 rfl) hxz
    have hi' : N.arcs.symm i = none := by
      by_contra hne
      obtain ⟨i₀, hi₀⟩ := Option.ne_none_iff_exists'.1 hne
      obtain ⟨_, m', b, l', -, hb, -, e'⟩ := N.arc_eq i₀ i ((PEquiv.eq_some_iff _).1 hi₀)
      obtain rfl : l' = x := X_injective (congrArg Prod.snd (e'.symm.trans hi))
      rw [(PEquiv.eq_some_iff _).2 hb] at hx
      cases hx
    obtain rfl : j = i := by
      have := Fintype.card_le_one_iff.1 ((Nat.card_eq_fintype_card.symm.trans h₁₀).le)
        ⟨j, hj⟩ ⟨i, hi'⟩
      exact congrArg Subtype.val this
    obtain rfl : l = x := X_injective (congrArg Prod.snd (e.symm.trans hi))
    obtain rfl : m = N.marking'.neighbour x :=
      X_injective (congrArg Prod.fst (e.symm.trans hi))
    exact ⟨hn.symm ▸ hx, hx⟩
  exact nonempty_renamed_of_isPrescribed hL hM h h' (key h) (key h') (.inl rfl)
    (fun _ _ _ c _ hc => absurd hc (h.crossings_ne_none c)) (fun z hz => by cases hz)
    fun f g z w hz hw e => by subst hz hw; exact Fin.castSucc_injective _ (Sum.inr.inj e)

end DiagramMatching

end Canon.LinkHomology.KhovanovRozansky

end
