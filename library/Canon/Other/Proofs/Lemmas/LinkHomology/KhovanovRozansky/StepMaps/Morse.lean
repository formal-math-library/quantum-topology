import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.ExtraNames
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.NamedReplacement

/-!
# Replacements of births and saddles

With a mark next to each end of the band, a saddle exchanges the heads of the two arcs at the ends
of its band and changes nothing else; a birth adds one loop with one mark.

## Main results

* `exists_isBirth`, `exists_isMadeBy_death`, `exists_isSaddle_of_exchange`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

/-- The birth of a circle has a replacement. -/
theorem exists_isBirth (D : LinkDiagram) :
    ∃ L : DiagramMatching D D.addCircle, DiagramMatching.IsBirth D L := by
  let N := plainNames D
  let N' := plainNames D.addCircle
  let g : PlainName D ⊕ Empty → PlainName D.addCircle ⊕ Empty :=
    Sum.map (Sum.map id fun i => (i.castSucc : Fin (D.numFreeCircles + 1))) id
  have hg : Function.Injective g :=
    (Function.injective_id.sumMap (Fin.castSucc_injective _)).sumMap Function.injective_id
  let F : (PlainName D ⊕ Empty) ≃. (PlainName D.addCircle ⊕ Empty) :=
    pequivOfRelation (fun a b => g a = b) (fun h h' => h.symm.trans h') fun h h' =>
      hg (h.trans h'.symm)
  have hF : ∀ a b, b ∈ F a ↔ g a = b := fun _ _ => mem_pequivOfRelation _ _
  let R : NamedReplacement D D.addCircle (PlainName D ⊕ Empty) (PlainName D.addCircle ⊕ Empty) :=
    { names := N
      names' := N'
      common := F
      crossings := PEquiv.refl _
      isPositive_eq := fun c c' h => by
        obtain rfl : c = c' := Option.some.inj h
        rfl
      slot_eq := fun c c' h k => by
        obtain rfl : c = c' := Option.some.inj h
        rw [hF, plainNames_slotName, plainNames_slotName]
        rfl }
  have hiff : ∀ a b, N.IsArc a b → N'.IsArc (g a) (g b) := fun a b h => by
    rcases plainNames_isArc.1 h with ⟨y, hy, rfl, rfl⟩ | ⟨f, rfl, rfl⟩
    · exact plainNames_isArc.2 (.inl ⟨y, hy, rfl, rfl⟩)
    · exact plainNames_isArc.2 (.inr ⟨_, rfl, rfl⟩)
  let last : PlainName D.addCircle ⊕ Empty := .inl (.inr (Fin.last D.numFreeCircles))
  have hlast : ∀ a', F.symm a' = none ↔ a' = last := fun a' => by
    rw [Option.eq_none_iff_forall_not_mem]
    constructor
    · intro h
      rcases a' with (y | f) | e
      · exact absurd ((PEquiv.mem_iff_mem _).2 ((hF (.inl (.inl y)) _).2 rfl)) (h _)
      · induction f using Fin.lastCases with
        | last => rfl
        | cast f => exact absurd ((PEquiv.mem_iff_mem _).2 ((hF (.inl (.inr f)) _).2 rfl)) (h _)
      · exact e.elim
    · rintro rfl a ha
      have h := (hF _ _).1 ((PEquiv.mem_iff_mem _).1 ha)
      rcases a with (y | f) | e
      · exact absurd (Sum.inl.inj h) Sum.inl_ne_inr
      · exact absurd (Sum.inr.inj (Sum.inl.inj h)) (Fin.castSucc_lt_last f).ne
      · exact e.elim
  have hinner : ∀ a b, ¬ R.IsInnerArc a b := fun a b h =>
    h.2 _ _ ((hF _ _).2 rfl) ((hF _ _).2 rfl) (hiff a b h.1)
  have hinner' : ∀ a b, R.symm.IsInnerArc a b ↔ a = last ∧ b = last := by
    intro a b
    constructor
    · rintro ⟨hab, hno⟩
      by_contra h
      rcases plainNames_isArc.1 hab with ⟨y, hy, rfl, rfl⟩ | ⟨f, rfl, rfl⟩
      · exact hno _ _ ((PEquiv.mem_iff_mem _).2 ((hF (.inl (.inl (D.edge y))) _).2 rfl))
          ((PEquiv.mem_iff_mem _).2 ((hF (.inl (.inl y)) _).2 rfl))
          (plainNames_isArc.2 (.inl ⟨y, hy, rfl, rfl⟩))
      · induction f using Fin.lastCases with
        | last => exact h ⟨rfl, rfl⟩
        | cast f =>
          exact hno _ _ ((PEquiv.mem_iff_mem _).2 ((hF (.inl (.inr f)) _).2 rfl))
            ((PEquiv.mem_iff_mem _).2 ((hF (.inl (.inr f)) _).2 rfl))
            (plainNames_isArc.2 (.inr ⟨f, rfl, rfl⟩))
    · rintro ⟨rfl, rfl⟩
      refine ⟨plainNames_isArc.2 (.inr ⟨_, rfl, rfl⟩), fun a' b' ha _ _ => ?_⟩
      have h : F.symm last = none := (hlast _).2 rfl
      rw [show R.symm.common last = none from h] at ha
      cases ha
  have howner : ∀ {a}, N'.owner a = .inr (Fin.last D.numFreeCircles : Fin (D.numFreeCircles + 1)) →
      a = last := fun {a} ha => by
    rcases a with (y | f) | e
    · change markAt D.addCircle y = _ at ha
      unfold markAt at ha
      split at ha <;> cases ha
    · obtain rfl : f = Fin.last D.numFreeCircles := Sum.inr.inj ha
      rfl
    · exact e.elim
  refine ⟨R.toLocal, R.isPrescribed (fun c c' => ?_) ?_ ?_ ?_ (fun a => ?_) ?_
    (fun z hz => absurd hz List.not_mem_nil) ?_
    ⟨∅, rfl, fun a b => ⟨fun h => absurd h (Finset.notMem_empty _),
      fun h => absurd h (hinner a b)⟩⟩
    ⟨{(last, last)}, rfl, fun a b => by rw [hinner', Finset.mem_singleton, Prod.mk.injEq]⟩⟩
  · exact ⟨fun h => ⟨Finset.notMem_empty _, Option.some.inj h⟩, fun h => congrArg some h.2⟩
  · intro i a a' ha h
    obtain rfl := (hF _ _).1 h
    refine ⟨_, rfl, ?_⟩
    rcases a with (y | f) | e
    · change markAt D y = _ at ha
      unfold markAt at ha
      split at ha <;> cases ha
    · obtain rfl : f = i := Sum.inr.inj ha
      rfl
    · exact e.elim
  · exact R.hasDistinctBoundary (fun y y' h => by cases h)
      (fun y a b h => by cases h) fun a b c h => absurd h (hinner a b)
  · refine R.symm.hasDistinctBoundary (fun y y' h => by cases h) (fun y a b h => by cases h)
      fun a b c h _ => ?_
    rw [((hinner' a b).1 h).1]
    exact (hlast _).2 rfl
  · refine iff_of_false ?_ (by simp)
    intro h
    have := (hF a (g a)).2 rfl
    rw [show F a = none from h] at this
    cases this
  · intro a
    refine (hlast a).trans ⟨?_, ?_⟩
    · rintro rfl
      exact ⟨_, List.mem_singleton_self _, rfl⟩
    · rintro ⟨z, hz, ha⟩
      obtain rfl := List.mem_singleton.1 hz
      exact howner ha
  · intro z hz a b ha hb
    obtain rfl := List.mem_singleton.1 hz
    exact (howner ha).trans (howner hb).symm

/-- The death of a circle has a replacement. -/
theorem exists_isMadeBy_death (D : LinkDiagram) :
    ∃ L : DiagramMatching D.addCircle D, L.IsMadeBy (.death D) :=
  have ⟨L, hL⟩ := exists_isBirth D
  ⟨L.symm, hL⟩

/-- Two arcs inside before and two after have the same four ends and exchange their heads: before,
they run from `x 3` to `x 0` and from `x 1` to `x 2`, after from `y 1` to `y 0` and from `y 3` to
`y 2`, where `y` follows `x`. -/
def DiagramMatching.HasExchangedArcs {D D' : LinkDiagram} (L : DiagramMatching D D') : Prop :=
  ∃ (j₁ j₂ : Fin L.marking.arcs.length) (j₁' j₂' : Fin L.marking'.arcs.length)
    (x : Fin 4 → L.marking.InternalMark) (y : Fin 4 → L.marking'.InternalMark),
    Function.Injective x ∧ L.arcs j₁ = none ∧ L.arcs j₂ = none ∧ L.arcs.symm j₁' = none ∧
      L.arcs.symm j₂' = none ∧ (∀ i, y i ∈ L.marks (x i)) ∧
      L.marking.arcs.get j₁ = (MvPolynomial.X (x 0), MvPolynomial.X (x 3)) ∧
      L.marking.arcs.get j₂ = (MvPolynomial.X (x 2), MvPolynomial.X (x 1)) ∧
      L.marking'.arcs.get j₁' = (MvPolynomial.X (y 0), MvPolynomial.X (y 1)) ∧
      L.marking'.arcs.get j₂' = (MvPolynomial.X (y 2), MvPolynomial.X (y 3))

variable {D : LinkDiagram}

/-- Names for a saddle, the heads of two arcs being exchanged, give a replacement. -/
theorem exists_isSaddle_of_exchange {K K' : Type*} (b : D.SaddleBand) (N : MarkNames D K)
    (N' : MarkNames (D.saddle b) K') (F : K ≃ K')
    (hslot : ∀ y : Fin D.numCrossings × Fin 4, F (N.slotName y) = N'.slotName y)
    (a₁ b₁ a₂ b₂ : K) (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂) (h₁₂ : a₁ ≠ b₂) (h₂₁ : a₂ ≠ b₁)
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂)
    (hold₁ : N.IsArc a₁ b₁) (hold₂ : N.IsArc a₂ b₂)
    (hnew₁ : N'.IsArc (F a₁) (F b₂)) (hnew₂ : N'.IsArc (F a₂) (F b₁))
    (hfwd : ∀ a c, N.IsArc a c →
      (a, c) = (a₁, b₁) ∨ (a, c) = (a₂, b₂) ∨ N'.IsArc (F a) (F c))
    (hbwd : ∀ a c, N'.IsArc (F a) (F c) →
      (a, c) = (a₁, b₂) ∨ (a, c) = (a₂, b₁) ∨ N.IsArc a c)
    (hpoint : ∀ i a, N.owner a = .inr i →
      N'.owner (F a) = pointMark (D.saddle b) (b.point (.inr i)) ∨
        (b.ends.1 = .inr i ∧ N'.owner (F a) = pointMark (D.saddle b) b.newEnds.2))
    (hend₁ : N.owner a₁ = pointMark D b.ends.1) (hend₂ : N.owner a₂ = pointMark D b.ends.2)
    (hnewEnd₁ : N'.owner (F a₂) = pointMark (D.saddle b) b.newEnds.1)
    (hnewEnd₂ : N'.owner (F a₁) = pointMark (D.saddle b) b.newEnds.2) :
    ∃ L : DiagramMatching D (D.saddle b), L.IsSaddle b ∧ L.HasExchangedArcs := by
  classical
  let R : NamedReplacement D (D.saddle b) K K' :=
    { names := N
      names' := N'
      common := F.toPEquiv
      crossings := PEquiv.refl _
      isPositive_eq := fun c c' h => by
        obtain rfl : c = c' := Option.some.inj h
        rfl
      slot_eq := fun c c' h k => by
        obtain rfl : c = c' := Option.some.inj h
        exact congrArg some (hslot _) }
  have hinner : ∀ a c, R.IsInnerArc a c ↔ (a, c) = (a₁, b₁) ∨ (a, c) = (a₂, b₂) := by
    intro a c
    constructor
    · rintro ⟨h, hno⟩
      rcases hfwd a c h with h | h | h
      exacts [.inl h, .inr h, absurd h (hno _ _ rfl rfl)]
    · rintro (h | h) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      · refine ⟨hold₁, fun a' c' ha' hc' h' => ?_⟩
        obtain rfl := Option.some.inj ha'
        obtain rfl := Option.some.inj hc'
        exact hb (F.injective (N'.isArc_right_unique h' hnew₁))
      · refine ⟨hold₂, fun a' c' ha' hc' h' => ?_⟩
        obtain rfl := Option.some.inj ha'
        obtain rfl := Option.some.inj hc'
        exact hb (F.injective (N'.isArc_right_unique h' hnew₂)).symm
  have hsymm : ∀ a, F.toPEquiv.symm (F a) = some a := fun a =>
    (PEquiv.eq_some_iff _).2 rfl
  have hinner' : ∀ a c, R.symm.IsInnerArc (F a) (F c) ↔ (a, c) = (a₁, b₂) ∨ (a, c) = (a₂, b₁) := by
    intro a c
    constructor
    · rintro ⟨h, hno⟩
      rcases hbwd a c h with h | h | h
      exacts [.inl h, .inr h, absurd h (hno _ _ (hsymm a) (hsymm c))]
    · rintro (h | h) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      · refine ⟨hnew₁, fun a' c' ha' hc' h' => ?_⟩
        obtain rfl := Option.some.inj (ha'.symm.trans (hsymm _))
        obtain rfl := Option.some.inj (hc'.symm.trans (hsymm _))
        exact hb.symm (N.isArc_right_unique h' hold₁)
      · refine ⟨hnew₂, fun a' c' ha' hc' h' => ?_⟩
        obtain rfl := Option.some.inj (ha'.symm.trans (hsymm _))
        obtain rfl := Option.some.inj (hc'.symm.trans (hsymm _))
        exact hb (N.isArc_right_unique h' hold₂)
  have hbound : R.toLocal.HasDistinctBoundary := by
    refine R.hasDistinctBoundary (fun y y' h => by cases h) (fun y a c h => by cases h)
      fun a c d h h' => absurd (show False from ?_) id
    rcases (hinner a c).1 h with h | h <;> rcases (hinner d a).1 h' with h' | h' <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;> obtain ⟨rfl, he⟩ := Prod.mk.inj h'
    exacts [h₁ he, h₁₂ he, h₂₁ he, h₂ he]
  have hbound' : R.symm.toLocal.HasDistinctBoundary := by
    refine R.symm.hasDistinctBoundary (fun y y' h => by cases h) (fun y a c h => by cases h)
      fun a c d h h' => absurd (show False from ?_) id
    obtain ⟨a, rfl⟩ := F.surjective a
    obtain ⟨c, rfl⟩ := F.surjective c
    obtain ⟨d, rfl⟩ := F.surjective d
    rcases (hinner' a c).1 h with h | h <;> rcases (hinner' d a).1 h' with h' | h' <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;> obtain ⟨rfl, he⟩ := Prod.mk.inj h'
    exacts [h₁₂ he, h₁ he, h₂ he, h₂₁ he]
  have hnone : ∀ a', R.common.symm a' = none ↔ False := fun a' => by
    obtain ⟨a, rfl⟩ := F.surjective a'
    exact iff_false_intro (by show ¬ F.toPEquiv.symm (F a) = none; rw [hsymm]; simp)
  have hexch : R.toLocal.HasExchangedArcs := by
    obtain ⟨j₁, hj₁, e₁⟩ := R.exists_index ((hinner _ _).2 (.inl rfl))
    obtain ⟨j₂, hj₂, e₂⟩ := R.exists_index ((hinner _ _).2 (.inr rfl))
    have harcs : R.toLocal.symm.arcs = R.symm.toLocal.arcs :=
      eq_of_heq (congr_arg_heq DiagramMatching.arcs R.toLocal_symm)
    obtain ⟨j₁', hj₁', e₁'⟩ := R.symm.exists_index ((hinner' _ _).2 (.inl rfl))
    obtain ⟨j₂', hj₂', e₂'⟩ := R.symm.exists_index ((hinner' _ _).2 (.inr rfl))
    replace hj₁' : R.toLocal.arcs.symm j₁' = none := (congrArg (· j₁') harcs).trans hj₁'
    replace hj₂' : R.toLocal.arcs.symm j₂' = none := (congrArg (· j₂') harcs).trans hj₂'
    refine ⟨j₁, j₂, j₁', j₂', fun i => N.markEquiv (![a₁, b₂, a₂, b₁] i),
      fun i => N'.markEquiv (F (![a₁, b₂, a₂, b₁] i)), N.markEquiv.injective.comp ?_, hj₁, hj₂,
      hj₁', hj₂', fun i => R.markMap_markEquiv.2 rfl, e₁, e₂, e₁', e₂'⟩
    intro i k h
    fin_cases i <;> fin_cases k <;>
      simp [h₁, h₂, h₁₂, h₂₁, ha, hb, h₁.symm, h₂.symm, h₁₂.symm, h₂₁.symm, ha.symm, hb.symm] at h ⊢
  refine ⟨R.toLocal, ⟨R.isPrescribed (fun c c' => ?_) ?_ hbound hbound'
    (fun a => iff_of_false (fun h => by cases h) (by simp))
    (fun a => (hnone a).trans (iff_of_false id (by simp)))
    (fun z hz => absurd hz List.not_mem_nil) (fun z hz => absurd hz List.not_mem_nil)
    ⟨{(a₁, b₁), (a₂, b₂)}, Finset.card_pair (by simp [ha]), fun a c => ?_⟩
    ⟨{(F a₁, F b₂), (F a₂, F b₁)}, Finset.card_pair (by simp [ha]), fun a c => ?_⟩,
    R.hasInnerArcsAt ((hinner _ _).2 (.inl rfl)) ((hinner _ _).2 (.inr rfl)) ha hend₁ hend₂, ?_⟩,
    hexch⟩
  · exact ⟨fun h => ⟨Finset.notMem_empty _, Option.some.inj h⟩, fun h => congrArg some h.2⟩
  · intro i a a' hia h
    obtain rfl := Option.some.inj h
    rcases hpoint i a hia with h | ⟨he, h⟩
    exacts [⟨_, .inl rfl, h⟩, ⟨_, .inr ⟨he, rfl⟩, h⟩]
  · rw [hinner]
    simp
  · obtain ⟨a, rfl⟩ := F.surjective a
    obtain ⟨c, rfl⟩ := F.surjective c
    rw [hinner']
    simp
  · rw [R.toLocal_symm]
    exact R.symm.hasInnerArcsAt ((hinner' _ _).2 (.inr rfl)) ((hinner' _ _).2 (.inl rfl))
      (F.injective.ne ha.symm) hnewEnd₁ hnewEnd₂

end Canon.LinkHomology.KhovanovRozansky
