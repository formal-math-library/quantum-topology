/-
Curls in the word of a tangle diagram do not change the tangle without framing.
-/
import Canon.Lemmas.Tangle.Ribbon.StackingTangles
import Canon.Lemmas.Tangle.Ribbon.WordTops
import Mathlib.Order.CountableDenseLinearOrder

/-!
# Curls in the word of a tangle

A tangle in general position with respect to the height reads as a word of crossings, cups and caps.
Words that give the same morphism of the ribbon category are words of isotopic framed tangles. Here
the framings are forgotten: two such words, and two words that differ by curls, are read from
isotopic tangles.

## Main definitions

* `RefinedNotions.TangleDiagrams.IsWordOf`: a word is read from a diagram of a tangle.

## Main results

* `RefinedNotions.TangleDiagrams.exists_isWordIn_twistSlabs`: curls at any place of a word are read
  with one more mark.
* `RefinedNotions.TangleDiagrams.IsWordOf.of_ofWord_eq`: words with the same morphism.
* `RefinedNotions.TangleDiagrams.isWordOf_twistSlabs_iff`: words that differ by curls.
-/

open Set CategoryTheory Autonomous.WordCat TangleB

namespace RefinedNotions.TangleDiagrams

variable {a c : ℕ}

/-! ### Curls are read with a mark -/

/-- The level of a word between two of its letters: a point of the tangle with the direction of a
given letter, and the words on its left and on its right. -/
theorem exists_of_isStrandWord {T : TangleB a c} {x₀ x₁ z : ℝ} {L R : List Bool} {s : Bool}
    (h : T.IsStrandWord x₀ x₁ z (L ++ s :: R)) : ∃ j ∈ T.levelJets x₀ x₁ z,
      s = decide (j.2.2.2 < 0) ∧ T.IsStrandWord x₀ j.1.1 z L ∧ T.IsStrandWord j.1.1 x₁ z R := by
  obtain ⟨js, hjs, hpw, hreg, e⟩ := h
  obtain ⟨js₁, js', rfl, rfl, e'⟩ := List.map_eq_append_iff.1 e.symm
  obtain ⟨j, js₂, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 e'
  rw [List.pairwise_append, List.pairwise_cons] at hpw
  obtain ⟨h₁, ⟨hj₂, h₂⟩, h₁₂⟩ := hpw
  have hj := (hjs j).1 (by simp)
  refine ⟨j, hj, rfl, ⟨js₁, fun i => ⟨fun hi => ?_, fun hi => ?_⟩, h₁, fun i hi =>
    hreg i (by simp [hi]), rfl⟩, ⟨js₂, fun i => ⟨fun hi => ?_, fun hi => ?_⟩, h₂, fun i hi =>
    hreg i (by simp [hi]), rfl⟩⟩
  · obtain ⟨hi₁, hi₂, hi₃, -⟩ := (hjs i).1 (by simp [hi])
    exact ⟨hi₁, hi₂, hi₃, h₁₂ i hi j List.mem_cons_self⟩
  · obtain hi' | hi' := List.mem_append.1 ((hjs i).2 ⟨hi.1, hi.2.1, hi.2.2.1,
      hi.2.2.2.trans hj.2.2.2⟩)
    · exact hi'
    · obtain rfl | hi' := List.mem_cons.1 hi'
      · exact absurd hi.2.2.2 (lt_irrefl _)
      · exact absurd hi.2.2.2 (hj₂ i hi').not_gt
  · obtain ⟨hi₁, hi₂, -, hi₃⟩ := (hjs i).1 (by simp [hi])
    exact ⟨hi₁, hi₂, hj₂ i hi, hi₃⟩
  · obtain hi' | hi' := List.mem_append.1 ((hjs i).2 ⟨hi.1, hi.2.1, hj.2.2.1.trans hi.2.2.1,
      hi.2.2.2⟩)
    · exact absurd hi.2.2.1 (h₁₂ i hi' j List.mem_cons_self).not_gt
    · obtain rfl | hi' := List.mem_cons.1 hi'
      · exact absurd hi.2.2.1 (lt_irrefl _)
      · exact hi'

/-- A window that reads as two words one after the other is cut between them. -/
theorem exists_cut {T : TangleB a c} {x₀ x₁ p q : ℝ} (hpq : p < q)
    {W₁ W₂ : List (Slab RibbonCat.sig)} (h : T.IsWordIn x₀ x₁ p q [] (W₁ ++ W₂)) :
    ∃ ζ, p < ζ ∧ ζ < q ∧ (∃ l, T.IsLevelWord x₀ x₁ ζ l) ∧ T.IsWordIn x₀ x₁ p ζ [] W₁ ∧
      T.IsWordIn x₀ x₁ ζ q [] W₂ := by
  obtain ⟨zs, ws, hs, hb, hf, e, hr⟩ := h
  -- every item is one slab
  have hws : ws = (W₁ ++ W₂).map fun s => [s] := by
    rw [e]
    clear e hr hb hs
    induction hf with
    | nil => rfl
    | cons hi _ ih =>
      obtain ⟨s, -, rfl⟩ := isItemAt_nil_iff.1 hi
      rw [List.flatten_cons, List.map_append, ← ih]
      rfl
  rw [hws, List.map_append] at hf
  obtain ⟨zs₁, zs₂, rfl, hf₁, hf₂⟩ : ∃ zs₁ zs₂, zs = zs₁ ++ zs₂ ∧
      List.Forall₂ (T.IsItemAt x₀ x₁ []) zs₁ (W₁.map fun s => [s]) ∧
      List.Forall₂ (T.IsItemAt x₀ x₁ []) zs₂ (W₂.map fun s => [s]) := by
    refine ⟨zs.take W₁.length, zs.drop W₁.length, (List.take_append_drop _ _).symm, ?_, ?_⟩
    · have := List.forall₂_take W₁.length hf
      rwa [List.take_left' (by simp)] at this
    · have := List.forall₂_drop W₁.length hf
      rwa [List.drop_left' (by simp)] at this
  have hflat (W : List (Slab RibbonCat.sig)) : W = (W.map fun s => [s]).flatten := by
    induction W with
    | nil => rfl
    | cons s W ih => rw [List.map_cons, List.flatten_cons, ← ih]; rfl
  rw [List.pairwise_append] at hs
  obtain ⟨ζ, h₁, h₂⟩ := Order.exists_between_finsets (insert p zs₁.toFinset)
    (insert q zs₂.toFinset) fun x hx y hy => by
      rw [Finset.mem_insert, List.mem_toFinset] at hx hy
      obtain rfl | hx := hx
      · obtain rfl | hy := hy
        · exact hpq
        · exact (hb y (List.mem_append_right _ hy)).1
      · obtain rfl | hy := hy
        · exact (hb x (List.mem_append_left _ hx)).2
        · exact hs.2.2 x hx y hy
  have h₁' : ∀ z ∈ zs₁, z < ζ := fun z hz => h₁ z (by simp [hz])
  have h₂' : ∀ z ∈ zs₂, ζ < z := fun z hz => h₂ z (by simp [hz])
  have hp : p < ζ := h₁ p (by simp)
  have hq : ζ < q := h₂ q (by simp)
  refine ⟨ζ, hp, hq, (hr ζ ⟨hp.le, hq.le⟩ fun hz => ?_).1, ⟨zs₁, _, hs.1, fun z hz =>
    ⟨(hb z (List.mem_append_left _ hz)).1, h₁' z hz⟩, hf₁, hflat _, fun z hz hn =>
    hr z ⟨hz.1, hz.2.trans hq.le⟩ fun hz' => ?_⟩, ⟨zs₂, _, hs.2.1, fun z hz =>
    ⟨h₂' z hz, (hb z (List.mem_append_right _ hz)).2⟩, hf₂, hflat _, fun z hz hn =>
    hr z ⟨hp.le.trans hz.1, hz.2⟩ fun hz' => ?_⟩⟩
  · obtain hz | hz := List.mem_append.1 hz
    · exact lt_irrefl _ (h₁' ζ hz)
    · exact lt_irrefl _ (h₂' ζ hz)
  · exact (List.mem_append.1 hz').elim hn fun h => hz.2.not_gt (h₂' z h)
  · exact (List.mem_append.1 hz').elim (fun h => hz.1.not_gt (h₁' z h)) hn

/-- **Curls are read with a mark.** If the diagram of a tangle reads as `W₁` and then `W₂`, then
with a mark between them it reads as `W₁`, then curls on a given strand, and then `W₂`. -/
theorem exists_isWordIn_twistSlabs {T : TangleB a c} {W₁ W₂ : List (Slab RibbonCat.sig)}
    (h : T.IsMorseWord (W₁ ++ W₂)) {L R : List Bool} {s : Bool}
    (hp : IsPath T.botWord W₁ (L ++ s :: R)) (n : ℤ) :
    ∃ m : Mark a c, m.param ∈ familyDomain (a := a) (c := c) m.comp ∧
      T.IsWordIn 0 T.width 0 T.height [m] (W₁ ++ (twistSlabs n s L R ++ W₂)) := by
  obtain ⟨ζ, h0, hζ, ⟨l, hl⟩, h₁, h₂⟩ := exists_cut T.height_pos h
  obtain rfl : L ++ s :: R = l := RibbonCat.isPath_tgt_unique hp
    (h₁.isPath h0.le le_rfl hζ.le h.isLevelWord_botWord hl)
  obtain ⟨j, hj, rfl, hL, hR⟩ := exists_of_isStrandWord hl.2
  obtain ⟨κ, t, ht, rfl⟩ := T.mem_jets_iff_comp.1 hj.1
  have ht : t ∈ familyDomain (a := a) (c := c) κ := by
    rcases κ with i | i
    · exact ht
    · exact mem_univ t
  refine ⟨⟨κ, t, n⟩, ht, ?_⟩
  obtain ⟨ws, hws⟩ := hl.exists_isMarkAt (m := ⟨κ, t, n⟩) ht hj.2.1 hj.2.2.1 hj.2.2.2
  obtain rfl : ζ = (⟨κ, t, n⟩ : Mark a c).height T := hj.2.1.symm
  obtain rfl : ws = twistSlabs n _ L R := by
    obtain ⟨-, -, -, -, -, -, -, L', R', hL', hR', rfl⟩ := hws
    rw [hL.unique hL', hR.unique hR']
  exact h₁.insert_mark h0 hζ h₂ hws

/-! ### Words and tangles without framings -/

/-- The word `W` from the sign word `v` to the sign word `w` is read from a diagram of the tangle
`T`: some tangle that is isotopic to `T` with free ends and is vertical near its end points has
these sign words on its two faces and a diagram that reads as `W`. -/
def IsWordOf (v w : List Bool) (W : List (Slab RibbonCat.sig)) (T : TangleB a c) : Prop :=
  ∃ S : TangleB a c, T.FreeEndIsotopic S ∧ S.HasVerticalEnds ∧ S.botWord = v ∧ S.topWord = w ∧
    S.IsMorseWord W

/-- A tangle that reads as a word, with or without marks, has a framing with the class of the
word. -/
theorem exists_isClassOf {S : TangleB a c} (hv : S.HasVerticalEnds) {M : List (Mark a c)}
    {W W₀ : List (Slab RibbonCat.sig)} (hM : M.Nodup)
    (hd : ∀ m ∈ M, m.param ∈ familyDomain (a := a) (c := c) m.comp)
    (hW : S.IsWordIn 0 S.width 0 S.height M W) (hW₀ : S.IsMorseWord W₀) {v w : List Bool}
    (hb : S.botWord = v) (ht : S.topWord = w) (hp : IsPath v W w) : ∃ S₁ : FramedTangleB a c,
      S₁.toTangleB = S ∧ (FramedHom.stacking.wordClass W hp).IsClassOf S₁ := by
  have himm : S.IsProjImmersed := fun j hj => hW₀.proj_ne_zero hj
  obtain ⟨harc, hcircle⟩ := (isProjImmersed_iff _).1 himm
  obtain ⟨ρ, hρ, hρ', -, hMρ⟩ := exists_markRadius S hd
    (fun m hm => (hW.exists_isMarkAt hm (Mark.height_mem_Icc (hd m hm))).choose_spec.2.1) one_pos
  have hboard := boardNumber_of_isProjImmersed himm
  obtain ⟨S₁, rfl, hi, hj⟩ : ∃ S₁ : FramedTangleB a c, S₁.toTangleB = S ∧
      (∀ i, S₁.framingNumber i = boardNumber S (Sum.inl i) + markSum M (Sum.inl i)) ∧
      ∀ j, S₁.selfLinking j = boardNumber S (Sum.inr j) + markSum M (Sum.inr j) := by
    refine ⟨FramedTangleB.markFrame S harc hcircle M hρ hρ' hMρ,
      FramedTangleB.markFrame_toTangle _ _ _ _ _ _ _, fun i => ?_, fun j => ?_⟩
    · rw [FramedTangleB.framingNumber_markFrame, hboard]
      rfl
    · rw [FramedTangleB.selfLinking_markFrame, hboard]
      rfl
  subst hb ht
  exact ⟨S₁, rfl, FramedHom.stacking.isClassOf_wordClass hv hM hd hW hi hj hp⟩

/-- A tangle that reads as a word with marks is isotopic to tangles that read, without marks, as any
word with the same morphism of the ribbon category. -/
theorem exists_isMorseWord_of_ofWord_eq {S : TangleB a c} (hv : S.HasVerticalEnds)
    {M : List (Mark a c)} {W W' W₀ : List (Slab RibbonCat.sig)} (hM : M.Nodup)
    (hd : ∀ m ∈ M, m.param ∈ familyDomain (a := a) (c := c) m.comp)
    (hW : S.IsWordIn 0 S.width 0 S.height M W) (hW₀ : S.IsMorseWord W₀) {v w : List Bool}
    (hb : S.botWord = v) (ht : S.topWord = w) (hp : IsPath v W w) (hp' : IsPath v W' w)
    (e : RibbonCat.ofWord W hp = RibbonCat.ofWord W' hp') : IsWordOf v w W' S := by
  obtain ⟨S₁, rfl, h₁⟩ := exists_isClassOf hv hM hd hW hW₀ hb ht hp
  obtain ⟨a', c', T', hbb, hv', ⟨hb', ht'⟩, hW'⟩ := exists_isMorseWord_of_isPath W' hp'
  have h₂ := FramedHom.stacking.isClassOf_wordClass_of_botWord_eq W' T' hbb hv' hW' hp' hb'
  rw [← FramedHom.stacking.real_ofWord, ← e, FramedHom.stacking.real_ofWord] at h₂
  obtain ⟨rfl, rfl⟩ := h₁.components h₂
  exact ⟨T'.toTangleB, (h₁.freeEndIsotopic h₂).toTangleB, hv', hb', ht', hW'⟩

namespace IsWordOf

variable {T : TangleB a c} {v w : List Bool} {W W' W₁ W₂ : List (Slab RibbonCat.sig)}

/-- The word of a tangle is a path between the sign words of its faces. -/
theorem isPath (h : IsWordOf v w W T) : IsPath v W w := by
  obtain ⟨S, -, -, rfl, rfl, hW⟩ := h
  exact hW.isPath

/-- An isotopic tangle has the same words. -/
theorem of_freeEndIsotopic {T' : TangleB a c} (h : IsWordOf v w W T) (i : T.FreeEndIsotopic T') :
    IsWordOf v w W T' := by
  obtain ⟨S, hS, h⟩ := h
  exact ⟨S, i.symm.trans hS, h⟩

/-- **Words with the same morphism** of the ribbon category are read from the same tangles. -/
theorem of_ofWord_eq (h : IsWordOf v w W T) (hp' : IsPath v W' w)
    (e : RibbonCat.ofWord W h.isPath = RibbonCat.ofWord W' hp') : IsWordOf v w W' T := by
  obtain ⟨S, hS, hv, hb, ht, hW⟩ := id h
  exact (exists_isMorseWord_of_ofWord_eq hv List.nodup_nil (by simp) hW hW hb ht h.isPath hp'
    e).of_freeEndIsotopic hS.symm

/-- Curls may be put into the word of a tangle. -/
theorem twistSlabs (h : IsWordOf v w (W₁ ++ W₂) T) {L R : List Bool} {s : Bool}
    (hp : IsPath v W₁ (L ++ s :: R)) (n : ℤ) :
    IsWordOf v w (W₁ ++ (TangleB.twistSlabs n s L R ++ W₂)) T := by
  obtain ⟨S, hS, hv, rfl, rfl, hW⟩ := h
  obtain ⟨m, hm, hW'⟩ := exists_isWordIn_twistSlabs hW hp n
  have hp' := hW'.isPath_botWord_topWord
  exact (exists_isMorseWord_of_ofWord_eq hv (List.nodup_singleton m) (by simpa using hm) hW' hW rfl
    rfl hp' hp' rfl).of_freeEndIsotopic hS.symm

/-- A tangle with the word `W` is isotopic to one that has a framing with the class of `W`. -/
theorem exists_isClassOf (h : IsWordOf v w W T) : ∃ S : FramedTangleB a c,
    T.FreeEndIsotopic S.toTangleB ∧ (FramedHom.stacking.wordClass W h.isPath).IsClassOf S := by
  obtain ⟨S, hS, hv, hb, ht, hW⟩ := id h
  obtain ⟨S₁, rfl, h₁⟩ :=
    TangleDiagrams.exists_isClassOf hv List.nodup_nil (by simp) hW hW hb ht h.isPath
  exact ⟨S₁, hS, h₁⟩

/-- Two tangles with one word have equally many arcs and equally many closed components. -/
theorem components (h : IsWordOf v w W T) {a' c' : ℕ} {T' : TangleB a' c'}
    (h' : IsWordOf v w W T') : a = a' ∧ c = c' := by
  obtain ⟨S, -, hS⟩ := h.exists_isClassOf
  obtain ⟨S', -, hS'⟩ := h'.exists_isClassOf
  exact hS.components hS'

/-- **Two tangles with one word are isotopic.** -/
theorem freeEndIsotopic (h : IsWordOf v w W T) {T' : TangleB a c} (h' : IsWordOf v w W T') :
    T.FreeEndIsotopic T' := by
  obtain ⟨S, i, hS⟩ := h.exists_isClassOf
  obtain ⟨S', i', hS'⟩ := h'.exists_isClassOf
  exact i.trans ((hS.freeEndIsotopic hS').toTangleB.trans i'.symm)

end IsWordOf

/-- **Curls in a word do not matter for the tangle.** -/
theorem isWordOf_twistSlabs_iff {T : TangleB a c} {v w : List Bool}
    {W₁ W₂ : List (Slab RibbonCat.sig)} {L R : List Bool} {s : Bool}
    (hp : IsPath v W₁ (L ++ s :: R)) (n : ℤ) :
    IsWordOf v w (W₁ ++ (twistSlabs n s L R ++ W₂)) T ↔ IsWordOf v w (W₁ ++ W₂) T := by
  refine ⟨fun h => ?_, fun h => h.twistSlabs hp n⟩
  have hp' : IsPath v (W₁ ++ W₂) w := by
    obtain ⟨Y, h₁, h₂⟩ := isPath_append_iff.1 h.isPath
    obtain rfl := RibbonCat.isPath_tgt_unique hp h₁
    obtain ⟨Z, h₃, h₄⟩ := isPath_append_iff.1 h₂
    obtain rfl := RibbonCat.isPath_tgt_unique (isPath_twistSlabs n s L R) h₃
    exact hp.append h₄
  obtain ⟨a', c', T', -, hv', ⟨hb', ht'⟩, hW'⟩ := exists_isMorseWord_of_isPath _ hp'
  have h' : IsWordOf v w (W₁ ++ W₂) T'.toTangleB := ⟨_, .refl _, hv', hb', ht', hW'⟩
  obtain ⟨rfl, rfl⟩ := h.components (h'.twistSlabs hp n)
  exact h'.of_freeEndIsotopic (h.freeEndIsotopic (h'.twistSlabs hp n)).symm

end RefinedNotions.TangleDiagrams
