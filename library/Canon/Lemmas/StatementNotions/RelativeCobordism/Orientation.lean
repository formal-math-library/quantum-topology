/-
Classes of framed tangles which differ by the directions of their components.
-/
import Canon.Lemmas.Tangle.DiagramExamples
import Canon.Lemmas.Tangle.FramedRelations
import Canon.Lemmas.Tangle.FramedReverse
import Canon.Lemmas.Tangle.Ribbon.BlackboardClasses
import Canon.Lemmas.Tangle.Ribbon.StackingComp

/-!
# Framed tangles with the same picture

Two classes of framed tangles have the same framing when some members of them lie in one box and
have the same points with the same framing vectors there; only the directions of the components
may differ.  Vertical strands, crossings, cups and caps have the same framing whatever their
signs are, and composites and tensor products of classes with the same framing have the same
framing.  So two classes between the same sign words which are drawn by one diagram without
directions are equal up to the directions of the closed curves.

## Main results

* `TangleB.FramedHom.HasSameFraming`: the relation.
* `TangleB.FramedHom.HasSameFraming.comp`, `TangleB.FramedHom.HasSameFraming.tensor`: it is
  compatible with composites and tensor products.
* `TangleB.FramedHom.hasSameFraming_strands`, `TangleB.FramedHom.hasSameFraming_crossing`,
  `TangleB.FramedHom.hasSameFraming_cup`, `TangleB.FramedHom.hasSameFraming_cap`: the generators.
* `TangleB.FramedHom.HasSameFraming.exists_isClassOf_reverse`: classes with the same framing
  between the same words differ by reversing closed curves.
-/

open Set

namespace TangleB

variable {a c : ℕ}

/-! ### Ends of reversed tangles -/

/-- Straight ends stay straight when components are reversed. -/
theorem HasStraightEnds.reverse {T : TangleB a c} (h : T.HasStraightEnds) (s : Fin a → Bool)
    (r : Fin c → Bool) : (T.reverse s r).HasStraightEnds := by
  intro i
  obtain ⟨⟨ε, hε, he⟩, hn⟩ := h i
  have hd := deriv_comp_revParam (s i) ((T.arc_contDiff i).differentiable (by simp))
  cases hs : s i
  · have harc : (T.reverse s r).arc i = T.arc i := by
      funext t
      show T.arc i (revParam (s i) t) = _
      rw [hs]
      rfl
    rw [harc]
    exact ⟨⟨ε, hε, he⟩, hn⟩
  · have harc : ∀ t, (T.reverse s r).arc i t = T.arc i (1 - t) := fun t => by
      show T.arc i (revParam (s i) t) = _
      rw [hs]
      rfl
    have hder : ∀ t, deriv ((T.reverse s r).arc i) t = -deriv (T.arc i) (1 - t) := fun t => by
      refine (hd t).trans ?_
      rw [hs]
      simp [revParam]
    rw [hder, hder]
    simp only [harc, sub_zero, sub_self, norm_neg]
    refine ⟨⟨ε, hε, fun t ht => ⟨?_, ?_⟩⟩, hn.symm⟩
    · rw [show 1 - t = 1 + -t by ring, (he (-t) (by rwa [abs_neg])).2]
      simp
    · rw [show 1 - (1 + t) = -t by ring, (he (-t) (by rwa [abs_neg])).1]
      simp

end TangleB

namespace FramedTangleB

variable {a c : ℕ}

/-- Reversing components does not change the framing, a set of pairs of points and vectors. -/
theorem framing_reverse (T : FramedTangleB a c) (s : Fin a → Bool) (r : Fin c → Bool) :
    (T.reverse s r).framing = T.framing :=
  T.pairs_reverse s r

end FramedTangleB

namespace TangleB

variable {a₁ c₁ a₂ c₂ : ℕ}

/-- If the end points of a tangle on its bottom line lie at the places of the end points of another
tangle on its top line, and the sign words there are equal, then the directions of the arcs agree
at each of these places. -/
theorem exists_arc_iff_of_botWord_eq_topWord {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    (hplace : ∀ x, (∃ i, T₁.arc i 0 = (x, 0, 0) ∨ T₁.arc i 1 = (x, 0, 0)) ↔
      ∃ i, T₂.arc i 0 = (x, 0, T₂.height) ∨ T₂.arc i 1 = (x, 0, T₂.height))
    (hword : T₁.botWord = T₂.topWord) :
    (∀ x, (∃ i, T₁.arc i 0 = (x, 0, 0)) ↔ ∃ i, T₂.arc i 1 = (x, 0, T₂.height)) ∧
      ∀ x, (∃ i, T₁.arc i 1 = (x, 0, 0)) ↔ ∃ i, T₂.arc i 0 = (x, 0, T₂.height) := by
  obtain ⟨L, hL, hmem, hw⟩ := T₁.exists_list_faceWord_eq_map_snd false
  obtain ⟨L', hL', hmem', hw'⟩ := T₂.exists_list_faceWord_eq_map_snd true
  have h0 : ∀ x, (x, false) ∈ L ↔ ∃ i, T₁.arc i 0 = (x, 0, 0) := fun x => by
    simpa using hmem x false
  have h1 : ∀ x, (x, true) ∈ L ↔ ∃ i, T₁.arc i 1 = (x, 0, 0) := fun x => by
    simpa using hmem x true
  have h0' : ∀ x, (x, false) ∈ L' ↔ ∃ i, T₂.arc i 1 = (x, 0, T₂.height) := fun x => by
    simpa using hmem' x false
  have h1' : ∀ x, (x, true) ∈ L' ↔ ∃ i, T₂.arc i 0 = (x, 0, T₂.height) := fun x => by
    simpa using hmem' x true
  have hfst : L.map Prod.fst = L'.map Prod.fst :=
    list_eq_of_pairwise_lt (List.pairwise_map.2 hL) (List.pairwise_map.2 hL') fun x => by
      have e : ∀ M : List (ℝ × Bool), x ∈ M.map Prod.fst ↔ (x, false) ∈ M ∨ (x, true) ∈ M :=
        fun M => by simp
      rw [e, e, h0, h1, h0', h1', ← exists_or, hplace x, exists_or, or_comm]
  have hsnd : L.map Prod.snd = L'.map Prod.snd := by rw [← hw, ← hw']; exact hword
  have hLL : L = L' := by
    rw [← List.zip_unzip L, ← List.zip_unzip L', List.unzip_eq_map, List.unzip_eq_map, hfst, hsnd]
  exact ⟨fun x => by rw [← h0, ← h0', hLL], fun x => by rw [← h1, ← h1', hLL]⟩

/-- The end points of a tangle with some components reversed are those of the tangle. -/
theorem exists_arc_reverse_iff (T : TangleB a₁ c₁) (s : Fin a₁ → Bool) (r : Fin c₁ → Bool)
    (p : ℝ × ℝ × ℝ) :
    (∃ i, (T.reverse s r).arc i 0 = p ∨ (T.reverse s r).arc i 1 = p) ↔
      ∃ i, T.arc i 0 = p ∨ T.arc i 1 = p := by
  refine exists_congr fun i => ?_
  show (T.arc i (revParam (s i) 0) = p ∨ T.arc i (revParam (s i) 1) = p) ↔ _
  cases s i
  · exact Iff.rfl
  · show (T.arc i (1 - 0) = p ∨ T.arc i (1 - 1) = p) ↔ _
    rw [sub_zero, sub_self]
    exact or_comm

/-- Reversing components does not change the number of ends on a face. -/
theorem length_faceWord_reverse (T : TangleB a₁ c₁) (s : Fin a₁ → Bool) (r : Fin c₁ → Bool)
    (top : Bool) : ((T.reverse s r).faceWord top).length = (T.faceWord top).length := by
  obtain ⟨L, hL, hmem, hw⟩ := T.exists_list_faceWord_eq_map_snd top
  obtain ⟨L', hL', hmem', hw'⟩ := (T.reverse s r).exists_list_faceWord_eq_map_snd top
  have e : ∀ {S : TangleB a₁ c₁} {M : List (ℝ × Bool)} (_ : ∀ x b, (x, b) ∈ M ↔
      ∃ i, S.arc i (if b = top then 0 else 1) = (x, 0, if top = true then S.height else 0)) (x : ℝ),
      x ∈ M.map Prod.fst ↔ ∃ i, S.arc i 0 = (x, 0, if top = true then S.height else 0) ∨
        S.arc i 1 = (x, 0, if top = true then S.height else 0) := fun {S M} hM x => by
    have e' : x ∈ M.map Prod.fst ↔ (x, top) ∈ M ∨ (x, !top) ∈ M := by cases top <;> simp [or_comm]
    rw [e', hM, hM, exists_or]
    cases top <;> simp
  have hfst : L'.map Prod.fst = L.map Prod.fst :=
    list_eq_of_pairwise_lt (List.pairwise_map.2 hL') (List.pairwise_map.2 hL) fun x => by
      rw [e hmem', e hmem]
      exact T.exists_arc_reverse_iff s r (x, 0, if top = true then T.height else 0)
  rw [hw, hw', List.length_map, List.length_map]
  simpa using congrArg List.length hfst

/-- The factors of a product have their end points at the same places of the common face. -/
theorem IsProduct.exists_arc_face_iff {a c : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    {T : TangleB a c} (h : IsProduct T₁ T₂ T) (x : ℝ) :
    (∃ i, T₁.arc i 0 = (x, 0, 0) ∨ T₁.arc i 1 = (x, 0, 0)) ↔
      ∃ i, T₂.arc i 0 = (x, 0, T₂.height) ∨ T₂.arc i 1 = (x, 0, T₂.height) := by
  have e₁ := fun v => T₁.mem_orientedCarrier_face_iff (p := (x, 0, 0)) (v := v) (Or.inl rfl)
  have e₂ := fun v =>
    T₂.mem_orientedCarrier_face_iff (p := (x, 0, T₂.height)) (v := v) (Or.inr rfl)
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨t, ht, hp⟩ : ∃ t : ℝ, (t = 0 ∨ t = 1) ∧ T₁.arc i t = (x, 0, 0) :=
      hi.elim (fun h => ⟨0, Or.inl rfl, h⟩) fun h => ⟨1, Or.inr rfl, h⟩
    obtain ⟨i', t', rfl | rfl, hp', -⟩ := (e₂ _).1 ((h.ends_iff x _).1
      ((e₁ _).2 ⟨i, t, ht, hp, 1, one_pos, rfl⟩))
    exacts [⟨i', Or.inl hp'⟩, ⟨i', Or.inr hp'⟩]
  · rintro ⟨i, hi⟩
    obtain ⟨t, ht, hp⟩ : ∃ t : ℝ, (t = 0 ∨ t = 1) ∧ T₂.arc i t = (x, 0, T₂.height) :=
      hi.elim (fun h => ⟨0, Or.inl rfl, h⟩) fun h => ⟨1, Or.inr rfl, h⟩
    obtain ⟨i', t', rfl | rfl, hp', -⟩ := (e₁ _).1 ((h.ends_iff x _).2
      ((e₂ _).2 ⟨i, t, ht, hp, 1, one_pos, rfl⟩))
    exacts [⟨i', Or.inl hp'⟩, ⟨i', Or.inr hp'⟩]

/-- The arcs of a tangle that are vertical at their end points stay so when components are
reversed. -/
theorem deriv_ends_reverse {T : TangleB a₁ c₁} (s : Fin a₁ → Bool) (r : Fin c₁ → Bool)
    (h : ∀ i, ((deriv (T.arc i) 0).1 = 0 ∧ (deriv (T.arc i) 0).2.1 = 0) ∧
      (deriv (T.arc i) 1).1 = 0 ∧ (deriv (T.arc i) 1).2.1 = 0) (i : Fin a₁) :
    ((deriv ((T.reverse s r).arc i) 0).1 = 0 ∧ (deriv ((T.reverse s r).arc i) 0).2.1 = 0) ∧
      (deriv ((T.reverse s r).arc i) 1).1 = 0 ∧ (deriv ((T.reverse s r).arc i) 1).2.1 = 0 := by
  have hd : ∀ t, deriv ((T.reverse s r).arc i) t = _ :=
    deriv_comp_revParam (s i) ((T.arc_contDiff i).differentiable (by simp))
  rw [hd, hd]
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h i
  cases s i <;> simp [revParam, h1, h2, h3, h4]

end TangleB

namespace FramedTangleB

variable {a₁ c₁ a₂ c₂ : ℕ}

/-- The framing stays the blackboard framing near the ends when components are reversed. -/
theorem HasBlackboardEnds.reverse {T : FramedTangleB a₁ c₁} (h : T.HasBlackboardEnds)
    (s : Fin a₁ → Bool) (r : Fin c₁ → Bool) : (T.reverse s r).HasBlackboardEnds := by
  intro i
  obtain ⟨ε, hε, he⟩ := h i
  refine ⟨ε, hε, fun t ht => ?_⟩
  show T.arcFrame i (TangleB.revParam (s i) t) = _
  cases s i
  · exact he t ht
  · refine he (1 - t) ?_
    rcases ht with ht | ht
    · exact Or.inr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · exact Or.inl ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- **Products of reversed framed tangles.**  If a framed tangle has a product with a second one
under it, both with straight vertical ends and the blackboard framing there, and components of
both are reversed in such a way that the words on the common line still agree, then the reversed
framed tangles have a product, and this is the old one with components reversed. -/
theorem IsProduct.exists_reverse {a c : ℕ} {T₁ : FramedTangleB a₁ c₁} {T₂ : FramedTangleB a₂ c₂}
    {T : FramedTangleB a c} (h : T₁.IsProduct T₂ T) (hs₁ : T₁.toTangleB.HasStraightEnds)
    (hs₂ : T₂.toTangleB.HasStraightEnds) (hv₁ : T₁.toTangleB.HasVerticalEnds)
    (hv₂ : T₂.toTangleB.HasVerticalEnds) (hb₁ : T₁.HasBlackboardEnds) (hb₂ : T₂.HasBlackboardEnds)
    (s₁ : Fin a₁ → Bool) (r₁ : Fin c₁ → Bool) (s₂ : Fin a₂ → Bool) (r₂ : Fin c₂ → Bool)
    (hword : (T₁.reverse s₁ r₁).botWord = (T₂.reverse s₂ r₂).topWord) :
    ∃ U : FramedTangleB a c, (T₁.reverse s₁ r₁).IsProduct (T₂.reverse s₂ r₂) U ∧
      U.width = T.width ∧ U.height = T.height ∧ U.framing = T.framing := by
  have hm := TangleB.exists_arc_iff_of_botWord_eq_topWord
    (T₁ := (T₁.reverse s₁ r₁).toTangleB) (T₂ := (T₂.reverse s₂ r₂).toTangleB)
    (fun x => (T₁.toTangleB.exists_arc_reverse_iff s₁ r₁ (x, 0, 0)).trans
      ((h.1.exists_arc_face_iff x).trans
        (T₂.toTangleB.exists_arc_reverse_iff s₂ r₂ (x, 0, T₂.height)).symm)) hword
  obtain ⟨m, n, U, -, -, hU⟩ := exists_isProduct (T₁ := T₁.reverse s₁ r₁) (T₂ := T₂.reverse s₂ r₂)
    h.1.1 (TangleB.ends_iff_of_hasStraightEnds (hs₁.reverse s₁ r₁) (hs₂.reverse s₂ r₂)
      (TangleB.deriv_ends_reverse s₁ r₁ hv₁.deriv_ends)
      (TangleB.deriv_ends_reverse s₂ r₂ hv₂.deriv_ends) hm.1 hm.2)
    (hs₁.reverse s₁ r₁) (hs₂.reverse s₂ r₂) (hb₁.reverse s₁ r₁) (hb₂.reverse s₂ r₂)
  have hfr : U.framing = T.framing := by
    rw [hU.2, h.2, framing_reverse, framing_reverse]
    rfl
  obtain rfl : m = a := by
    have e := T.toTangleB.length_topWord_add_length_botWord
    have e' := U.toTangleB.length_topWord_add_length_botWord
    rw [h.1.topWord_eq, h.1.botWord_eq] at e
    rw [hU.1.topWord_eq, hU.1.botWord_eq] at e'
    have e₁ := T₁.toTangleB.length_faceWord_reverse s₁ r₁ true
    have e₂ := T₂.toTangleB.length_faceWord_reverse s₂ r₂ false
    change (T₁.reverse s₁ r₁).topWord.length = T₁.topWord.length at e₁
    change (T₂.reverse s₂ r₂).botWord.length = T₂.botWord.length at e₂
    omega
  obtain rfl : n = c := TangleB.eq_of_carrier_eq (T := U.toTangleB) (T' := T.toTangleB) (by
    rw [← U.image_fst_pairs, ← T.image_fst_pairs]
    exact congrArg (Prod.fst '' ·) hfr)
  exact ⟨U, hU, hU.1.2.1.trans h.1.2.1.symm, hU.1.height_eq.trans h.1.height_eq.symm, hfr⟩

end FramedTangleB

namespace TangleB

namespace FramedHom

variable {u v w z u' v' w' z' : List Bool}

/-! ### Classes with the same framing -/

/-- Two classes of framed tangles have the same framing: some members of them lie in one box and
have the same points with the same framing vectors.  Only the directions of the components may
differ, so the classes may go between different sign words. -/
def HasSameFraming (f : FramedHom v w) (f' : FramedHom v' w') : Prop :=
  ∃ (a c : ℕ) (S S' : FramedTangleB a c), f.IsClassOf S ∧ f'.IsClassOf S' ∧
    S.width = S'.width ∧ S.height = S'.height ∧ S.framing = S'.framing

/-- A class has the same framing as itself. -/
theorem HasSameFraming.refl (f : FramedHom v w) : f.HasSameFraming f := by
  obtain ⟨a, c, S, hS⟩ := exists_isClassOf f
  exact ⟨a, c, S, S, ⟨hS.1, hS.2⟩, ⟨hS.1, hS.2⟩, rfl, rfl, rfl⟩

/-- Having the same framing is symmetric. -/
theorem HasSameFraming.symm {f : FramedHom v w} {f' : FramedHom v' w'} (h : f.HasSameFraming f') :
    f'.HasSameFraming f := by
  obtain ⟨a, c, S, S', hS, hS', hw, hh, hf⟩ := h
  exact ⟨a, c, S', S, hS', hS, hw.symm, hh.symm, hf.symm⟩

/-- **Classes with the same framing differ by reversals**: every member of the first class, with
some components reversed, is a member of the second. -/
theorem HasSameFraming.exists_isClassOf_reverse {f : FramedHom v w} {f' : FramedHom v' w'}
    (h : f.HasSameFraming f') {a c : ℕ} {T : FramedTangleB a c} (hT : f.IsClassOf T) :
    ∃ (s : Fin a → Bool) (r : Fin c → Bool), f'.IsClassOf (T.reverse s r) := by
  obtain ⟨a', c', S, S', hS, hS', hw, hh, hf⟩ := h
  obtain ⟨rfl, rfl⟩ := hT.components hS
  obtain ⟨s₀, r₀, h₀⟩ := FramedTangleB.exists_isReparam_reverse_of_pairs_eq hw hh hf
  obtain ⟨s, r, h₁⟩ := (hS.freeEndIsotopic hT).exists_reverse s₀ r₀
  exact ⟨s, r, hS'.of_freeEndIsotopic
    (h₀.symm.fixedEndIsotopic.isotopic.freeEndIsotopic.trans h₁)⟩

/-- A member of a class with components reversed gives a class with the same framing. -/
theorem hasSameFraming_of_isClassOf_reverse {f : FramedHom v w} {f' : FramedHom v' w'} {a c : ℕ}
    {T : FramedTangleB a c} (hT : f.IsClassOf T) {s : Fin a → Bool} {r : Fin c → Bool}
    (hT' : f'.IsClassOf (T.reverse s r)) : f.HasSameFraming f' :=
  ⟨a, c, T, T.reverse s r, hT, hT', rfl, rfl, (T.framing_reverse s r).symm⟩

/-- Having the same framing is transitive. -/
theorem HasSameFraming.trans {f : FramedHom u v} {f' : FramedHom u' v'} {f'' : FramedHom w z}
    (h : f.HasSameFraming f') (h' : f'.HasSameFraming f'') : f.HasSameFraming f'' := by
  obtain ⟨a, c, S, S', hS, hS', hw, hh, hf⟩ := h
  obtain ⟨s, r, h₁⟩ := h'.exists_isClassOf_reverse hS'
  exact ⟨a, c, S, S'.reverse s r, hS, h₁, hw, hh, hf.trans (S'.framing_reverse s r).symm⟩

/-- **Only closed curves can be reversed between the same words**: if two classes with the same
framing go between the same sign words, then every member of the first class, with some closed
curves reversed, is a member of the second. -/
theorem HasSameFraming.exists_isClassOf_reverse_circles {f f' : FramedHom v w}
    (h : f.HasSameFraming f') {a c : ℕ} {T : FramedTangleB a c} (hT : f.IsClassOf T) :
    ∃ r : Fin c → Bool, f'.IsClassOf (T.reverse (fun _ => false) r) := by
  obtain ⟨s, r, h'⟩ := h.exists_isClassOf_reverse hT
  have hs : s = fun _ => false := funext fun i =>
    (TangleB.IsReparam.refl (T.toTangleB.reverse s r)).eq_false_of_reverse_of_faceWord_eq
      (fun top => by
        obtain ⟨⟨hb, ht⟩, -⟩ := h'
        obtain ⟨⟨hb', ht'⟩, -⟩ := hT
        cases top
        · exact hb.trans hb'.symm
        · exact ht.trans ht'.symm) i
  exact ⟨r, hs ▸ h'⟩

/-! ### Composites and tensor products -/

/-- **Composites of classes with the same framing have the same framing.** -/
theorem HasSameFraming.comp {f : FramedHom u v} {f' : FramedHom u' v'} {g : FramedHom v w}
    {g' : FramedHom v' w'} (hf : f.HasSameFraming f') (hg : g.HasSameFraming g') :
    (comp f g).HasSameFraming (comp f' g') := by
  obtain ⟨a₂, c₂, S₀, hS₀⟩ := exists_isClassOf f
  obtain ⟨a₁, c₁, T₀, hT₀⟩ := exists_isClassOf g
  obtain ⟨S, iS, hsS, hvS, hbS⟩ := S₀.exists_fixedEndIsotopic_straight
  have hS := hS₀.of_freeEndIsotopic iS.isotopic.freeEndIsotopic
  obtain ⟨T, m, n, U, iT, -, ⟨hsT, hvT, hbT⟩, hU, -, -⟩ :=
    FramedTangleB.exists_isotopic_isProduct_upper (T₁ := T₀) (T₂ := S)
      (hT₀.1.1.trans hS.1.2.symm) hsS hvS hbS
  have hT := hT₀.of_freeEndIsotopic iT.freeEndIsotopic
  obtain ⟨s₂, r₂, hS'⟩ := hf.exists_isClassOf_reverse hS
  obtain ⟨s₁, r₁, hT'⟩ := hg.exists_isClassOf_reverse hT
  obtain ⟨U', hU', hw, hh, hfr⟩ := hU.exists_reverse hsT hsS hvT hvS hbT hbS s₁ r₁ s₂ r₂
    (hT'.1.1.trans hS'.1.2.symm)
  have e := hU.hasEnds hS.1 hT.1
  have e' := hU'.hasEnds hS'.1 hT'.1
  exact ⟨m, n, U, U', ⟨e, ((isComp_iff _ _ _).1
    ⟨_, _, _, _, _, _, S, T, U, hS, hT, isClassOf_mk U e, hU⟩).symm⟩, ⟨e', ((isComp_iff _ _ _).1
    ⟨_, _, _, _, _, _, _, _, U', hS', hT', isClassOf_mk U' e', hU'⟩).symm⟩, hw.symm, hh.symm,
    hfr.symm⟩

/-- **Tensor products of classes with the same framing have the same framing.** -/
theorem HasSameFraming.tensor {f : FramedHom u v} {f' : FramedHom u' v'} {g : FramedHom w z}
    {g' : FramedHom w' z'} (hf : f.HasSameFraming f') (hg : g.HasSameFraming g') :
    (tensor f g).HasSameFraming (tensor f' g') := by
  obtain ⟨a₁, c₁, S₀, hS₀⟩ := exists_isClassOf f
  obtain ⟨a₂, c₂, T₀, hT₀⟩ := exists_isClassOf g
  obtain ⟨S, iS, -, hS1, -⟩ := S₀.exists_isotopic_height_eq_one
  obtain ⟨T, iT, -, hT1, -⟩ := T₀.exists_isotopic_height_eq_one
  have hS := hS₀.of_freeEndIsotopic iS.freeEndIsotopic
  have hT := hT₀.of_freeEndIsotopic iT.freeEndIsotopic
  obtain ⟨s₁, r₁, hS'⟩ := hf.exists_isClassOf_reverse hS
  obtain ⟨s₂, r₂, hT'⟩ := hg.exists_isClassOf_reverse hT
  have hU := FramedTangleB.isTensor_tensor S T (hS1.trans hT1.symm)
  have hU' := FramedTangleB.isTensor_tensor (S.reverse s₁ r₁) (T.reverse s₂ r₂)
    (hS1.trans hT1.symm)
  have e := hU.hasEnds hS.1 hT.1
  have e' := hU'.hasEnds hS'.1 hT'.1
  refine ⟨_, _, _, _, ⟨e, ((isTensor_iff _ _ _).1
    ⟨_, _, _, _, _, _, S, T, _, hS, hT, isClassOf_mk _ e, hU⟩).symm⟩,
    ⟨e', ((isTensor_iff _ _ _).1
    ⟨_, _, _, _, _, _, _, _, _, hS', hT', isClassOf_mk _ e', hU'⟩).symm⟩, ?_, ?_, ?_⟩
  · exact hU.1.2.2.1.trans hU'.1.2.2.1.symm
  · exact hU.1.2.1.trans hU'.1.2.1.symm
  · rw [hU.2, hU'.2, FramedTangleB.framing_reverse, FramedTangleB.framing_reverse]
    rfl

/-! ### The generators -/

/-- Blackboard framed tangles with the same box and the same points have the same framing. -/
theorem hasSameFraming_of_carrier_eq {f : FramedHom v w} {f' : FramedHom v' w'} {a c : ℕ}
    {T T' : FramedTangleB a c} (hT : f.IsClassOf T) (hT' : f'.IsClassOf T') (hb : T.IsBlackboard)
    (hb' : T'.IsBlackboard) (hw : T.width = T'.width) (hh : T.height = T'.height)
    (hc : T.carrier = T'.carrier) : f.HasSameFraming f' :=
  ⟨a, c, T, T', hT, hT', hw, hh, by
    rw [FramedTangleB.framing_eq_of_isBlackboard T hb,
      FramedTangleB.framing_eq_of_isBlackboard T' hb', hc]⟩

/-- Crossings with the same strand in front have the same framing. -/
theorem hasSameFraming_crossing (p s t s' t' : Bool) :
    (crossing p s t).HasSameFraming (crossing p s' t') :=
  hasSameFraming_of_carrier_eq (isClassOf_mk _ _) (isClassOf_mk _ _)
    ⟨fun _ _ _ => rfl, fun j => j.elim0⟩ ⟨fun _ _ _ => rfl, fun j => j.elim0⟩ rfl rfl
    ((crossing_carrier p (!s) (!t)).trans (crossing_carrier p (!s') (!t')).symm)

/-- Cups have the same framing. -/
theorem hasSameFraming_cup (s s' : Bool) : (cup s).HasSameFraming (cup s') :=
  hasSameFraming_of_carrier_eq (isClassOf_mk _ _) (isClassOf_mk _ _)
    ⟨fun _ _ _ => rfl, fun j => j.elim0⟩ ⟨fun _ _ _ => rfl, fun j => j.elim0⟩ rfl rfl
    ((carrier_cup s).trans (carrier_cup s').symm)

/-- Caps have the same framing. -/
theorem hasSameFraming_cap (s s' : Bool) : (cap s).HasSameFraming (cap s') :=
  hasSameFraming_of_carrier_eq (isClassOf_mk _ _) (isClassOf_mk _ _)
    ⟨fun _ _ _ => rfl, fun j => j.elim0⟩ ⟨fun _ _ _ => rfl, fun j => j.elim0⟩ rfl rfl
    ((carrier_cap s).trans (carrier_cap s').symm)

/-- Vertical strands on words of the same length have the same framing. -/
theorem hasSameFraming_strands : ∀ {v v' : List Bool} (_ : v.length = v'.length),
    (strands v).HasSameFraming (strands v')
  | [], [], _ => .refl _
  | s :: v, s' :: v', h => by
    have h₁ : (strands [s]).HasSameFraming (strands [s']) :=
      hasSameFraming_of_carrier_eq (isClassOf_mk _ _) (isClassOf_mk _ _)
        ⟨fun _ _ _ => rfl, fun j => j.elim0⟩ ⟨fun _ _ _ => rfl, fun j => j.elim0⟩ rfl rfl
        ((carrier_strands_singleton s).trans (carrier_strands_singleton s').symm)
    have h₂ := h₁.tensor (hasSameFraming_strands (Nat.succ.inj h))
    rwa [tensor_strands, tensor_strands] at h₂

end FramedHom

end TangleB
