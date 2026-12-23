/-
Tangles whose diagram reads as a word of at most one slab: the word determines the tangle up to
isotopy with free ends.
-/
import Canon.Lemmas.Tangle.MorseOneCompare
import Canon.Lemmas.Tangle.MorseOneCross
import Canon.Lemmas.Tangle.MorseOneStd
import Canon.Lemmas.Tangle.MorseOneStrands
import Canon.Lemmas.Tangle.MorseOneTurn
import Canon.Lemmas.Tangle.MorseWordStatics
import Canon.Lemmas.Tangle.FramedRound
import Canon.Tangle.Category

/-!
# One node: the word determines the tangle

Two tangles whose diagrams read as the same word of at most one slab are isotopic with free
ends.  For the empty word the tangles are bundles of strands, and the word on the bottom line
has to be given as well.  For a word of one slab both tangles are brought into standard position
by a change of parametrisation (`TangleB.IsOneNode.exists_isStd`), and two tangles in standard
position with the same data are joined by a straight-line family
(`TangleB.IsStd.freeEndIsotopic`).

* `TangleB.IsMorseWord.exists_isStd`: a tangle whose word is one slab is, up to a change of
  parametrisation, in standard position.
* `TangleB.IsMorseWord.arcs_eq_of_singleton`, `TangleB.IsMorseWord.eq_zero_of_singleton`,
  `TangleB.IsMorseWord.arcs_eq_of_nil`, `TangleB.IsMorseWord.components_eq`: the numbers of
  components are read off the word.
* `TangleB.freeEndIsotopic_of_isMorseWord_of_length_le_one`: the theorem for tangles.
* `FramedTangleB.freeEndIsotopic_of_isMorseWord_of_length_le_one`,
  `FramedTangleB.exists_freeEndIsotopic_of_isMorseWord`: the theorem for framed tangles with the
  blackboard framing, of the same type and of possibly different types.
* `FramedTangleB.mk_eq_mk_of_isMorseWord`: the theorem for classes of framed tangles.
-/

open Set Autonomous.WordCat

namespace TangleB

variable {a c : ℕ}

/-- The arcs through the node of a tangle with at most one node and no closed components. -/
theorem IsOneNode.hasNodeArcs {T : TangleB a 0} {z₀ x₀ : ℝ} {L R : List Bool}
    {g : Option (Gen RibbonCat.sig)} (h : T.IsOneNode z₀ x₀ L R g) : T.HasNodeArcs z₀ x₀ g :=
  match g, h with
  | none, h => h.hasNodeArcs_none
  | some (.box _), h => h.hasNodeArcs_box
  | some (.cup _), h => h.hasNodeArcs_cup
  | some (.cap _), h => h.hasNodeArcs_cap

/-- A tangle whose word is one slab has no closed components. -/
theorem IsMorseWord.eq_zero_of_singleton {T : TangleB a c} {s : Slab RibbonCat.sig}
    (h : T.IsMorseWord [s]) : c = 0 := by
  obtain ⟨z₀, x₀, h1⟩ := h.exists_isOneNode
  exact h1.eq_zero

/-- A tangle whose word is one slab is, up to a change of parametrisation, in standard
position. -/
theorem IsMorseWord.exists_isStd {T : TangleB a 0} {s : Slab RibbonCat.sig}
    (h : T.IsMorseWord [s]) :
    ∃ (T' : TangleB a 0) (z₀ : ℝ), T.IsReparam T' ∧ T'.IsStd z₀ s.left s.right (some s.gen) := by
  obtain ⟨z₀, x₀, h1⟩ := h.exists_isOneNode
  obtain ⟨T', hr, hs⟩ := h1.exists_isStd h1.hasNodeArcs
  exact ⟨T', z₀, hr, hs⟩

/-- The number of arcs of a tangle whose word is one slab: the strands of the slab and the arcs
through its node. -/
theorem IsMorseWord.arcs_eq_of_singleton {T : TangleB a c} {s : Slab RibbonCat.sig}
    (h : T.IsMorseWord [s]) : a = s.left.length + nodeArcs (some s.gen) + s.right.length := by
  have hc : c = 0 := h.eq_zero_of_singleton
  subst hc
  obtain ⟨T', z₀, -, hs⟩ := h.exists_isStd
  exact hs.length_eq

/-- A tangle with the empty word has no closed components, and as many arcs as there are
letters in the word on its bottom line. -/
theorem IsMorseWord.arcs_eq_of_nil {T : TangleB a c} (h : T.IsMorseWord []) :
    a = T.botWord.length ∧ c = 0 := by
  obtain ⟨l, hl⟩ := h.exists_isLevelWord_zero
  have h1 := h.isOneNode_nil hl
  have hc : c = 0 := h1.eq_zero
  subst hc
  obtain ⟨T', -, hs⟩ := h1.exists_isStd h1.hasNodeArcs
  have e := hs.length_eq
  rw [hl.eq_botWord] at e
  simpa [nodeArcs] using e

/-- Two tangles whose diagrams read as the same word of at most one slab, and which for the empty
word have the same word of signs on the bottom line, have the same numbers of components. -/
theorem IsMorseWord.components_eq {a' c' : ℕ} {T : TangleB a c} {S : TangleB a' c'}
    {w : List (Slab RibbonCat.sig)} (hw : w.length ≤ 1) (h : T.IsMorseWord w)
    (h' : S.IsMorseWord w) (hb : w = [] → T.botWord = S.botWord) : a = a' ∧ c = c' := by
  match w, hw with
  | [], _ =>
    obtain ⟨h1, h2⟩ := h.arcs_eq_of_nil
    obtain ⟨h1', h2'⟩ := h'.arcs_eq_of_nil
    exact ⟨by rw [h1, h1', hb rfl], by rw [h2, h2']⟩
  | [s], _ =>
    exact ⟨by rw [h.arcs_eq_of_singleton, h'.arcs_eq_of_singleton],
      by rw [h.eq_zero_of_singleton, h'.eq_zero_of_singleton]⟩

/-- The velocity of an arc with one turning point is nowhere parallel to the `y`-axis. -/
theorem IsTurnArcAt.deriv_ne {T : TangleB a c} {i : Fin a} {top s : Bool} {z₀ τ : ℝ}
    (h : T.IsTurnArcAt i top s z₀ τ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (deriv (T.arc i) t).1 ≠ 0 ∨ (deriv (T.arc i) t).2.2 ≠ 0 := by
  rcases lt_trichotomy t τ with h1 | rfl | h1
  · have h2 := h.before t ⟨ht.1, h1⟩
    cases top
    · simp only [Bool.false_eq_true, if_false] at h2
      exact Or.inr h2.ne
    · simp only [if_true] at h2
      exact Or.inr h2.ne'
  · have h2 := h.fst_deriv
    cases s
    · simp only [Bool.false_eq_true, if_false] at h2
      exact Or.inl h2.ne
    · simp only [if_true] at h2
      exact Or.inl h2.ne'
  · have h2 := h.after t ⟨h1, ht.2⟩
    cases top
    · simp only [Bool.false_eq_true, if_false] at h2
      exact Or.inr h2.ne'
    · simp only [if_true] at h2
      exact Or.inr h2.ne

/-- No velocity of a tangle in standard position is parallel to the `y`-axis. -/
theorem IsStd.deriv_ne {T : TangleB a 0} {z₀ : ℝ} {L R : List Bool}
    {g : Option (Gen RibbonCat.sig)} (h : T.IsStd z₀ L R g) (i : Fin a) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (deriv (T.arc i) t).1 ≠ 0 ∨ (deriv (T.arc i) t).2.2 ≠ 0 := by
  by_cases h1 : i.val < L.length
  · exact Or.inr ((h.left i _ (List.getElem?_eq_getElem h1)).deriv_ne_zero ht)
  by_cases h2 : L.length + nodeArcs g ≤ i.val
  · have h3 : i.val - (L.length + nodeArcs g) < R.length := by
      have := h.length_eq
      have := i.isLt
      omega
    exact Or.inr ((h.right i _ h2 (List.getElem?_eq_getElem h3)).deriv_ne_zero ht)
  have hnode := h.node
  match g, hnode, h2 with
  | none, _, h2 =>
    simp only [nodeArcs] at h2
    omega
  | some (.box b), ⟨hA, hB, hsA, hsB, _⟩, h2 =>
    simp only [nodeArcs] at h2
    rcases Nat.lt_or_ge i.val (L.length + 1) with h4 | h4
    · have e : i = ⟨L.length, hA⟩ := Fin.ext (by simp only; omega)
      subst e
      exact Or.inr (hsA.deriv_ne_zero ht)
    · have e : i = ⟨L.length + 1, hB⟩ := Fin.ext (by simp only; omega)
      subst e
      exact Or.inr (hsB.deriv_ne_zero ht)
  | some (.cup s), ⟨hn, τ, hturn⟩, h2 =>
    simp only [nodeArcs] at h2
    have e : i = ⟨L.length, hn⟩ := Fin.ext (by simp only; omega)
    subst e
    exact hturn.deriv_ne ht
  | some (.cap s), ⟨hn, τ, hturn⟩, h2 =>
    simp only [nodeArcs] at h2
    have e : i = ⟨L.length, hn⟩ := Fin.ext (by simp only; omega)
    subst e
    exact hturn.deriv_ne ht

/-- **One node.**  Two tangles whose diagrams read as the same word of at most one slab, and
which for the empty word have the same word of signs on the bottom line, are isotopic with free
ends. -/
theorem freeEndIsotopic_of_isMorseWord_of_length_le_one {T T' : TangleB a c}
    {w : List (Slab RibbonCat.sig)} (hw : w.length ≤ 1) (h : T.IsMorseWord w)
    (h' : T'.IsMorseWord w) (hb : w = [] → T.botWord = T'.botWord) : T.FreeEndIsotopic T' := by
  match w, hw with
  | [], _ => exact freeEndIsotopic_of_isMorseWord_nil h h' (hb rfl)
  | [s], _ =>
    obtain ⟨z₀, x₀, h1⟩ := h.exists_isOneNode
    have hc : c = 0 := h1.eq_zero
    subst hc
    obtain ⟨T₁, z₁, hr, hs⟩ := h.exists_isStd
    obtain ⟨T₁', z₁', hr', hs'⟩ := h'.exists_isStd
    exact hr.fixedEndIsotopic.isotopic.freeEndIsotopic.trans
      ((hs.freeEndIsotopic hs').trans hr'.fixedEndIsotopic.isotopic.freeEndIsotopic.symm)

end TangleB

namespace FramedTangleB

variable {a c : ℕ}

/-- **One node, framed.**  Two framed tangles with the blackboard framing whose diagrams read as
the same word of at most one slab, and which for the empty word have the same word of signs on
the bottom line, are isotopic with free ends. -/
theorem freeEndIsotopic_of_isMorseWord_of_length_le_one {T T' : FramedTangleB a c}
    (hT : T.IsBlackboard) (hT' : T'.IsBlackboard) {w : List (Slab TangleB.RibbonCat.sig)}
    (hw : w.length ≤ 1) (h : T.toTangleB.IsMorseWord w) (h' : T'.toTangleB.IsMorseWord w)
    (hb : w = [] → T.botWord = T'.botWord) : T.FreeEndIsotopic T' := by
  match w, hw with
  | [], _ => exact freeEndIsotopic_of_isMorseWord_nil hT hT' h h' (hb rfl)
  | [s], _ =>
    obtain ⟨z₀, x₀, h1⟩ := h.exists_isOneNode
    have hc : c = 0 := h1.eq_zero
    subst hc
    obtain ⟨T₁, z₁, hr, hs⟩ := h.exists_isStd
    obtain ⟨T₁', z₁', hr', hs'⟩ := h'.exists_isStd
    have hv := fun i t ht => hs.deriv_ne i (t := t) ht
    have hv' := fun i t ht => hs'.deriv_ne i (t := t) ht
    have hB : (blackboard T₁ hv fun j => j.elim0).IsBlackboard :=
      ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
    have hB' : (blackboard T₁' hv' fun j => j.elim0).IsBlackboard :=
      ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
    have e : T.IsReparam (blackboard T₁ hv fun j => j.elim0) :=
      isReparam_of_isBlackboard hT hB hr
    have e' : T'.IsReparam (blackboard T₁' hv' fun j => j.elim0) :=
      isReparam_of_isBlackboard hT' hB' hr'
    exact e.fixedEndIsotopic.isotopic.freeEndIsotopic.trans
      ((freeEndIsotopic_of_isStd hB hB' hs hs').trans
        e'.fixedEndIsotopic.isotopic.freeEndIsotopic.symm)

/-- **One node, framed, for tangles of different types.**  Let `T` and `S` be framed tangles
with the blackboard framing whose diagrams read as the same word of at most one slab, and which
for the empty word have the same word of signs on the bottom line.  Then `T` and `S` have the
same numbers of components, and `T` is isotopic with free ends to a framed tangle with the
blackboard framing in the box of `S` and with the oriented image of `S`. -/
theorem exists_freeEndIsotopic_of_isMorseWord {a' c' : ℕ} {T : FramedTangleB a c}
    {S : FramedTangleB a' c'} (hT : T.IsBlackboard) (hS : S.IsBlackboard)
    {w : List (Slab TangleB.RibbonCat.sig)} (hw : w.length ≤ 1)
    (h : T.toTangleB.IsMorseWord w) (h' : S.toTangleB.IsMorseWord w)
    (hb : w = [] → T.botWord = S.botWord) :
    ∃ T' : FramedTangleB a c, T.FreeEndIsotopic T' ∧ T'.IsBlackboard ∧ T'.width = S.width ∧
      T'.height = S.height ∧ T'.toTangleB.orientedCarrier = S.toTangleB.orientedCarrier := by
  obtain ⟨rfl, rfl⟩ := TangleB.IsMorseWord.components_eq hw h h' hb
  exact ⟨S, freeEndIsotopic_of_isMorseWord_of_length_le_one hT hS hw h h' hb, hS, rfl, rfl, rfl⟩

/-- **One node, for classes.**  Two framed tangles with the blackboard framing and the same end
words whose diagrams read as the same word of at most one slab, and which for the empty word
have the same word of signs on the bottom line, have the same class. -/
theorem mk_eq_mk_of_isMorseWord {a' c' : ℕ} {T : FramedTangleB a c} {S : FramedTangleB a' c'}
    (hT : T.IsBlackboard) (hS : S.IsBlackboard) {w : List (Slab TangleB.RibbonCat.sig)}
    (hw : w.length ≤ 1) (h : T.toTangleB.IsMorseWord w) (h' : S.toTangleB.IsMorseWord w)
    (hb : w = [] → T.botWord = S.botWord) {u v : List Bool} (hTe : T.HasEnds u v)
    (hSe : S.HasEnds u v) : TangleB.FramedHom.mk T hTe = TangleB.FramedHom.mk S hSe := by
  obtain ⟨rfl, rfl⟩ := TangleB.IsMorseWord.components_eq hw h h' hb
  exact Quot.sound ⟨a, c, T, S, rfl, rfl,
    freeEndIsotopic_of_isMorseWord_of_length_le_one hT hS hw h h' hb⟩

end FramedTangleB
