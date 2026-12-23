/-
Words of slabs and classes of framed tangles: every class is the class of a word, and words with
the same class give the same morphism of the ribbon category.
-/
import Canon.Lemmas.Tangle.BoardInvariance
import Canon.Lemmas.Tangle.MarkSum
import Canon.Lemmas.Tangle.MorseNormal
import Canon.Lemmas.Tangle.Ribbon.MarkedWordClass
import Canon.Lemmas.Tangle.Ribbon.WordClassBlackboard
import Canon.Lemmas.Tangle.WordIsotopy
import Canon.Lemmas.Tangle.WordStack

/-!
# Words and classes of framed tangles

Let `G` be the operations of stacking and of juxtaposition on the classes of framed tangles
(`TangleB.FramedHom.Stacking`), and let `G.wordClass W h` be the class of a typed word `W` of
slabs.

* `TangleB.FramedHom.Stacking.exists_wordClass_eq`: every class of framed tangles is the class
  of a word. A framed tangle of the class is moved, with free ends, to one whose diagram reads
  a word; marks are put on the diagram so that their multiplicities make up the difference
  between the framing and the blackboard framing, and the word read with the marks has the
  class of the tangle.
* `TangleB.FramedHom.Stacking.ofWord_eq_of_wordClass_eq`: two words with the same class give
  the same morphism of the presented ribbon category. The words are realised by framed tangles
  in the blackboard framing, which are isotopic with free ends.
-/

open Set CategoryTheory Autonomous.WordCat

namespace TangleB

variable {a c : ℕ}

namespace FramedHom.Stacking

/-- **Every class of framed tangles is the class of a word.** For every class `f` of framed
tangles from `v` to `w` there is a typed word of slabs from `v` to `w` whose class is `f`. -/
theorem exists_wordClass_eq (G : FramedHom.Stacking) {v w : List Bool} (f : FramedHom v w) :
    ∃ (W : List (Slab RibbonCat.sig)) (h : IsPath v W w), G.wordClass W h = f := by
  obtain ⟨a, c, T, hf⟩ := f.exists_isClassOf
  obtain ⟨T', hiso, hv, -, W₀, hW₀⟩ := T.exists_freeEndIsotopic_isMorseWord
  have hf' : f.IsClassOf T' := hf.of_freeEndIsotopic hiso
  obtain ⟨hT', rfl⟩ := hf'
  choose kf hkf using T'.exists_int_framingNumber
  choose ks hks using T'.exists_int_selfLinking
  choose kb hkb using exists_int_boardNumber T'.toTangleB
  obtain ⟨M, W, hnd, hdom, hsum, hW⟩ :=
    hW₀.exists_marks (Sum.elim (fun i => kf i - kb (Sum.inl i)) fun j => ks j - kb (Sum.inr j))
  obtain ⟨rfl, rfl⟩ := hT'
  have hp : IsPath T'.botWord W T'.topWord := hW.isPath_botWord_topWord
  refine ⟨W, hp, ((G.isClassOf_wordClass hv hnd hdom hW (fun i => ?_) (fun j => ?_) hp).eq
    (FramedHom.isClassOf_mk T' ⟨rfl, rfl⟩))⟩
  · rw [hsum, hkf, hkb]
    simp
  · rw [hsum, hks, hkb]
    simp

/-- **Words with the same class give the same morphism of the ribbon category.** -/
theorem ofWord_eq_of_wordClass_eq (G : FramedHom.Stacking) {v w : List Bool}
    (W W' : List (Slab RibbonCat.sig)) (h : IsPath v W w) (h' : IsPath v W' w)
    (e : G.wordClass W h = G.wordClass W' h') :
    RibbonCat.ofWord W h = RibbonCat.ofWord W' h' := by
  obtain ⟨a, c, T, hbb, hv, hT, hW⟩ := exists_isMorseWord_of_isPath W h
  obtain ⟨a', c', T', hbb', hv', hT', hW'⟩ := exists_isMorseWord_of_isPath W' h'
  have key : ∀ {a c : ℕ} {T : FramedTangleB a c} {W : List (Slab RibbonCat.sig)}
      (h : IsPath v W w), T.IsBlackboard → T.toTangleB.HasVerticalEnds → T.HasEnds v w →
      T.toTangleB.IsMorseWord W → (G.wordClass W h).IsClassOf T := by
    intro a c T W h hbb hv hT hW
    obtain ⟨rfl, rfl⟩ := hT
    exact G.isClassOf_wordClass_of_isBlackboard hbb hv hW
  have h1 := key h hbb hv hT hW
  have h2 := key h' hbb' hv' hT' hW'
  rw [← e] at h2
  obtain ⟨rfl, rfl⟩ := h1.components h2
  exact (h1.freeEndIsotopic h2).ofWord_eq hbb hbb' hv hv' hW hW' h h'

end FramedHom.Stacking

end TangleB
