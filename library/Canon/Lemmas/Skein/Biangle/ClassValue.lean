/-
The biangle invariant of a class of framed tangles.
-/
import Canon.Lemmas.Skein.Biangle.Calculus
import Canon.Lemmas.Skein.Biangle.RibbonModel
import Canon.Lemmas.Tangle.Ribbon.WordTops

/-!
# The biangle invariant of a class of framed tangles

Let `G` be the operations of stacking and of juxtaposition on the classes of framed tangles in a
box (`TangleB.FramedHom.Stacking`).  Every class is the class of a word of slabs, and two words
with the same class have the same morphism in the presented ribbon category, hence the same
biangle invariant.  So the biangle invariant is a function of the class.

## Main definitions

* `Skein.Biangle.classEval G w b f s t`: the biangle invariant of the class `f` of framed
  tangles for the states `s` of the ends on the bottom line and `t` of the ends on the top line.

## Main results

* `Skein.Biangle.classEval_wordClass`: the invariant of the class of a word of slabs is the
  invariant of the picture of the word.
* `Skein.Biangle.classEval_comp`: the invariant of a composite is the sum, over the states of
  the middle line, of the products of the invariants of the two classes.
* `Skein.Biangle.classEval_tensor`: the invariant of a tensor product is the product of the
  invariants.
* `Skein.Biangle.classEval_eq_of_ofSlabs_eq`: the invariant does not see the signs of the
  strands, only the picture of a word.
-/

open Autonomous.WordCat TangleB

noncomputable section

namespace Skein

namespace Biangle

variable {R : Type*} [CommRing R]

/-- The biangle invariant of a class of framed tangles from the sign word `v` to the sign word
`v'`: the invariant of the picture of a word of slabs of the class, for a state `s` of the
length of `v`, and zero for the other states `s`. -/
def classEval (G : FramedHom.Stacking) (w : Rˣ) (b : Bool) {v v' : List Bool}
    (f : FramedHom v v') (s t : List ℤˣ) : R :=
  if s.length = v.length then eval w (ofSlabs b (G.exists_wordClass_eq f).choose) s t else 0

variable (G : FramedHom.Stacking) (w : Rˣ) (b : Bool)

/-- The picture of a concatenation of words is the concatenation of their pictures. -/
theorem ofSlabs_append (W W' : List (Slab RibbonCat.sig)) :
    ofSlabs b (W ++ W') = ofSlabs b W ++ ofSlabs b W' :=
  List.map_append

/-- The invariant of a class vanishes unless the first state has the length of the source. -/
theorem classEval_of_length_ne {v v' : List Bool} (f : FramedHom v v') (s t : List ℤˣ)
    (hs : s.length ≠ v.length) : classEval (R := R) G w b f s t = 0 :=
  if_neg hs

/-- **The invariant of the class of a word of slabs is the invariant of the picture of the
word.** -/
theorem classEval_wordClass {v v' : List Bool} (W : List (Slab RibbonCat.sig))
    (h : IsPath v W v') (s t : List ℤˣ) (hs : s.length = v.length) :
    classEval (R := R) G w b (G.wordClass W h) s t = eval w (ofSlabs b W) s t := by
  rw [classEval, if_pos hs]
  obtain ⟨h₀, e⟩ := (G.exists_wordClass_eq (G.wordClass W h)).choose_spec
  exact eval_ofSlabs_eq_of_ofWord_eq w b _ W h₀ h (G.ofWord_eq_of_wordClass_eq _ _ h₀ h e) s t hs

/-- The invariant of the class of a slab is the invariant of its slice. -/
theorem classEval_slabClass (x : Slab RibbonCat.sig) (s t : List ℤˣ)
    (hs : s.length = x.src.length) :
    classEval (R := R) G w b (G.slabClass x) s t = eval w [ofSlab b x] s t := by
  have h : IsPath x.src [x] x.tgt := ⟨rfl, rfl⟩
  rw [← G.wordClass_singleton x h, classEval_wordClass G w b [x] h s t hs]
  rfl

/-- The invariant of the class of the vertical strands is `1` on equal states and `0` on
different states. -/
theorem classEval_strands (v : List Bool) (s t : List ℤˣ) (hs : s.length = v.length) :
    classEval (R := R) G w b (FramedHom.strands v) s t = if s = t then 1 else 0 := by
  have h : IsPath (S := RibbonCat.sig) v [] v := rfl
  rw [← G.wordClass_nil v h, classEval_wordClass G w b [] h s t hs, ofSlabs_nil, eval_nil]

/-- The invariant of a class vanishes unless the states have the lengths of the source and of
the target. -/
theorem length_eq_of_classEval_ne_zero {v v' : List Bool} (f : FramedHom v v') (s t : List ℤˣ)
    (h : classEval (R := R) G w b f s t ≠ 0) : s.length = v.length ∧ t.length = v'.length := by
  have hs : s.length = v.length := by
    by_contra hs
    exact h (classEval_of_length_ne G w b f s t hs)
  refine ⟨hs, ?_⟩
  obtain ⟨W, hW, rfl⟩ := G.exists_wordClass_eq f
  rw [classEval_wordClass G w b W hW s t hs] at h
  have h1 := length_eq_of_eval_ne_zero w _ s t h
  have h2 := shift_ofSlabs b W hW
  omega

/-- The invariant of a class vanishes unless the two states have the same sum. -/
theorem sum_eq_of_classEval_ne_zero {v v' : List Bool} (f : FramedHom v v') (s t : List ℤˣ)
    (h : classEval (R := R) G w b f s t ≠ 0) :
    (s.map fun ε : ℤˣ => (ε : ℤ)).sum = (t.map fun ε : ℤˣ => (ε : ℤ)).sum := by
  have hs := (length_eq_of_classEval_ne_zero G w b f s t h).1
  obtain ⟨W, hW, rfl⟩ := G.exists_wordClass_eq f
  rw [classEval_wordClass G w b W hW s t hs] at h
  exact sum_eq_of_eval_ne_zero w _ s t h

/-- **The state sum of a composite.**  The invariant of the composite of two classes is the sum,
over the states of the middle line, of the products of their invariants. -/
theorem classEval_comp {u v v' : List Bool} (f : FramedHom u v) (g : FramedHom v v')
    (s t : List ℤˣ) :
    classEval (R := R) G w b (G.comp f g) s t =
      ∑ᶠ x, classEval G w b f s x * classEval G w b g x t := by
  by_cases hs : s.length = u.length
  · obtain ⟨W, hW, rfl⟩ := G.exists_wordClass_eq f
    obtain ⟨W', hW', rfl⟩ := G.exists_wordClass_eq g
    rw [← G.wordClass_append hW hW', classEval_wordClass G w b _ _ s t hs, ofSlabs_append,
      eval_append_finsum]
    refine finsum_congr fun x => ?_
    rw [classEval_wordClass G w b W hW s x hs]
    by_cases hx : x.length = v.length
    · rw [classEval_wordClass G w b W' hW' x t hx]
    · rw [classEval_of_length_ne G w b _ x t hx, mul_zero]
      by_contra h0
      have h1 := length_eq_of_eval_ne_zero w _ s x (left_ne_zero_of_mul h0)
      have h2 := shift_ofSlabs b W hW
      omega
  · rw [classEval_of_length_ne G w b _ s t hs]
    refine (finsum_eq_zero_of_forall_eq_zero fun x => ?_).symm
    rw [classEval_of_length_ne G w b f s x hs, zero_mul]

/-- The picture of a word does not change when passive strands are added on the right. -/
theorem ofSlabs_map_addRight (Z : List Bool) (W : List (Slab RibbonCat.sig)) :
    ofSlabs b (W.map (Slab.addRight Z)) = ofSlabs b W := by
  simp [ofSlabs, ofSlab, Slab.addRight, Function.comp_def]

/-- Passive strands added on the left of a word are through strands below its picture. -/
theorem ofSlabs_map_addLeft (Z : List Bool) (W : List (Slab RibbonCat.sig)) :
    ofSlabs b (W.map (Slab.addLeft Z)) = raise Z.length (ofSlabs b W) := by
  simp [ofSlabs, ofSlab, Slab.addLeft, raise, Function.comp_def, Nat.add_comm]

/-- The tensor product of the classes of two words is the class of the first word, with the
source of the second on its right, followed by the second word, with the target of the first on
its left. -/
theorem tensor_wordClass {u v x z : List Bool} (W W' : List (Slab RibbonCat.sig))
    (h : IsPath u W v) (h' : IsPath x W' z) :
    G.tensor (G.wordClass W h) (G.wordClass W' h') =
      G.wordClass (W.map (Slab.addRight x) ++ W'.map (Slab.addLeft v))
        ((h.addRight x).append (h'.addLeft v)) := by
  have h1 : G.wordClass (W.map (Slab.addRight x)) (h.addRight x) =
      G.tensor (G.wordClass W h) (FramedHom.strands x) := G.model.path_addRight x h _
  have h2 : G.wordClass (W'.map (Slab.addLeft v)) (h'.addLeft v) =
      G.tensor (FramedHom.strands v) (G.wordClass W' h') := G.model.path_addLeft v h' _
  rw [G.wordClass_append (h.addRight x) (h'.addLeft v), h1, h2, ← G.tensor_comp, G.comp_strands,
    G.strands_comp]

/-- **The invariant of a tensor product is the product of the invariants**, for states of the
first class of the lengths of its source and of its target. -/
theorem classEval_tensor {u v x z : List Bool} (f : FramedHom u v) (g : FramedHom x z)
    (s t s' t' : List ℤˣ) (hs : s.length = u.length) (ht : t.length = v.length) :
    classEval (R := R) G w b (G.tensor f g) (s ++ s') (t ++ t') =
      classEval G w b f s t * classEval G w b g s' t' := by
  by_cases hs' : s'.length = x.length
  · obtain ⟨W, hW, rfl⟩ := G.exists_wordClass_eq f
    obtain ⟨W', hW', rfl⟩ := G.exists_wordClass_eq g
    have hss : (s ++ s').length = (u ++ x).length := by
      rw [List.length_append, List.length_append, hs, hs']
    rw [tensor_wordClass G W W' hW hW', classEval_wordClass G w b _ _ _ _ hss,
      classEval_wordClass G w b W hW s t hs, classEval_wordClass G w b W' hW' s' t' hs',
      ofSlabs_append, ofSlabs_map_addRight, ofSlabs_map_addLeft, ← ht]
    refine eval_append_raise w _ _ s t s' t' ?_ ?_
    · rw [hs]
      exact fits_ofSlabs b W hW
    · rw [hs, ht]
      exact shift_ofSlabs b W hW
  · rw [classEval_of_length_ne G w b g s' t' hs', mul_zero]
    refine classEval_of_length_ne G w b _ _ _ ?_
    rw [List.length_append, List.length_append, hs]
    omega

/-- **The invariant does not see the signs of the strands.**  Two words of slabs with the same
picture, between sign words of the same lengths, have classes with the same invariant. -/
theorem classEval_eq_of_ofSlabs_eq {u u' v v' : List Bool} {W W' : List (Slab RibbonCat.sig)}
    (h : IsPath u W u') (h' : IsPath v W' v') (hl : u.length = v.length)
    (e : ofSlabs b W = ofSlabs b W') (s t : List ℤˣ) :
    classEval (R := R) G w b (G.wordClass W h) s t = classEval G w b (G.wordClass W' h') s t := by
  by_cases hs : s.length = u.length
  · rw [classEval_wordClass G w b W h s t hs, classEval_wordClass G w b W' h' s t (hs.trans hl), e]
  · rw [classEval_of_length_ne G w b _ s t hs,
      classEval_of_length_ne G w b _ s t fun h0 => hs (h0.trans hl.symm)]

end Biangle

end Skein
