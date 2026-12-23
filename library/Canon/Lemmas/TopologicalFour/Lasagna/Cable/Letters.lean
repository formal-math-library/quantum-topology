/-
Crossings, caps and cups as classes of tangle complexes; slides of caps and cups through words.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.LetterMoves
import Canon.Lemmas.BarNatan.JonesWenzl.CrossingCapMoves
import Canon.Lemmas.TopologicalFour.Lasagna.Cable.CupMoves
import Canon.Lemmas.TopologicalFour.Lasagna.Cable.TangleClasses

/-!
# Caps and cups through words of crossings

The crossing of the strands `i`, `i + 1` of one kind and its inverse satisfy the braid relations
as classes of complexes; caps and cups pass them by the moves of `BarNatan.TwistSlide.Slide`.

## Main definitions

* `TopologicalFour.TangleClass.letter`, `TopologicalFour.TangleClass.letterInv`: the crossings.
* `TopologicalFour.TangleClass.word`, `TopologicalFour.TangleClass.wordInv`: the complexes of a
  word and of its inverse.
* `TopologicalFour.TangleClass.cap`, `TopologicalFour.TangleClass.cup`: a cap and a cup.

## Main results

* `TopologicalFour.TangleClass.cap_comp_word`, `TopologicalFour.TangleClass.cap_comp_wordInv`,
  `TopologicalFour.TangleClass.word_comp_cup`, `TopologicalFour.TangleClass.wordInv_comp_cup`:
  slides are equalities of classes.
-/

open CategoryTheory BarNatan

noncomputable section

namespace TopologicalFour

open TemperleyLiebB (Diagram)

namespace TangleClass

variable {R : Type} [CommRing R] {N M a b c : ℕ}

/-- The class in `TopologicalFour.TangleClass` of a class of the monoid of stacks. -/
def ofStack : StackClass R N → TangleClass R N N :=
  Quotient.map (fun X => ⟨X.1, X.2⟩) fun _ _ e => e

/-- It is multiplicative. -/
theorem ofStack_mul (x y : StackClass R N) : ofStack (x * y) = (ofStack x).comp (ofStack y) := by
  induction x using Quotient.ind
  induction y using Quotient.ind
  rfl

/-- It respects the identity. -/
theorem ofStack_one : ofStack (1 : StackClass R N) = one N :=
  rfl

variable (R)

/-- The crossing of the strands `i`, `i + 1`, the identity in degree `0` and the generator in
degree `-1`; the identity when `i` is out of range. -/
def letter (N i : ℕ) : TangleClass R N N :=
  if h : i < N - 1 then ofStack (StackClass.mk (signedLetter R (⟨i, h⟩, true))) else one N

/-- The inverse crossing, the identity in degree `0` and the generator in degree `1`. -/
def letterInv (N i : ℕ) : TangleClass R N N :=
  if h : i < N - 1 then ofStack (StackClass.mk (signedLetter R (⟨i, h⟩, false))) else one N

/-- The complex of a word of crossings, the first letter on top. -/
def word (N : ℕ) : List ℕ → TangleClass R N N
  | [] => one N
  | x :: w => (letter R N x).comp (word N w)

/-- The complex of the inverse of a word of crossings. -/
def wordInv (N : ℕ) : List ℕ → TangleClass R N N
  | [] => one N
  | x :: w => (wordInv N w).comp (letterInv R N x)

/-- The cap at `i`, `i + 1` of `N` bottom points; at the last place when `i` is out of range. -/
def cap (h : M + 2 = N) (i : ℕ) : TangleClass R N M :=
  h ▸ diag (Diagram.capAt (min i M) (min_le_right _ _))

/-- The cup at `i`, `i + 1` of `N` top points; at the last place when `i` is out of range. -/
def cup (h : M + 2 = N) (i : ℕ) : TangleClass R M N :=
  h ▸ diag (Diagram.capAt (min i M) (min_le_right _ _)).flip

variable {R}

/-- The complex of a crossing of either kind is bounded above. -/
theorem boundedAbove_signedCrossing (i : ℕ) (h : i + 1 < N) (o : Bool) (s : ℤ) {p q : ℤ}
    (hpq : (ComplexShape.up ℤ).Rel p q) : boundedAbove (signedCrossing R i h o s hpq) :=
  boundedAbove_twoTermOf _ hpq

/-- The complex of a cap. -/
theorem cap_eq_mk {i : ℕ} (hi : i + 1 < M + 2) :
    cap R (rfl : M + 2 = M + 2) i =
      mk (oneSummand (ComplexShape.up ℤ) 0 (capObj R i hi 0)) (boundedAbove_oneSummand 0 _) := by
  have e : min i M = i := min_eq_left (by omega)
  refine mk_congr ⟨diagramIsoOneSummand _ ≪≫ oneSummandMapIso 0 (eqToIso ?_)⟩
  simp only [e]
  rfl

/-- The complex of a cup. -/
theorem cup_eq_mk {i : ℕ} (hi : i + 1 < M + 2) :
    cup R (rfl : M + 2 = M + 2) i =
      mk (oneSummand (ComplexShape.up ℤ) 0 (cupObj R i hi 0)) (boundedAbove_oneSummand 0 _) := by
  have e : min i M = i := min_eq_left (by omega)
  refine mk_congr ⟨diagramIsoOneSummand _ ≪≫ oneSummandMapIso 0 (eqToIso ?_)⟩
  simp only [e]
  rfl

/-- The complex of a crossing. -/
theorem letter_eq_mk {i : ℕ} (hi : i + 1 < N) :
    letter R N i = mk (signedCrossing R i hi true (-1)
      (show (ComplexShape.up ℤ).Rel (-1) 0 by simp))
      (boundedAbove_signedCrossing i hi true (-1) _) := by
  rw [letter, dif_pos (by omega : i < N - 1)]
  rfl

/-- The complex of an inverse crossing. -/
theorem letterInv_eq_mk {i : ℕ} (hi : i + 1 < N) :
    letterInv R N i = mk (signedCrossing R i hi false 0
      (show (ComplexShape.up ℤ).Rel 0 1 by simp))
      (boundedAbove_signedCrossing i hi false 0 _) := by
  rw [letterInv, dif_pos (by omega : i < N - 1)]
  rfl

/-- A crossing cancels its inverse. -/
@[simp]
theorem letter_comp_letterInv (i : ℕ) : (letter R N i).comp (letterInv R N i) = one N := by
  unfold letter letterInv
  split_ifs with h
  · rw [← ofStack_mul]
    exact congrArg ofStack (signedLetter_cancel (R := R) ⟨i, h⟩ true)
  · exact one_comp _

/-- An inverse crossing cancels its crossing. -/
@[simp]
theorem letterInv_comp_letter (i : ℕ) : (letterInv R N i).comp (letter R N i) = one N := by
  unfold letter letterInv
  split_ifs with h
  · rw [← ofStack_mul]
    exact congrArg ofStack (signedLetter_cancel (R := R) ⟨i, h⟩ false)
  · exact one_comp _

/-- Far crossings commute. -/
theorem letter_comm {i j : ℕ} (h : i + 1 < j ∨ j + 1 < i) :
    (letter R N i).comp (letter R N j) = (letter R N j).comp (letter R N i) := by
  unfold letter
  split_ifs with hi hj <;> try simp
  rw [← ofStack_mul, ← ofStack_mul]
  rcases h with h | h
  · exact congrArg ofStack (commute_signedLetter (i := ⟨j, hj⟩) (j := ⟨i, hi⟩) h).eq
  · exact congrArg ofStack (commute_signedLetter (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) h).eq.symm

/-- The braid relation. -/
theorem letter_braid {i : ℕ} (h : i + 2 < N) :
    ((letter R N i).comp (letter R N (i + 1))).comp (letter R N i) =
      ((letter R N (i + 1)).comp (letter R N i)).comp (letter R N (i + 1)) := by
  rw [letter, letter, dif_pos (by omega : i < N - 1), dif_pos (by omega : i + 1 < N - 1),
    ← ofStack_mul, ← ofStack_mul, ← ofStack_mul, ← ofStack_mul,
    signedLetter_braid ⟨i, _⟩ ⟨i + 1, _⟩ rfl]

/-- A word of a concatenation. -/
theorem word_append (u v : List ℕ) : word R N (u ++ v) = (word R N u).comp (word R N v) := by
  induction u with
  | nil => exact (one_comp _).symm
  | cons x u ih => rw [List.cons_append, word, word, ih, comp_assoc]

/-- The inverse of a concatenation. -/
theorem wordInv_append (u v : List ℕ) :
    wordInv R N (u ++ v) = (wordInv R N v).comp (wordInv R N u) := by
  induction u with
  | nil => exact (comp_one _).symm
  | cons x u ih => rw [List.cons_append, wordInv, wordInv, ih, comp_assoc]

/-- A word cancels its inverse. -/
@[simp]
theorem word_comp_wordInv (w : List ℕ) : (word R N w).comp (wordInv R N w) = one N := by
  induction w with
  | nil => exact one_comp _
  | cons x w ih =>
    rw [word, wordInv, comp_assoc, ← comp_assoc (word R N w), ih, one_comp, letter_comp_letterInv]

/-- The inverse of a word cancels it. -/
@[simp]
theorem wordInv_comp_word (w : List ℕ) : (wordInv R N w).comp (word R N w) = one N := by
  induction w with
  | nil => exact one_comp _
  | cons x w ih =>
    rw [word, wordInv, comp_assoc, ← comp_assoc (letterInv R N x), letterInv_comp_letter,
      one_comp, ih]

/-- Far equivalent words have one class. -/
theorem word_farEquiv {w w' : List ℕ} (h : TwistSlide.FarEquiv w w') :
    word R N w = word R N w' := by
  induction h with
  | refl => rfl
  | @swap u v j l h =>
    simp only [word_append, word, ← comp_assoc (letter R N j), ← comp_assoc (letter R N l),
      letter_comm h]
  | trans _ _ e₁ e₂ => exact e₁.trans e₂

/-- Far equivalent words stay so when read backwards. -/
theorem farEquiv_reverse {w w' : List ℕ} (h : TwistSlide.FarEquiv w w') :
    TwistSlide.FarEquiv w.reverse w'.reverse := by
  induction h with
  | refl => exact .refl _
  | swap u v hjl => simpa using TwistSlide.FarEquiv.swap v.reverse u.reverse hjl.symm
  | trans _ _ a b => exact a.trans b

/-! ### A cap on one or two crossings -/

/-- A crossing left of a cap. -/
theorem cap_comp_letter_left (h : M + 2 = N) {i j : ℕ} (hi : i + 1 < N) (hj : j + 1 < i) :
    (cap R h i).comp (letter R N j) = (letter R M j).comp (cap R h i) := by
  subst h
  rw [cap_eq_mk hi, letter_eq_mk (i := j) (by omega), letter_eq_mk (i := j) (N := M) (by omega),
    mk_comp_mk, mk_comp_mk]
  exact mk_congr (nonempty_stackComplex_farCap (R := R) (Or.inl rfl) hi (by omega)
    (show j + 1 < M + 2 - 2 by omega) (Or.inl ⟨hj, rfl⟩) true (-1) _ 0 0 _ _)

/-- A crossing right of a cap. -/
theorem cap_comp_letter_right (h : M + 2 = N) {i j : ℕ} (hi : i + 1 < j) (hj : j + 1 < N) :
    (cap R h i).comp (letter R N j) = (letter R M (j - 2)).comp (cap R h i) := by
  subst h
  rw [cap_eq_mk (i := i) (by omega), letter_eq_mk hj, letter_eq_mk (i := j - 2) (N := M) (by omega),
    mk_comp_mk, mk_comp_mk]
  exact mk_congr (nonempty_stackComplex_farCap (R := R) (Or.inl rfl) (show i + 1 < M + 2 by omega)
    hj (show j - 2 + 1 < M + 2 - 2 by omega) (Or.inr ⟨hi, by omega⟩) true (-1) _ 0 0 _ _)

/-- The kink under a cap. -/
theorem cap_comp_letter_self (h : M + 2 = N) {i : ℕ} (hi : i + 1 < N) :
    (cap R h i).comp (letter R N i) = shift (-1) (-2) (cap R h i) := by
  subst h
  rw [cap_eq_mk hi, letter_eq_mk hi, mk_comp_mk, capObj, mk_oneSummand, shift_zero,
    ← mk_oneSummand]
  exact mk_eq_mk.2 (nonempty_kink_oneSummand (R := R) (Or.inl rfl) true (-1) _ hi _ rfl rfl)

/-- The pair move under a cap. -/
theorem cap_comp_letter_pair (h : M + 2 = N) {i j : ℕ} (hi : i + 1 < N) (hj : j + 1 < N)
    (hij : j + 1 = i ∨ i + 1 = j) :
    (cap R h i).comp ((letter R N j).comp (letter R N i)) = shift (-1) (-1) (cap R h j) := by
  subst h
  rw [cap_eq_mk hi, cap_eq_mk hj, letter_eq_mk hi, letter_eq_mk hj, mk_comp_mk, mk_comp_mk]
  conv_rhs => rw [capObj, mk_oneSummand, shift_shift, ← mk_oneSummand]
  exact mk_eq_mk.2 (nonempty_pairMove_oneSummand (R := R) (Or.inl rfl) true (-1) _ hi hj hij _ _
    (by norm_num) (by norm_num))

/-! ### A cup under one or two crossings -/

/-- A crossing left of a cup. -/
theorem letter_comp_cup_left (h : M + 2 = N) {i j : ℕ} (hi : i + 1 < N) (hj : j + 1 < i) :
    (letter R N j).comp (cup R h i) = (cup R h i).comp (letter R M j) := by
  subst h
  rw [cup_eq_mk hi, letter_eq_mk (i := j) (by omega), letter_eq_mk (i := j) (N := M) (by omega),
    mk_comp_mk, mk_comp_mk]
  exact mk_congr (nonempty_stackComplex_farCup (R := R) (Or.inl rfl) hi (by omega)
    (show j + 1 < M + 2 - 2 by omega) (Or.inl ⟨hj, rfl⟩) true (-1) _ 0 0 _ _)

/-- A crossing right of a cup. -/
theorem letter_comp_cup_right (h : M + 2 = N) {i j : ℕ} (hi : i + 1 < j) (hj : j + 1 < N) :
    (letter R N j).comp (cup R h i) = (cup R h i).comp (letter R M (j - 2)) := by
  subst h
  rw [cup_eq_mk (i := i) (by omega), letter_eq_mk hj, letter_eq_mk (i := j - 2) (N := M) (by omega),
    mk_comp_mk, mk_comp_mk]
  exact mk_congr (nonempty_stackComplex_farCup (R := R) (Or.inl rfl) (show i + 1 < M + 2 by omega)
    hj (show j - 2 + 1 < M + 2 - 2 by omega) (Or.inr ⟨hi, by omega⟩) true (-1) _ 0 0 _ _)

/-- The kink above a cup. -/
theorem letter_comp_cup_self (h : M + 2 = N) {i : ℕ} (hi : i + 1 < N) :
    (letter R N i).comp (cup R h i) = shift (-1) (-2) (cup R h i) := by
  subst h
  rw [cup_eq_mk hi, letter_eq_mk hi, mk_comp_mk]
  conv_rhs => rw [cupObj, mk_oneSummand, shift_shift, ← mk_oneSummand]
  exact mk_eq_mk.2 (nonempty_homotopyEquiv_kink_cup (R := R) (Or.inl rfl) true (-1) _ hi _ rfl rfl)

/-- The pair move above a cup. -/
theorem letter_comp_cup_pair (h : M + 2 = N) {i j : ℕ} (hi : i + 1 < N) (hj : j + 1 < N)
    (hij : j + 1 = i ∨ i + 1 = j) :
    ((letter R N i).comp (letter R N j)).comp (cup R h i) = shift (-1) (-1) (cup R h j) := by
  subst h
  rw [cup_eq_mk hi, cup_eq_mk hj, letter_eq_mk hi, letter_eq_mk hj, mk_comp_mk, mk_comp_mk]
  conv_rhs => rw [cupObj, mk_oneSummand, shift_shift, ← mk_oneSummand]
  exact mk_eq_mk.2 (nonempty_cup_pairMove (R := R) hi hj hij true (-1) _ (by norm_num)
    (by norm_num))

/-! ### Slides -/

/-- **A cap slides through a word.** -/
theorem cap_comp_word (h : M + 2 = N) {i j : ℕ} {w w' : List ℕ} {d s : ℕ}
    (hs : TwistSlide.Slide N i w w' j d s) :
    (cap R h i).comp (word R N w) = shift (-(d : ℤ)) (-(s : ℤ)) ((word R M w').comp (cap R h j)) := by
  induction hs with
  | nil => simp [word]
  | farLeft hi hj => simp [word, cap_comp_letter_left h hi hj]
  | farRight hi hj => simp [word, cap_comp_letter_right h hi hj]
  | pair hi hj hij => simp [word, cap_comp_letter_pair h hi hj hij]
  | kink hi => simp [word, cap_comp_letter_self h hi]
  | append _ _ e₁ e₂ =>
    rw [word_append, word_append, ← comp_assoc, e₁, shift_comp, comp_assoc, e₂, comp_shift,
      shift_shift, ← comp_assoc]
    congr 1 <;> push_cast <;> ring
  | far he _ e => rw [word_farEquiv he, e]

/-- **A cap slides through the inverse of a word**, from the other end. -/
theorem cap_comp_wordInv (h : M + 2 = N) {i j : ℕ} {w w' : List ℕ} {d s : ℕ}
    (hs : TwistSlide.Slide N i w w' j d s) :
    (cap R h j).comp (wordInv R N w) = shift (d : ℤ) (s : ℤ) ((wordInv R M w').comp (cap R h i)) := by
  have e := congrArg (fun x => ((wordInv R M w').comp x).comp (wordInv R N w))
    (cap_comp_word (R := R) h hs)
  simp only [comp_assoc, comp_shift, shift_comp, word_comp_wordInv, comp_one] at e
  rw [← comp_assoc (wordInv R M w') (word R M w'), wordInv_comp_word, one_comp] at e
  rw [e, shift_shift]
  simp

/-- **A cup slides up through a word.** -/
theorem word_comp_cup (h : M + 2 = N) {i j : ℕ} {w w' : List ℕ} {d s : ℕ}
    (hs : TwistSlide.Slide N i w w' j d s) :
    (word R N w.reverse).comp (cup R h i) =
      shift (-(d : ℤ)) (-(s : ℤ)) ((cup R h j).comp (word R M w'.reverse)) := by
  induction hs with
  | nil => simp [word]
  | farLeft hi hj => simp [word, letter_comp_cup_left h hi hj]
  | farRight hi hj => simp [word, letter_comp_cup_right h hi hj]
  | pair hi hj hij => simp [word, letter_comp_cup_pair h hi hj hij]
  | kink hi => simp [word, letter_comp_cup_self h hi]
  | append _ _ e₁ e₂ =>
    rw [List.reverse_append, List.reverse_append, word_append, word_append, comp_assoc, e₁,
      comp_shift, ← comp_assoc, e₂, shift_comp, shift_shift, comp_assoc]
    congr 1 <;> push_cast <;> ring
  | far he _ e => rw [word_farEquiv (farEquiv_reverse he), e]

/-- **A cup slides up through the inverse of a word**, from the other end. -/
theorem wordInv_comp_cup (h : M + 2 = N) {i j : ℕ} {w w' : List ℕ} {d s : ℕ}
    (hs : TwistSlide.Slide N i w w' j d s) :
    (wordInv R N w.reverse).comp (cup R h j) =
      shift (d : ℤ) (s : ℤ) ((cup R h i).comp (wordInv R M w'.reverse)) := by
  have e := congrArg (fun x => ((wordInv R N w.reverse).comp x).comp (wordInv R M w'.reverse))
    (word_comp_cup (R := R) h hs)
  simp only [comp_shift, shift_comp] at e
  rw [← comp_assoc (wordInv R N w.reverse) (word R N w.reverse), wordInv_comp_word, one_comp,
    comp_assoc (wordInv R N w.reverse), comp_assoc (cup R h j), word_comp_wordInv, comp_one] at e
  rw [e, shift_shift]
  simp

end TangleClass

end TopologicalFour

end
