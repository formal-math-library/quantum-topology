/-
Support for parenthesized tangles: the points of a tangle in a box on its top and bottom faces are
its end points there, so their numbers are the lengths of the two words of signs; and the
non-associative words in one letter of small length.
-/
import Canon.Tangle.EndWord
import Canon.Tangle.Reparam
import Canon.Topology.Knot.Kontsevich.Word
import Canon.Lemmas.Tangle.EndWord
import Canon.Lemmas.Tangle.WordExamples
import Canon.Lemmas.Tangle.OneOneTangle
import Canon.Lemmas.Tangle.Reparam
import Canon.Lemmas.Tangle.EndInvariants
import Mathlib.Data.Set.Card

open Set

namespace TangleB

variable {a c : ℕ}

/-- Every end point of a tangle is a point of its image. -/
theorem endPoint_mem_carrier (T : TangleB a c) (e : Fin a × Bool) :
    T.endPoint e ∈ T.carrier := by
  refine Or.inl (mem_iUnion.2 ⟨e.1, ?_⟩)
  obtain ⟨i, b⟩ := e
  cases b
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

/-- The points of a tangle on a face of the box are its end points on that face. -/
theorem setOf_mem_carrier_face (T : TangleB a c) (top : Bool) :
    {p | p ∈ T.carrier ∧ p.2.2 = if top then T.height else 0} =
      T.endPoint '' {e | T.IsTopEnd e ↔ top = true} := by
  ext p
  constructor
  · rintro ⟨hp, hz⟩
    have hz' : p.2.2 = 0 ∨ p.2.2 = T.height := by
      cases top
      · exact Or.inl (by simpa using hz)
      · exact Or.inr (by simpa using hz)
    obtain ⟨i, hi | hi⟩ := T.exists_eq_arc_end_of_mem_carrier hp hz'
    · refine ⟨(i, false), ?_, hi.symm⟩
      show T.IsTopEnd (i, false) ↔ top = true
      cases top
      · simp only [Bool.false_eq_true, iff_false]
        rw [T.not_isTopEnd_iff]
        show (T.arc i 0).2.2 = 0
        rw [← hi]
        simpa using hz
      · simp only [iff_true]
        show (T.arc i 0).2.2 = T.height
        rw [← hi]
        simpa using hz
    · refine ⟨(i, true), ?_, hi.symm⟩
      show T.IsTopEnd (i, true) ↔ top = true
      cases top
      · simp only [Bool.false_eq_true, iff_false]
        rw [T.not_isTopEnd_iff]
        show (T.arc i 1).2.2 = 0
        rw [← hi]
        simpa using hz
      · simp only [iff_true]
        show (T.arc i 1).2.2 = T.height
        rw [← hi]
        simpa using hz
  · rintro ⟨e, he, rfl⟩
    refine ⟨T.endPoint_mem_carrier e, ?_⟩
    have he' : T.IsTopEnd e ↔ top = true := he
    cases top
    · simp only [Bool.false_eq_true, iff_false] at he'
      simpa using (T.not_isTopEnd_iff e).1 he'
    · simp only [iff_true] at he'
      exact he'

open Classical in
/-- The number of points of a tangle on a face of the box is the number of letters of the word
of signs of that face. -/
theorem ncard_carrier_face (T : TangleB a c) (top : Bool) :
    Set.ncard {p | p ∈ T.carrier ∧ p.2.2 = if top then T.height else 0} =
      (T.faceWord top).length := by
  rw [T.setOf_mem_carrier_face top, Set.ncard_image_of_injective _ T.endPoint_injective,
    T.length_faceWord top, Set.ncard_eq_toFinset_card']
  congr 1
  ext e
  simp

/-- The number of points of a tangle on the top face of the box is the number of letters of its
top word. -/
theorem ncard_carrier_top (T : TangleB a c) :
    Set.ncard {p | p ∈ T.carrier ∧ p.2.2 = T.height} = T.topWord.length := by
  have h := T.ncard_carrier_face true
  simp only [if_true] at h
  exact h

/-- The number of points of a tangle on the bottom face of the box is the number of letters of
its bottom word. -/
theorem ncard_carrier_bot (T : TangleB a c) :
    Set.ncard {p | p ∈ T.carrier ∧ p.2.2 = 0} = T.botWord.length := by
  have h := T.ncard_carrier_face false
  simp only [Bool.false_eq_true, if_false] at h
  exact h

/-- A tangle with an interval component has infinitely many points at or below the height of its
box. -/
theorem infinite_setOf_mem_carrier_le (T : TangleB a c) (i : Fin a) :
    {p | p ∈ T.carrier ∧ p.2.2 ≤ T.height}.Infinite := by
  have hinj : InjOn (T.arc i) (Ioo (0 : ℝ) 1) := fun t ht t' ht' h =>
    (T.arc_injective i i t (Ioo_subset_Icc_self ht) t' (Ioo_subset_Icc_self ht') h).2
  refine ((Ioo_infinite zero_lt_one).image hinj).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨Or.inl (mem_iUnion.2 ⟨i, t, Ioo_subset_Icc_self ht, rfl⟩), ?_⟩
  obtain ⟨-, -, -, -, -, h⟩ := T.arc_mem_openBox i t ht
  exact h.le

/-- Two parametrised tangles have the same class for the changes of parametrisation exactly when
one is obtained from the other by such a change. -/
theorem quot_mk_isReparam_eq_iff {T T' : TangleB a c} :
    Quot.mk IsReparam T = Quot.mk IsReparam T' ↔ T.IsReparam T' :=
  isReparam_equivalence.quot_mk_eq_iff T T'

/-- The number of points on the top face of a parametrised tangle in the class of `T` is the
number of letters of the top word of `T`. -/
theorem ncard_carrier_top_of_quot_mk_eq {T T' : TangleB a c}
    (h : Quot.mk IsReparam T' = Quot.mk IsReparam T) :
    Set.ncard {p | p ∈ T'.carrier ∧ p.2.2 = T'.height} = T.topWord.length := by
  rw [T'.ncard_carrier_top, (quot_mk_isReparam_eq_iff.1 h).topWord_eq]

/-- The number of points on the bottom face of a parametrised tangle in the class of `T` is the
number of letters of the bottom word of `T`. -/
theorem ncard_carrier_bot_of_quot_mk_eq {T T' : TangleB a c}
    (h : Quot.mk IsReparam T' = Quot.mk IsReparam T) :
    Set.ncard {p | p ∈ T'.carrier ∧ p.2.2 = 0} = T.botWord.length := by
  rw [T'.ncard_carrier_bot, (quot_mk_isReparam_eq_iff.1 h).botWord_eq]

end TangleB

namespace NonAssocWord

variable {α : Type*}

/-- The empty word has no letters. -/
theorem length_one : (1 : NonAssocWord α).length = 0 :=
  rfl

/-- The number of letters of a non-empty word. -/
theorem length_coe (m : FreeMagma α) : length (m : NonAssocWord α) = m.length :=
  rfl

/-- A one-letter word has one letter. -/
theorem length_of (x : α) : (of x).length = 1 :=
  rfl

/-- The number of letters of a product is the sum of the numbers of letters of the factors. -/
theorem length_mul (u v : NonAssocWord α) : (u * v).length = u.length + v.length := by
  refine WithOne.cases_on u ?_ fun m => ?_
  · rw [one_mul, length_one, zero_add]
  · refine WithOne.cases_on v ?_ fun n => ?_
    · rw [mul_one, length_one, add_zero]
    · rfl

/-- The empty word is the only word without letters. -/
theorem length_eq_zero_iff {w : NonAssocWord α} : w.length = 0 ↔ w = 1 := by
  constructor
  · refine WithOne.cases_on w (fun _ => rfl) fun m hm => ?_
    have h := m.length_pos
    have h' : m.length = 0 := hm
    omega
  · rintro rfl
    rfl

/-- In one letter `x`, the only word with one letter is `x`. -/
theorem length_eq_one_iff {w : NonAssocWord Unit} : w.length = 1 ↔ w = of () := by
  constructor
  · refine WithOne.cases_on w (fun h => absurd h (by decide)) fun m hm => ?_
    cases m with
    | of x => rfl
    | mul x y =>
      have hx := x.length_pos
      have hy := y.length_pos
      have h' : x.length + y.length = 1 := hm
      omega
  · rintro rfl
    rfl

/-- A non-empty word with one letter `x` is `x`. -/
theorem coe_eq_of_of_length_eq_one {m : FreeMagma Unit} (hm : m.length = 1) :
    (m : NonAssocWord Unit) = of () :=
  length_eq_one_iff.1 hm

/-- In one letter `x`, the only word with two letters is `xx`. -/
theorem length_eq_two_iff {w : NonAssocWord Unit} : w.length = 2 ↔ w = of () * of () := by
  constructor
  · refine WithOne.cases_on w (fun h => absurd h (by decide)) fun m hm => ?_
    cases m with
    | of x =>
      have h' : (1 : ℕ) = 2 := hm
      omega
    | mul x y =>
      have hx := x.length_pos
      have hy := y.length_pos
      have h' : x.length + y.length = 2 := hm
      have hx1 := coe_eq_of_of_length_eq_one (m := x) (by omega)
      have hy1 := coe_eq_of_of_length_eq_one (m := y) (by omega)
      calc ((x.mul y : FreeMagma Unit) : NonAssocWord Unit)
          = (x : NonAssocWord Unit) * (y : NonAssocWord Unit) := rfl
        _ = of () * of () := by rw [hx1, hy1]
  · rintro rfl
    rfl

/-- In one letter `x`, the words with three letters are `(xx)x` and `x(xx)`. -/
theorem length_eq_three_iff {w : NonAssocWord Unit} :
    w.length = 3 ↔ w = of () * of () * of () ∨ w = of () * (of () * of ()) := by
  constructor
  · refine WithOne.cases_on w (fun h => absurd h (by decide)) fun m hm => ?_
    cases m with
    | of x =>
      have h' : (1 : ℕ) = 3 := hm
      omega
    | mul x y =>
      have hx := x.length_pos
      have hy := y.length_pos
      have h' : x.length + y.length = 3 := hm
      have hxy : ((x.mul y : FreeMagma Unit) : NonAssocWord Unit)
          = (x : NonAssocWord Unit) * (y : NonAssocWord Unit) := rfl
      rcases Nat.lt_or_ge x.length 2 with h1 | h2
      · have hx1 := coe_eq_of_of_length_eq_one (m := x) (by omega)
        have hy2 : (y : NonAssocWord Unit) = of () * of () :=
          length_eq_two_iff.1 (show y.length = 2 by omega)
        exact Or.inr (by rw [hxy, hx1, hy2])
      · have hy1 := coe_eq_of_of_length_eq_one (m := y) (by omega)
        have hx2 : (x : NonAssocWord Unit) = of () * of () :=
          length_eq_two_iff.1 (show x.length = 2 by omega)
        exact Or.inl (by rw [hxy, hx2, hy1])
  · rintro (rfl | rfl) <;> rfl

/-- The two words `(xx)x` and `x(xx)` are different. -/
theorem mul_mul_ne : (of () * of () * of () : NonAssocWord Unit) ≠ of () * (of () * of ()) := by
  intro h
  have h' := WithOne.coe_injective h
  cases h'

/-- There is a word of every length. -/
theorem exists_length_eq (n : ℕ) : ∃ w : NonAssocWord Unit, w.length = n := by
  induction n with
  | zero => exact ⟨1, rfl⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨w * of (), by rw [length_mul, hw, length_of]⟩

end NonAssocWord
