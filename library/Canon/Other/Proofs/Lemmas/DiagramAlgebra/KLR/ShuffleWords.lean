import Canon.Other.Proofs.DiagramAlgebra.KLR.GrothendieckGroup
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.CrossingWords

/-!
# Shuffles of strands

A shuffle is a list of booleans that says for each strand at the bottom whether it ends in the
left block (`true`) or in the right block. Its word of crossings sorts the strands and is
determined up to commutations, and it brings the colours `l` to `leftPart f l ++ rightPart f l`.

## Main definitions

* `Canon.KLR.shuffleLetters`: the word of crossings of a shuffle.
* `Canon.KLR.shuffleModule`: the projective `R(ν) ⊗ R(ν')`-module of the shuffles of a colour
  sequence.

## Main statements

* `Canon.KLR.crossingWord_shuffleLetters_of_descent`: any descent is the last crossing of some
  word of the shuffle.
* `Canon.KLR.crossingWord_shuffleLetters_mem_degreePiece`: the degree of a shuffle.
-/

noncomputable section

namespace Canon.KLR

universe u v

variable {I : Type u}

/-- The colours of the strands that go to the left block. -/
def leftPart : List Bool → List I → List I
  | true :: f, i :: l => i :: leftPart f l
  | false :: f, _ :: l => leftPart f l
  | _, _ => []

/-- The colours of the strands that go to the right block. -/
def rightPart : List Bool → List I → List I
  | true :: f, _ :: l => rightPart f l
  | false :: f, i :: l => i :: rightPart f l
  | _, _ => []

/-- The letters `o + T - 1, …, o + 1, o`, which move the strand in position `o` past the `T`
strands to its right. -/
def passLetters (o : ℕ) : ℕ → List ℕ
  | 0 => []
  | T + 1 => passLetters (o + 1) T ++ [o]

/-- The word of crossings of a shuffle of the strands from position `o` on: it sorts the tail and
then moves the head strand past all those going to the left, if it goes to the right. -/
def shuffleLetters : ℕ → List Bool → List ℕ
  | _, [] => []
  | o, true :: f => shuffleLetters (o + 1) f
  | o, false :: f => passLetters o (f.count true) ++ shuffleLetters (o + 1) f

/-- The strand in position `a` goes to the right and the next one to the left. -/
def IsDescent (f : List Bool) (a : ℕ) : Prop := f[a]? = some false ∧ f[a + 1]? = some true

lemma count_swapAt (f : List Bool) (a : ℕ) (b : Bool) : (swapAt f a).count b = f.count b :=
  (swapAt_perm f a).count_eq b

lemma length_passLetters (o T : ℕ) : (passLetters o T).length = T := by
  induction T generalizing o with
  | zero => rfl
  | succ T ih => simp [passLetters, ih]

lemma mem_passLetters {o T a : ℕ} (h : a ∈ passLetters o T) : o ≤ a ∧ a < o + T := by
  induction T generalizing o with
  | zero => simp [passLetters] at h
  | succ T ih =>
    rcases List.mem_append.1 h with h | h
    · have := ih h
      omega
    · simp only [List.mem_singleton] at h
      omega

lemma mem_shuffleLetters {o a : ℕ} {f : List Bool} (h : a ∈ shuffleLetters o f) :
    o ≤ a ∧ a + 1 < o + f.length := by
  induction f generalizing o with
  | nil => simp [shuffleLetters] at h
  | cons b f ih =>
    cases b with
    | true =>
      have := ih (o := o + 1) h
      simp only [List.length_cons]
      omega
    | false =>
      rcases List.mem_append.1 h with h | h
      · have := mem_passLetters h
        have := f.count_le_length (a := true)
        simp only [List.length_cons]
        omega
      · have := ih h
        simp only [List.length_cons]
        omega

/-- A descent adds one letter. -/
lemma length_shuffleLetters_of_descent : ∀ (f : List Bool) (a : ℕ) (o : ℕ), IsDescent f a →
    (shuffleLetters o f).length = (shuffleLetters o (swapAt f a)).length + 1
  | [], _, _, h => by simp [IsDescent] at h
  | b :: f, 0, o, h => by
    obtain rfl : b = false := by simpa using h.1
    have h2 := h.2
    cases f with
    | nil => simp at h2
    | cons c g =>
      obtain rfl : c = true := by simpa using h2
      simp only [shuffleLetters, swapAt, List.count_cons_self, List.length_append,
        length_passLetters]
      omega
  | b :: f, a + 1, o, h => by
    have hf : IsDescent f a := by simpa [IsDescent] using h
    cases b with
    | true =>
      simp only [shuffleLetters, swapAt]
      exact length_shuffleLetters_of_descent f a (o + 1) hf
    | false =>
      simp only [shuffleLetters, swapAt, List.length_append, length_passLetters, count_swapAt,
        length_shuffleLetters_of_descent f a (o + 1) hf]
      omega

/-- A shuffle with letters has a descent. -/
lemma exists_descent {f : List Bool} {o : ℕ} (h : shuffleLetters o f ≠ []) :
    ∃ a, IsDescent f a := by
  induction f generalizing o with
  | nil => exact absurd rfl h
  | cons b f ih =>
    by_cases hf : shuffleLetters (o + 1) f = []
    · cases b with
      | true => exact absurd hf h
      | false =>
        cases f with
        | nil => exact absurd rfl h
        | cons c g =>
          cases c with
          | true => exact ⟨0, by simp [IsDescent]⟩
          | false =>
            refine absurd ?_ h
            rw [shuffleLetters, hf, List.append_nil]
            have hl := congrArg List.length hf
            simp [shuffleLetters, length_passLetters] at hl
            simp [hl, passLetters]
    · obtain ⟨a, ha⟩ := ih hf
      exact ⟨a + 1, by simpa [IsDescent] using ha⟩

lemma shuffleLetters_replicate_append_replicate : ∀ (a b o : ℕ),
    shuffleLetters o (List.replicate a true ++ List.replicate b false) = []
  | 0, 0, _ => by simp [shuffleLetters]
  | 0, b + 1, o => by
    simpa [List.replicate_succ, shuffleLetters, passLetters, List.count_replicate] using
      shuffleLetters_replicate_append_replicate 0 b (o + 1)
  | a + 1, b, o => by
    simpa [List.replicate_succ, shuffleLetters] using
      shuffleLetters_replicate_append_replicate a b (o + 1)

lemma length_leftPart : ∀ {f : List Bool} {l : List I}, f.length = l.length →
    (leftPart f l).length = f.count true
  | [], [], _ => rfl
  | b :: f, i :: l, h => by
    have := length_leftPart (f := f) (l := l) (by simpa using h)
    cases b <;> simp [leftPart, this]

lemma perm_leftPart_append_rightPart : ∀ {f : List Bool} {l : List I}, f.length = l.length →
    (leftPart f l ++ rightPart f l).Perm l
  | [], [], _ => List.Perm.refl _
  | b :: f, i :: l, h => by
    have ih := perm_leftPart_append_rightPart (f := f) (l := l) (by simpa using h)
    cases b with
    | true => simpa [leftPart, rightPart] using ih.cons i
    | false =>
      simp only [leftPart, rightPart]
      exact (List.perm_middle).trans (ih.cons i)

/-- The shuffles of a sequence of weight `ν + ν'` whose left colours have weight `ν`. -/
def Shuffle (ν ν' : I →₀ ℕ) (s : Seq (ν + ν')) : Type :=
  {f : List Bool // f.length = size (ν + ν') ∧
    (leftPart f s.1 : Multiset I) = Finsupp.toMultiset ν}

variable {ν ν' : I →₀ ℕ} {s : Seq (ν + ν')}

instance : Finite (Shuffle ν ν' s) :=
  Finite.of_injective (fun f => fun q : Fin (size (ν + ν')) => f.1[(q : ℕ)]?) fun f g h => by
    refine Subtype.ext (List.ext_getElem? fun q => ?_)
    rcases lt_or_ge q (size (ν + ν')) with hq | hq
    · exact congrFun h ⟨q, hq⟩
    · rw [List.getElem?_eq_none (f.2.1.trans_le hq), List.getElem?_eq_none (g.2.1.trans_le hq)]

instance : Fintype (Shuffle ν ν' s) := Fintype.ofFinite _

instance : DecidableEq (Shuffle ν ν' s) := inferInstanceAs (DecidableEq (Subtype _))

lemma Shuffle.length_eq (f : Shuffle ν ν' s) : f.1.length = s.1.length := by
  rw [f.2.1, Seq.length_eq]

lemma Shuffle.count_true (f : Shuffle ν ν' s) : f.1.count true = size ν := by
  rw [← length_leftPart f.length_eq, ← Multiset.coe_card, f.2.2, size]

/-- The colours in the left block. -/
def Shuffle.leftSeq (f : Shuffle ν ν' s) : Seq ν := ⟨leftPart f.1 s.1, f.2.2⟩

/-- The colours in the right block. -/
def Shuffle.rightSeq (f : Shuffle ν ν' s) : Seq ν' :=
  ⟨rightPart f.1 s.1, by
    have h := Multiset.coe_eq_coe.2 (perm_leftPart_append_rightPart f.length_eq)
    rw [← Multiset.coe_add, f.2.2, s.2, map_add] at h
    exact add_left_cancel h⟩

section degree

variable (D : CartanDatum I)

/-- The degree of the word of a shuffle: `-(i · j)` for each pair of a strand of colour `i` that
goes right and a later strand of colour `j` that goes left. -/
def shuffleDegree : List Bool → List I → ℤ
  | true :: f, _ :: l => shuffleDegree f l
  | false :: f, i :: l => shuffleDegree f l - ((leftPart f l).map fun j => D.dot i j).sum
  | _, _ => 0

end degree

variable {D : CartanDatum I} {k : Type v} [CommRing k] (P : KLRParameters D k)

section word

variable {μ : I →₀ ℕ}

lemma crossingWord_append (c c' : List ℕ) :
    crossingWord P μ (c ++ c') = crossingWord P μ c * crossingWord P μ c' := by
  simp [crossingWord]

lemma crossingWord_cons (a : ℕ) (c : List ℕ) :
    crossingWord P μ (a :: c) = tau P μ a * crossingWord P μ c := by
  simp [crossingWord]

lemma commute_tau_crossingWord {a : ℕ} {c : List ℕ} (h : ∀ b ∈ c, a + 1 < b) :
    Commute (tau P μ a) (crossingWord P μ c) :=
  Commute.list_prod_right _ _ fun y hy => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    exact tau_mul_tau P (h b hb)

/-- Any descent is the last crossing of a word of the shuffle. -/
theorem crossingWord_shuffleLetters_of_descent : ∀ (f : List Bool) (a o : ℕ), IsDescent f a →
    crossingWord P μ (shuffleLetters o f) =
      crossingWord P μ (shuffleLetters o (swapAt f a)) * tau P μ (o + a)
  | [], _, _, h => by simp [IsDescent] at h
  | b :: f, 0, o, h => by
    obtain rfl : b = false := by simpa using h.1
    have h2 := h.2
    cases f with
    | nil => simp at h2
    | cons c g =>
      obtain rfl : c = true := by simpa using h2
      have hg : ∀ b ∈ shuffleLetters (o + 1 + 1) g, o + 1 < b := fun b hb => by
        have := mem_shuffleLetters hb
        omega
      simp only [shuffleLetters, swapAt, List.count_cons_self, passLetters, crossingWord_append,
        Nat.add_zero, mul_assoc]
      congr 1
      rw [crossingWord_cons, show crossingWord P μ ([] : List ℕ) = 1 from rfl, mul_one]
      exact commute_tau_crossingWord P hg
  | b :: f, a + 1, o, h => by
    have hf : IsDescent f a := by simpa [IsDescent] using h
    have ih := crossingWord_shuffleLetters_of_descent f a (o + 1) hf
    rw [show o + (a + 1) = o + 1 + a by omega]
    cases b with
    | true =>
      simp only [shuffleLetters, swapAt]
      exact ih
    | false =>
      simp only [shuffleLetters, swapAt, crossingWord_append, count_swapAt, ih, mul_assoc]

/-- Moving one strand past others multiplies by a homogeneous word. -/
lemma crossingWord_passLetters_mem_degreePiece (i : I) :
    ∀ (L R p : List I) (t : Seq μ), t.1 = p ++ i :: L ++ R →
      (wordSeq (passLetters p.length L.length) t).1 = p ++ L ++ i :: R ∧
        crossingWord P μ (passLetters p.length L.length) * e P t ∈
          degreePiece P μ (-(L.map fun j => D.dot i j).sum)
  | [], R, p, t, ht => by
    refine ⟨by simpa [passLetters, wordSeq] using ht, ?_⟩
    simpa [passLetters, crossingWord] using e_mem_degreePiece P t
  | j :: L, R, p, t, ht => by
    have hw : (t.swap p.length).1 = (p ++ [j]) ++ i :: L ++ R := by
      rw [Seq.swap_val_append (l₂ := L ++ R) (by simpa using ht) rfl]
      simp
    obtain ⟨h1, h2⟩ := crossingWord_passLetters_mem_degreePiece i L R (p ++ [j]) _ hw
    rw [List.length_append, List.length_singleton] at h1 h2
    refine ⟨by simpa [passLetters, wordSeq_append, wordSeq] using h1, ?_⟩
    have hd : crossingDegree D t.1 p.length = -D.dot i j := by
      simp [crossingDegree, ht]
    have hm := SetLike.GradedMul.mul_mem h2 (tau_mul_e_mem_degreePiece P p.length t)
    rw [hd, mul_assoc, ← mul_assoc (e P _), ← tau_mul_e, mul_assoc, e_mul_self, ← mul_assoc]
      at hm
    rw [List.length_cons, passLetters, crossingWord_append,
      show crossingWord P μ [p.length] = tau P μ p.length by simp [crossingWord], List.map_cons,
      List.sum_cons, neg_add, add_comm (-_)]
    exact hm

/-- The word of a shuffle sorts the colours and is homogeneous. -/
theorem crossingWord_shuffleLetters_mem_degreePiece :
    ∀ (f : List Bool) (l p : List I) (t : Seq μ), f.length = l.length → t.1 = p ++ l →
      (wordSeq (shuffleLetters p.length f) t).1 = p ++ leftPart f l ++ rightPart f l ∧
        crossingWord P μ (shuffleLetters p.length f) * e P t ∈
          degreePiece P μ (shuffleDegree D f l)
  | [], [], p, t, _, ht => by
    refine ⟨by simpa [shuffleLetters, wordSeq, leftPart, rightPart] using ht, ?_⟩
    simpa [shuffleLetters, crossingWord, shuffleDegree] using e_mem_degreePiece P t
  | b :: f, i :: l, p, t, h, ht => by
    have hfl : f.length = l.length := by simpa using h
    obtain ⟨h1, h2⟩ := crossingWord_shuffleLetters_mem_degreePiece f l (p ++ [i]) t hfl
      (by simpa using ht)
    rw [List.length_append, List.length_singleton] at h1 h2
    cases b with
    | true => exact ⟨by simpa [shuffleLetters, leftPart, rightPart] using h1, h2⟩
    | false =>
      obtain ⟨h3, h4⟩ := crossingWord_passLetters_mem_degreePiece P i (leftPart f l)
        (rightPart f l) p (wordSeq (shuffleLetters (p.length + 1) f) t) (by simpa using h1)
      rw [length_leftPart hfl] at h3 h4
      refine ⟨by simpa [shuffleLetters, wordSeq_append, leftPart, rightPart] using h3, ?_⟩
      have hm := SetLike.GradedMul.mul_mem h4 h2
      rw [mul_assoc, ← mul_assoc (e P _), ← crossingWord_mul_e, mul_assoc, e_mul_self,
        ← mul_assoc, ← crossingWord_append] at hm
      rw [shuffleLetters, shuffleDegree, sub_eq_add_neg, add_comm]
      exact hm

end word

/-- The projective `R(ν) ⊗ R(ν')`-module of the shuffles of the colours `s`, which restricts
`R(ν + ν') e(s)`. -/
def shuffleModule (a : ℤ) (s : Seq (ν + ν')) :
    GradedProjective (tensorDegreePiece P ν ν') where
  index := Shuffle ν ν' s
  deg f := a + shuffleDegree D f.1 s.1
  idem := Matrix.diagonal fun f => e P f.leftSeq ⊗ₜ e P f.rightSeq
  idem_mem f g := by
    rcases eq_or_ne f g with rfl | h
    · rw [Matrix.diagonal_apply_eq, sub_self, ← add_zero (0 : ℤ)]
      exact tmul_mem_tensorPiece (e_mem_degreePiece P _) (e_mem_degreePiece P _)
    · rw [Matrix.diagonal_apply_ne _ h]
      exact zero_mem _
  idem_mul_idem := by
    simp [Matrix.diagonal_mul_diagonal, Algebra.TensorProduct.tmul_mul_tmul, e_mul_self]

end Canon.KLR

end
