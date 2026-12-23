import Canon.Other.Proofs.Lemmas.KnotPolynomial.FigureEight.ColoredJones
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.SixOne.Diagram
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RankOneBridge.CrossingEntry

/-!
# The coloured Jones function of `6₁`

The cut state sum of the closed braid is a triple sum. The transformation of the inner sum of the
figure eight, used twice, leaves the outer sum of the figure eight with a single sum as its
weight: times `A² - A⁻²` the coloured Jones function is
`∑ₘ (∏ᵢ (A^(2i) - A^(-2i))) ∑ⱼ A^(-2j(m+j+2)) [m, j]`, `i` running from `n - m` to `n + m`.

## Main results

* `Canon.SixOne.qSub_one_mul_coloredJones`
-/

noncomputable section

open LaurentPolynomial Finset

namespace Canon.SixOne

open MelvinMorton BraidWord
open Trefoil (qSub)
open FigureEight (twoUnit qProd qProd_zero innerTerm transformedTerm innerSum_eq
  prod_loweringFactor)

theorem word_isTouched (p : Fin 4) : word.IsTouched p := by
  revert p
  unfold BraidWord.IsTouched BraidWord.Touches
  decide

theorem word_isAscending : IsAscending word := fun a x b h => by
  match a, h with
  | [], h => exact .inl (by rw [← (List.cons.inj h).1])
  | [y], h =>
    obtain ⟨hy, h'⟩ := List.cons.inj h
    obtain ⟨hx, -⟩ := List.cons.inj h'
    exact .inr ⟨y, List.mem_cons_self, by subst hy hx; simp⟩
  | y :: z :: a, h =>
    obtain ⟨-, h'⟩ := List.cons.inj h
    obtain ⟨hz, -⟩ := List.cons.inj h'
    exact .inr ⟨z, List.mem_cons_of_mem _ List.mem_cons_self,
      by subst hz; have := x.1.isLt; simp only; omega⟩

/-- The crossing of a letter. -/
abbrev cr (c : Fin 7) : Fin word.closureDiagram.numCrossings := ⟨c, c.isLt⟩

/-- The labelling of the summand `(a, b, c)`. -/
def label (a b c : ℕ) (v : Fin word.closureDiagram.numCrossings × Bool) : ℕ :=
  if v = (cr 0, true) ∨ v = (cr 5, false) ∨ v = (cr 6, true) then a
  else if v = (cr 1, true) ∨ v = (cr 3, false) ∨ v = (cr 4, true) ∨ v = (cr 6, false) then b
  else if v = (cr 2, false) ∨ v = (cr 4, false) then c else 0

theorem nextVisit_word :
    word.closureDiagram.nextVisit (cr 0, false) = (cr 1, false) ∧
      word.closureDiagram.nextVisit (cr 0, true) = (cr 5, false) ∧
      word.closureDiagram.nextVisit (cr 1, false) = (cr 2, true) ∧
      word.closureDiagram.nextVisit (cr 1, true) = (cr 3, false) ∧
      word.closureDiagram.nextVisit (cr 2, false) = (cr 3, true) ∧
      word.closureDiagram.nextVisit (cr 2, true) = (cr 4, false) ∧
      word.closureDiagram.nextVisit (cr 3, false) = (cr 4, true) ∧
      word.closureDiagram.nextVisit (cr 3, true) = (cr 5, true) ∧
      word.closureDiagram.nextVisit (cr 4, false) = (cr 6, false) ∧
      word.closureDiagram.nextVisit (cr 4, true) = (cr 2, false) ∧
      word.closureDiagram.nextVisit (cr 5, false) = (cr 6, true) ∧
      word.closureDiagram.nextVisit (cr 5, true) = (cr 0, false) ∧
      word.closureDiagram.nextVisit (cr 6, false) = (cr 0, true) ∧
      word.closureDiagram.nextVisit (cr 6, true) = (cr 1, true) := by
  decide +kernel

theorem label_values (a b c : ℕ) :
    label a b c (cr 0, false) = 0 ∧ label a b c (cr 0, true) = a ∧
      label a b c (cr 1, false) = 0 ∧ label a b c (cr 1, true) = b ∧
      label a b c (cr 2, false) = c ∧ label a b c (cr 2, true) = 0 ∧
      label a b c (cr 3, false) = b ∧ label a b c (cr 3, true) = 0 ∧
      label a b c (cr 4, false) = c ∧ label a b c (cr 4, true) = b ∧
      label a b c (cr 5, false) = a ∧ label a b c (cr 5, true) = 0 ∧
      label a b c (cr 6, false) = b ∧ label a b c (cr 6, true) = a := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | exact if_pos (by decide)
    | exact (if_neg (by decide)).trans (if_pos (by decide))
    | exact (if_neg (by decide)).trans ((if_neg (by decide)).trans (if_pos (by decide)))
    | exact (if_neg (by decide)).trans ((if_neg (by decide)).trans (if_neg (by decide)))

theorem eq_label {l : Fin word.closureDiagram.numCrossings × Bool → ℕ}
    (hl : IsFlow word.closureDiagram l) (h0 : l (cr 0, false) = 0) :
    l (cr 0, true) ≤ l (cr 1, true) ∧ l (cr 1, true) ≤ l (cr 2, false) ∧
      l = label (l (cr 0, true)) (l (cr 1, true)) (l (cr 2, false)) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := nextVisit_word
  have h1 := hl (cr 0)
  have h2 := hl (cr 1)
  have h3 := hl (cr 2)
  have h4 := hl (cr 3)
  have h5 := hl (cr 4)
  have h6 := hl (cr 5)
  have h7 := hl (cr 6)
  rw [e1, e2] at h1
  rw [e3, e4] at h2
  rw [e5, e6] at h3
  rw [e7, e8] at h4
  rw [e9, e10] at h5
  rw [e11, e12] at h6
  rw [e13, e14] at h7
  refine ⟨by omega, by omega, funext fun ⟨k, o⟩ => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ :=
    label_values (l (cr 0, true)) (l (cr 1, true)) (l (cr 2, false))
  obtain ⟨i, rfl⟩ : ∃ i, k = cr i := ⟨⟨k, k.isLt⟩, rfl⟩
  match i, o with
  | 0, false => rw [a1]; omega
  | 0, true => rw [a2]
  | 1, false => rw [a3]; omega
  | 1, true => rw [a4]
  | 2, false => rw [a5]
  | 2, true => rw [a6]; omega
  | 3, false => rw [a7]; omega
  | 3, true => rw [a8]; omega
  | 4, false => rw [a9]; omega
  | 4, true => rw [a10]; omega
  | 5, false => rw [a11]; omega
  | 5, true => rw [a12]; omega
  | 6, false => rw [a13]; omega
  | 6, true => rw [a14]; omega

theorem edgeAt_word (hw : ∀ p, word.IsTouched p) : edgeAt hw 0 0 = (cr 0, false) := by
  have ht : Touches word (cr 0) 0 := by
    unfold BraidWord.Touches
    decide
  rw [edgeAt, crossingFrom_eq hw (c := cr 0) (Nat.zero_le _) ht fun j _ hj =>
    absurd hj (Nat.not_lt_zero _)]
  rfl

theorem axisTurning_word :
    axisTurning word (cr 0, true) = -1 ∧ axisTurning word (cr 1, true) = -1 ∧
      axisTurning word (cr 2, false) = -1 ∧
      ∀ i o, (i, o) ≠ ((0 : Fin 7), false) → (i, o) ≠ ((0 : Fin 7), true) →
        (i, o) ≠ ((1 : Fin 7), true) → (i, o) ≠ ((2 : Fin 7), false) →
          axisTurning word (cr i, o) = 0 := by
  unfold axisTurning IsFirst
  refine ⟨if_pos ?_, if_pos ?_, if_pos ?_, fun i o h0 h1 h2 h3 => if_neg ?_⟩
  · unfold BraidWord.Touches visitPos; decide +kernel
  · unfold BraidWord.Touches visitPos; decide +kernel
  · unfold BraidWord.Touches visitPos; decide +kernel
  · revert h0 h1 h2 h3 i o
    unfold BraidWord.Touches visitPos
    decide +kernel

/-- The summand of labels `(a, b, c)`. -/
theorem colourStateWeight_label (hw : ∀ p, word.IsTouched p) (n : ℕ) {a b c : ℕ} (hab : a ≤ b)
    (hbc : b ≤ c) :
    colourStateWeight word.closureDiagram laurentVariable (laurentVariable ^ (n : ℤ))
        (axisTurning word) (edgeAt hw 0 0) (label a b c) =
      T (4 * n - 4 + 4 * n * c - 2 * (c : ℤ) ^ 2 - 6 * c) * qProd ((n : ℤ) - c) c *
        (T (-2 * (b : ℤ) ^ 2 - 4 * b - 2 * b * c) * qBinom twoUnit c b *
          qProd ((n : ℤ) - c) (c - b) * innerTerm b n 1 a) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := nextVisit_word
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := label_values a b c
  obtain ⟨s1, s2, s3, s0⟩ := axisTurning_word
  have hpos : word.closureDiagram.isPositive (cr 0) = true ∧
      word.closureDiagram.isPositive (cr 1) = true ∧
      word.closureDiagram.isPositive (cr 2) = false ∧
      word.closureDiagram.isPositive (cr 3) = true ∧
      word.closureDiagram.isPositive (cr 4) = false ∧
      word.closureDiagram.isPositive (cr 5) = true ∧
      word.closureDiagram.isPositive (cr 6) = false := by
    decide +kernel
  obtain ⟨p0, p1, p2, p3, p4, p5, p6⟩ := hpos
  rw [edgeAt_word hw]
  unfold colourStateWeight LinkDiagram.stateWeight
  have hu : ∀ g : Fin word.closureDiagram.numCrossings → ℤ[T;T⁻¹],
      ∏ k, g k = g (cr 0) * g (cr 1) * g (cr 2) * g (cr 3) * g (cr 4) * g (cr 5) * g (cr 6) :=
    fun g => Fin.prod_univ_seven g
  have hu' : ∀ g : Fin word.closureDiagram.numCrossings × Bool → ℤ[T;T⁻¹], ∏ v, g v =
      g (cr 0, true) * g (cr 0, false) * (g (cr 1, true) * g (cr 1, false)) *
        (g (cr 2, true) * g (cr 2, false)) * (g (cr 3, true) * g (cr 3, false)) *
        (g (cr 4, true) * g (cr 4, false)) * (g (cr 5, true) * g (cr 5, false)) *
        (g (cr 6, true) * g (cr 6, false)) := fun g => by
    rw [Fintype.prod_prod_type, hu, Fintype.prod_bool, Fintype.prod_bool, Fintype.prod_bool,
      Fintype.prod_bool, Fintype.prod_bool, Fintype.prod_bool, Fintype.prod_bool]
  rw [hu]
  erw [hu']
  simp only [p0, p1, p2, p3, p4, p5, p6, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13,
    e14]
  have hne : ∀ k o, (k ≠ 0 ∨ o = true) →
      ((cr k, o) : Fin word.closureDiagram.numCrossings × Bool) ≠ (cr 0, false) := by decide
  simp only [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, Function.update_self,
    Function.update_of_ne, hne 0 true (.inr rfl), hne 1 true (.inr rfl), hne 2 true (.inr rfl),
    hne 3 true (.inr rfl), hne 4 true (.inr rfl), hne 5 true (.inr rfl), hne 6 true (.inr rfl),
    hne 1 false (.inl (by decide)), hne 2 false (.inl (by decide)),
    hne 3 false (.inl (by decide)), hne 4 false (.inl (by decide)),
    hne 5 false (.inl (by decide)), hne 6 false (.inl (by decide)), ne_eq, not_false_eq_true,
    Pi.one_apply]
  erw [s1, s2, s3]
  erw [s0 1 false (by decide) (by decide) (by decide) (by decide),
    s0 2 true (by decide) (by decide) (by decide) (by decide),
    s0 3 true (by decide) (by decide) (by decide) (by decide),
    s0 3 false (by decide) (by decide) (by decide) (by decide),
    s0 4 true (by decide) (by decide) (by decide) (by decide),
    s0 4 false (by decide) (by decide) (by decide) (by decide),
    s0 5 true (by decide) (by decide) (by decide) (by decide),
    s0 5 false (by decide) (by decide) (by decide) (by decide),
    s0 6 true (by decide) (by decide) (by decide) (by decide),
    s0 6 false (by decide) (by decide) (by decide) (by decide)]
  have hu2 : laurentVariable ^ 2 = twoUnit := by
    rw [← zpow_natCast]
    exact Units.ext (QHolonomicity.val_laurentVariable_zpow 2)
  simp only [colourWeight, colourEntry, edgeWeight, leadingUnit, entryShift, prod_loweringFactor,
    hab, hbc, Nat.zero_le, zero_add, add_zero, le_refl, and_self, if_true, qBinom_self,
    qBinom_zero_right, Nat.sub_self, Nat.sub_zero, qProd_zero, pow_zero, mul_one, one_mul,
    reduceIte, Bool.false_eq_true, hu2, qBinom_symm twoUnit hab, qBinom_symm twoUnit hbc,
    innerTerm, ← zpow_mul, ← zpow_add, QHolonomicity.val_laurentVariable_zpow, mul_zero, neg_zero,
    zpow_zero]
  rw [if_pos ⟨trivial, Nat.add_comm _ _⟩, if_pos ⟨trivial, Nat.add_comm _ _⟩]
  have key : ∀ (x1 x2 x3 x4 x5 x6 x7 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 : ℤ)
      (B B' P Q R : ℤ[T;T⁻¹]),
      T x1 * T x2 * (T x3 * ((-1) ^ c * P)) * T x4 * (T x5 * B * ((-1) ^ (c - b) * Q)) * T x6 *
          (T x7 * B' * ((-1) ^ (b - a) * R)) *
          (T y1 * (T y2 * T y3) * (T y4 * T y5) * (T y6 * T y7) * (T y8 * T y9) *
            (T y10 * T y11) * (T y12 * T y13)) =
        T (x1 + x2 + x3 + x4 + x5 + x6 + x7 + y1 + y2 + y3 + y4 + y5 + y6 + y7 + y8 + y9 +
            y10 + y11 + y12 + y13) * P * (B * Q * ((-1) ^ a * B' * R)) :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B B' P Q R => by
      have h : (-1 : ℤ[T;T⁻¹]) ^ c * (-1) ^ (c - b) * (-1) ^ (b - a) = (-1) ^ a := by
        rw [← pow_add, ← pow_add,
          show c + (c - b) + (b - a) = a + 2 * (c - a) by omega, pow_add, pow_mul]
        simp
      simp only [T_add]
      rw [← h]
      ring
  rw [key]
  have t : ∀ {x y z w : ℤ} (B B' P Q R : ℤ[T;T⁻¹]), x = y + z + w →
      T x * P * (B * Q * ((-1) ^ a * B' * R)) =
        T y * P * (T z * B * Q * ((-1) ^ a * T w * B' * R)) := fun B B' P Q R h => by
    rw [h, T_add, T_add]; ring
  refine t _ _ _ _ _ ?_
  push_cast [Nat.cast_sub hab, Nat.cast_sub hbc]
  ring


/-- `[c, b] [b, j] = [c, j] [c - j, b - j]`. -/
theorem qBinom_mul_qBinom {c b j : ℕ} (h : j ≤ b) :
    qBinom twoUnit c b * qBinom twoUnit b j =
      qBinom twoUnit c j * qBinom twoUnit (c - j) (b - j) := by
  refine QHolonomicity.intLaurentToRatFunc_injective ?_
  simp only [map_mul, map_qBinom]
  exact (RankOneBridge.qBinom_mul_qBinom_sub _ h).symm

/-- The weight on the index of the figure eight's transformed sum. -/
def weight (m : ℕ) : ℤ[T;T⁻¹] :=
  ∑ j ∈ range (m + 1), T (-2 * (j : ℤ) * (m + j + 2)) * qBinom twoUnit m j

/-- The two inner sums together. -/
theorem sum_innerTerm_eq (c : ℕ) (n : ℤ) :
    ∑ b ∈ range (c + 1), T (-2 * (b : ℤ) ^ 2 - 4 * b - 2 * b * c) * qBinom twoUnit c b *
        qProd (n - c) (c - b) * ∑ a ∈ range (b + 1), innerTerm b n 1 a =
      ∑ m ∈ range (c + 1), weight m * transformedTerm c n 1 m := by
  simp only [innerSum_eq, weight, mul_sum, sum_mul]
  rw [sum_comm' (t' := range (c + 1)) (s' := fun j => Ico j (c + 1)) fun b j => by
      simp only [mem_range, mem_Ico]; omega,
    sum_comm' (t := fun m => range (m + 1)) (t' := range (c + 1))
      (s' := fun j => Ico j (c + 1)) fun m j => by
      simp only [mem_range, mem_Ico]; omega]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 hj))
  rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range, show j + e + 1 - j = e + 1 by omega]
  have h₁ : ∀ d ∈ range (e + 1),
      T (-2 * ((j + d : ℕ) : ℤ) ^ 2 - 4 * (j + d : ℕ) - 2 * (j + d : ℕ) * (j + e : ℕ)) *
            qBinom twoUnit (j + e) (j + d) * qProd (n - (j + e : ℕ)) (j + e - (j + d)) *
          transformedTerm (j + d) n 1 j =
        T (-6 * (j : ℤ) ^ 2 - 6 * j - 2 * j * e) * qBinom twoUnit (j + e) j * qProd (n + 1) j *
          innerTerm e (n - j) (2 * j + 1) d := by
    intro d _
    have hq : qBinom twoUnit (j + e) (j + d) * qBinom twoUnit (j + d) j =
        qBinom twoUnit (j + e) j * qBinom twoUnit e d := by
      rw [qBinom_mul_qBinom (Nat.le_add_right j d), Nat.add_sub_cancel_left,
        Nat.add_sub_cancel_left]
    have hs : (-1 : ℤ[T;T⁻¹]) ^ (j + d + j) = (-1) ^ d := by
      rw [show j + d + j = d + 2 * j by omega, pow_add, pow_mul]
      simp
    rw [transformedTerm, innerTerm, hs, Nat.add_sub_add_left, sub_sub n (j : ℤ)]
    push_cast
    have t : (T (-2 * ((j : ℤ) + d) ^ 2 - 4 * ((j : ℤ) + d) -
            2 * ((j : ℤ) + d) * ((j : ℤ) + e)) : ℤ[T;T⁻¹]) *
          T (((j : ℤ) + d - j) * ((j : ℤ) + d - j + 1 - 2 * n) - 2 * (j : ℤ) ^ 2 - 2 * j) =
        T (-6 * (j : ℤ) ^ 2 - 6 * j - 2 * j * e) *
          T (-(d : ℤ) ^ 2 - d * (2 * (n - j) + 2 * e - 1 + 4 * (2 * j + 1))) := by
      rw [← T_add, ← T_add]; congr 1; ring
    linear_combination ((-1 : ℤ[T;T⁻¹]) ^ d * qBinom twoUnit (j + e) (j + d) *
        qBinom twoUnit (j + d) j * qProd (n - (↑j + ↑e)) (e - d) * qProd (n + 1) j) * t +
      (T (-6 * (j : ℤ) ^ 2 - 6 * j - 2 * j * e) *
        T (-(d : ℤ) ^ 2 - d * (2 * (n - j) + 2 * e - 1 + 4 * (2 * j + 1))) * (-1) ^ d *
        qProd (n - (↑j + ↑e)) (e - d) * qProd (n + 1) j) * hq
  rw [sum_congr rfl h₁, ← mul_sum, innerSum_eq, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hq : qBinom twoUnit (j + e) (j + i) * qBinom twoUnit (j + i) j =
      qBinom twoUnit (j + e) j * qBinom twoUnit e i := by
    rw [qBinom_mul_qBinom (Nat.le_add_right j i), Nat.add_sub_cancel_left,
      Nat.add_sub_cancel_left]
  have hs : (-1 : ℤ[T;T⁻¹]) ^ (j + e + (j + i)) = (-1) ^ (e + i) := by
    rw [show j + e + (j + i) = e + i + 2 * j by omega, pow_add _ (e + i), pow_mul]
    simp
  have hp : qProd (n + 1) (j + i) = qProd (n + 1) j * qProd (n - j + (2 * j + 1)) i := by
    rw [FigureEight.qProd_add, show n - j + (2 * (j : ℤ) + 1) = n + 1 + j by ring]
  rw [transformedTerm, transformedTerm, hs, hp]
  push_cast
  have t : (T (-6 * (j : ℤ) ^ 2 - 6 * j - 2 * j * e) : ℤ[T;T⁻¹]) *
        T (((e : ℤ) - i) * ((e : ℤ) - i + 1 - 2 * (n - j)) - 2 * (i : ℤ) ^ 2 -
          2 * (2 * j + 1) * i) =
      T (-2 * (j : ℤ) * ((j : ℤ) + i + j + 2)) *
        T (((j : ℤ) + e - ((j : ℤ) + i)) * ((j : ℤ) + e - ((j : ℤ) + i) + 1 - 2 * n) -
          2 * ((j : ℤ) + i) ^ 2 - 2 * ((j : ℤ) + i)) := by
    rw [← T_add, ← T_add]; congr 1; ring
  linear_combination ((-1 : ℤ[T;T⁻¹]) ^ (e + i) * qBinom twoUnit (j + e) j *
      qBinom twoUnit e i * qProd (n + 1) j * qProd (n - j + (2 * j + 1)) i) * t -
    (T (-2 * (j : ℤ) * ((j : ℤ) + i + j + 2)) *
      T (((j : ℤ) + e - ((j : ℤ) + i)) * ((j : ℤ) + e - ((j : ℤ) + i) + 1 - 2 * n) -
        2 * ((j : ℤ) + i) ^ 2 - 2 * ((j : ℤ) + i)) * (-1) ^ (e + i) *
      qProd (n + 1) j * qProd (n - j + (2 * j + 1)) i) * hq

/-- The coloured Jones function of the closed braid in colour `n`. -/
theorem qSub_one_mul_coloredJones (n : ℕ) (hn : 0 < n) :
    qSub 1 * word.closureDiagram.coloredJones n =
      ∑ m ∈ range n, qProd ((n : ℤ) - m) (2 * m + 1) * weight m := by
  rw [coloredJones_closureDiagram (by norm_num : 2 ≤ 4) word_isKnotDiagram
      (kauffmanBracket_cable_closureDiagram word_isTouched (by norm_num) word_isAscending)
      (⟨0, hn⟩ : Fin n)]
  set hw := isTouched_of_isKnotDiagram (by norm_num : 2 ≤ 4) word_isKnotDiagram
  have hsum : ∑ l ∈ cutBox word.closureDiagram (edgeAt hw 0 0) n,
      colourStateWeight word.closureDiagram laurentVariable (laurentVariable ^ (n : ℤ))
        (axisTurning word) (edgeAt hw 0 0) l =
      ∑ p ∈ (range n).sigma fun c => (range (c + 1)).sigma fun b => range (b + 1),
        colourStateWeight word.closureDiagram laurentVariable (laurentVariable ^ (n : ℤ))
          (axisTurning word) (edgeAt hw 0 0) (label p.2.2 p.2.1 p.1) := by
    refine (sum_of_injOn (fun p : (_ : ℕ) × (_ : ℕ) × ℕ => label p.2.2 p.2.1 p.1)
      (fun p _ q _ h => ?_) (fun p hp => ?_) (fun l hl hl' => ?_) fun _ _ => rfl).symm
    · obtain ⟨c, b, a⟩ := p
      obtain ⟨c', b', a'⟩ := q
      obtain ⟨-, a2, -, a4, a5, -⟩ := label_values a b c
      obtain ⟨-, b2, -, b4, b5, -⟩ := label_values a' b' c'
      obtain rfl : a = a' := a2.symm.trans ((congrFun h _).trans b2)
      obtain rfl : b = b' := a4.symm.trans ((congrFun h _).trans b4)
      obtain rfl : c = c' := a5.symm.trans ((congrFun h _).trans b5)
      rfl
    · obtain ⟨c, b, a⟩ := p
      simp only [mem_coe, mem_sigma, mem_range] at hp
      refine mem_cutBox.2 ⟨fun v => ?_, ?_⟩
      · refine lt_of_le_of_lt (?_ : label a b c v ≤ c) hp.1
        unfold label
        split_ifs <;> omega
      · exact (congrArg (label a b c) (edgeAt_word hw)).trans (label_values a b c).1
    · refine colourStateWeight_eq_zero _ _ _ fun hflow => hl' ?_
      obtain ⟨h1, h2⟩ := mem_cutBox.1 hl
      obtain ⟨hab, hbc, he⟩ := eq_label hflow ((congrArg l (edgeAt_word hw)).symm.trans h2)
      exact ⟨⟨l (cr 2, false), l (cr 1, true), l (cr 0, true)⟩,
        mem_sigma.2 ⟨mem_range.2 (h1 _), mem_sigma.2 ⟨mem_range.2 (Nat.lt_succ_of_le hbc),
          mem_range.2 (Nat.lt_succ_of_le hab)⟩⟩, he.symm⟩
  erw [hsum]
  rw [sum_sigma, ← mul_assoc, FigureEight.bracketQInt_mul]
  rw [← FigureEight.qSub_mul_sum_transformedTerm n weight]
  refine congrArg _ (sum_congr rfl fun c _ => ?_)
  rw [← sum_innerTerm_eq, mul_sum, sum_sigma]
  refine sum_congr rfl fun b hb => ?_
  rw [mul_sum, mul_sum]
  exact sum_congr rfl fun a ha => colourStateWeight_label hw n
    (Nat.lt_succ_iff.1 (mem_range.1 ha)) (Nat.lt_succ_iff.1 (mem_range.1 hb))

end Canon.SixOne

end
