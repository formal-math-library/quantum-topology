/-
The Hodge star sign of primitive middle forms, on coefficients.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Analytic.ComplementSign
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Fock
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Form
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max

/-!
# The sign of primitive forms of middle degree

A set of coordinates of `ℂ^d` is a pair of sets of indices: its real and its imaginary ones.
The complement is taken in both, multiplication by `i` exchanges them, and the standard form adds
an index to both.  For a form of degree `d = 2 k` that the standard form kills, the sign of `S`
against its complement then turns the coefficient at the complement into `(-1)^k` times the one of
the image under multiplication by `i` at `S`.

* `HodgeRiemann.prod_placeSign_compl`: the sign of a monomial times the complementary one.
* `HodgeRiemann.placeSign_mul_apply_compl`: the primitive sign.
-/

open Finset

namespace HodgeRiemann

variable {d : ℕ}

/-- The indices whose coordinate of the kind `i` lies in `S`. -/
def slice (i : Fin 2) (S : Finset (Coord d)) : Finset (Fin d) :=
  {j | toLex (j, i) ∈ S}

/-- The set of coordinates with given real and imaginary indices. -/
def ofSlices (P Q : Finset (Fin d)) : Finset (Coord d) :=
  {a | if (ofLex a).2 = 0 then (ofLex a).1 ∈ P else (ofLex a).1 ∈ Q}

@[simp]
theorem mem_slice {i : Fin 2} {S : Finset (Coord d)} {j : Fin d} :
    j ∈ slice i S ↔ toLex (j, i) ∈ S := by
  simp [slice]

@[simp]
theorem toLex_zero_mem_ofSlices {P Q : Finset (Fin d)} {j : Fin d} :
    toLex (j, (0 : Fin 2)) ∈ ofSlices P Q ↔ j ∈ P := by
  simp [ofSlices]

@[simp]
theorem toLex_one_mem_ofSlices {P Q : Finset (Fin d)} {j : Fin d} :
    toLex (j, (1 : Fin 2)) ∈ ofSlices P Q ↔ j ∈ Q := by
  simp [ofSlices]

theorem eq_toLex_zero_or_one (a : Coord d) :
    a = toLex ((ofLex a).1, (0 : Fin 2)) ∨ a = toLex ((ofLex a).1, (1 : Fin 2)) := by
  obtain ⟨⟨j, i⟩, rfl⟩ := (toLex : Fin d × Fin 2 ≃ Coord d).surjective a
  fin_cases i <;> simp

theorem ext_slice {S T : Finset (Coord d)} (h0 : slice 0 S = slice 0 T)
    (h1 : slice 1 S = slice 1 T) : S = T := by
  ext a
  rcases eq_toLex_zero_or_one a with h | h <;> rw [h]
  · simpa using Finset.ext_iff.mp h0 (ofLex a).1
  · simpa using Finset.ext_iff.mp h1 (ofLex a).1

theorem slice_compl (i : Fin 2) (S : Finset (Coord d)) : slice i Sᶜ = (slice i S)ᶜ := by
  ext; simp

theorem card_eq_card_slice (S : Finset (Coord d)) :
    S.card = (slice 0 S).card + (slice 1 S).card := by
  have hinj : ∀ i : Fin 2, Function.Injective fun j : Fin d => (toLex (j, i) : Coord d) :=
    fun i a b h => by simpa using h
  have h : S = (slice 0 S).image (fun j => toLex (j, (0 : Fin 2))) ∪
      (slice 1 S).image (fun j => toLex (j, (1 : Fin 2))) := by
    ext a
    rcases eq_toLex_zero_or_one a with h | h <;> rw [h] <;> simp
  conv_lhs => rw [h]
  rw [card_union_of_disjoint, card_image_of_injective _ (hinj 0),
    card_image_of_injective _ (hinj 1)]
  rw [disjoint_left]
  intro a ha hb
  simp only [mem_image] at ha hb
  obtain ⟨x, -, rfl⟩ := ha
  obtain ⟨y, -, hy⟩ := hb
  simp at hy

theorem neg_one_pow_mul_self {R : Type*} [CommRing R] (n : ℕ) :
    (-1 : R) ^ n * (-1) ^ n = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- The number of pairs `b < a` with `b` and `a` in a finite set of a linear order, as a sign. -/
theorem prod_neg_one_pow_card_lt {α : Type*} [LinearOrder α] (M : Finset α) :
    ∏ j ∈ M, (-1 : ℤ) ^ #(M.filter (· < j)) = (-1) ^ M.card.choose 2 := by
  induction M using Finset.induction_on_max with
  | empty => simp
  | insert a M hM ih =>
    have ha : a ∉ M := fun h => (hM a h).false
    rw [prod_insert ha, card_insert_of_notMem ha, Nat.choose_succ_succ', Nat.choose_one_right,
      pow_add, ← ih]
    congr 1
    · rw [filter_insert, if_neg (lt_irrefl a), filter_true_of_mem hM]
    · refine prod_congr rfl fun j hj => ?_
      rw [filter_insert, if_neg (hM j hj).not_gt]

theorem card_filter_lt_toLex (S : Finset (Coord d)) (j : Fin d) (i : Fin 2) :
    #(S.filter (· < toLex (j, i))) = #((slice 0 S).filter (· < j)) +
      #((slice 1 S).filter (· < j)) + if i = 1 ∧ j ∈ slice 0 S then 1 else 0 := by
  rw [card_eq_card_slice (S.filter (· < toLex (j, i)))]
  have h1 : slice 1 (S.filter (· < toLex (j, i))) = (slice 1 S).filter (· < j) := by
    ext a
    fin_cases i <;> simp [Prod.Lex.toLex_lt_toLex]
  have h0 : slice 0 (S.filter (· < toLex (j, i))) =
      if i = 1 ∧ j ∈ slice 0 S then insert j ((slice 0 S).filter (· < j))
      else (slice 0 S).filter (· < j) := by
    ext a
    split_ifs with h
    · obtain ⟨rfl, hj⟩ := h
      rcases eq_or_ne a j with rfl | ha <;> simp_all [Prod.Lex.toLex_lt_toLex]
    · rcases eq_or_ne a j with rfl | ha <;> fin_cases i <;>
        simp_all [Prod.Lex.toLex_lt_toLex]
  rw [h0, h1]
  split_ifs <;> simp [add_comm, add_left_comm]

/-- The place in the complement: the indices in exactly one slice below, and the twin. -/
theorem placeSign_compl_toLex (S : Finset (Coord d)) (j : Fin d) (i : Fin 2) :
    Coord.placeSign (toLex (j, i)) Sᶜ =
      (-1) ^ #((symmDiff (slice 0 S) (slice 1 S)).filter (· < j)) *
        if i = 1 ∧ j ∉ slice 0 S then -1 else 1 := by
  rw [Coord.placeSign, card_filter_lt_toLex, pow_add, slice_compl, slice_compl]
  congr 1
  · have hX := card_sdiff_add_card_inter ((slice 0 S)ᶜ.filter (· < j))
      ((slice 1 S)ᶜ.filter (· < j))
    have hY := card_sdiff_add_card_inter ((slice 1 S)ᶜ.filter (· < j))
      ((slice 0 S)ᶜ.filter (· < j))
    rw [inter_comm ((slice 1 S)ᶜ.filter (· < j))] at hY
    have hsd : (symmDiff (slice 0 S) (slice 1 S)).filter (· < j) =
        ((slice 0 S)ᶜ.filter (· < j) \ (slice 1 S)ᶜ.filter (· < j)) ∪
          ((slice 1 S)ᶜ.filter (· < j) \ (slice 0 S)ᶜ.filter (· < j)) := by
      ext a
      rcases lt_or_ge a j with hj | hj <;> simp [mem_symmDiff, hj, hj.not_gt]
      tauto
    rw [← hX, ← hY, hsd, card_union_of_disjoint disjoint_sdiff_sdiff]
    simp only [pow_add]
    linear_combination ((-1 : ℤ) ^ #((slice 0 S)ᶜ.filter (· < j) \ (slice 1 S)ᶜ.filter (· < j)) *
      (-1) ^ #((slice 1 S)ᶜ.filter (· < j) \ (slice 0 S)ᶜ.filter (· < j))) *
      neg_one_pow_mul_self (R := ℤ) #((slice 0 S)ᶜ.filter (· < j) ∩ (slice 1 S)ᶜ.filter (· < j))
  · simp only [mem_compl]
    split_ifs <;> simp_all

/-- The sign of a monomial times the complementary one. -/
theorem prod_placeSign_compl (S : Finset (Coord d)) :
    ∏ a ∈ S, Coord.placeSign a Sᶜ =
      (-1) ^ ((symmDiff (slice 0 S) (slice 1 S)).card.choose 2 +
        (slice 1 S \ slice 0 S).card) := by
  let X : Fin d → Fin 2 → ℤ := fun j i =>
    if toLex (j, i) ∈ S then Coord.placeSign (toLex (j, i)) Sᶜ else 1
  have h1 : ∏ a ∈ S, Coord.placeSign a Sᶜ = ∏ j, X j 0 * X j 1 := by
    calc ∏ a ∈ S, Coord.placeSign a Sᶜ
        = ∏ a : Coord d, if a ∈ S then Coord.placeSign a Sᶜ else 1 :=
          (Fintype.prod_ite_mem S _).symm
      _ = ∏ x : Fin d × Fin 2, X x.1 x.2 := (toLex.prod_comp _).symm
      _ = _ := by rw [Fintype.prod_prod_type]; simp [Fin.prod_univ_two]
  have h2 : ∀ j, X j 0 * X j 1 =
      (if j ∈ symmDiff (slice 0 S) (slice 1 S) then
        (-1) ^ #((symmDiff (slice 0 S) (slice 1 S)).filter (· < j)) else 1) *
      if j ∈ slice 1 S \ slice 0 S then -1 else 1 := fun j => by
    by_cases hx : toLex (j, (0 : Fin 2)) ∈ S <;> by_cases hy : toLex (j, (1 : Fin 2)) ∈ S <;>
      simp [X, hx, hy, placeSign_compl_toLex, mem_symmDiff, neg_one_pow_mul_self]
  rw [h1, Finset.prod_congr rfl fun j _ => h2 j, prod_mul_distrib, Fintype.prod_ite_mem,
    Fintype.prod_ite_mem, prod_const, prod_neg_one_pow_card_lt, pow_add]

/-- The sign of primitive invariant forms: with `h` of degree `d = 2 k`, killed by the standard
form, the coefficient at the complement, with the sign of the product of the monomials, is
`(-1)^k` times the one of the image under multiplication by `i` at `S`. -/
theorem placeSign_mul_apply_compl {k : ℕ} (hd : d = 2 * k) {h : Finset (Coord d) → ℝ}
    (hL : ∀ P Q : Finset (Fin d), #(P) + #(Q) = d + 2 →
      ∑ j ∈ P ∩ Q, h (ofSlices (P.erase j) (Q.erase j)) = 0)
    {S : Finset (Coord d)} (hS : S.card = d) :
    ((∏ a ∈ S, Coord.placeSign a Sᶜ : ℤ) : ℝ) * h Sᶜ = (-1) ^ k *
      ((-1) ^ #(slice 1 S \ slice 0 S) * h (ofSlices (slice 1 S) (slice 0 S))) := by
  set P := slice 0 S with hP
  set Q := slice 1 S with hQ
  have hPQ : #(P) + #(Q) = d := (card_eq_card_slice S).symm.trans hS
  set p := #(P ∩ Q) with hp
  have hM : #(symmDiff P Q) + 2 * p = d := by
    rw [symmDiff_def, sup_eq_union, card_union_of_disjoint disjoint_sdiff_sdiff]
    have := card_sdiff_add_card_inter P Q
    have := card_sdiff_add_card_inter Q P
    rw [inter_comm Q P] at this
    omega
  have hR : #(symmDiff P Q)ᶜ = 2 * p := by
    rw [card_compl, Fintype.card_fin]; omega
  have hsub : P ∩ Q ⊆ (symmDiff P Q)ᶜ := by
    intro a; simp; tauto
  have key := apply_sdiff_eq_neg_one_pow_mul hR hsub rfl
    (f := fun U => h (ofSlices ((Q \ P) ∪ U) ((P \ Q) ∪ U))) (fun U hU hc => by
      have hd' : ∀ a ∈ U, a ∉ Q \ P ∧ a ∉ P \ Q := fun a ha => by
        have := hU ha; simp at this ⊢; tauto
      have hI : ((Q \ P) ∪ U) ∩ ((P \ Q) ∪ U) = U := by
        ext a; have := hd' a; simp at this ⊢; tauto
      refine Eq.trans (sum_congr hI.symm fun a ha => ?_) (hL _ _ ?_)
      · have := hd' a (hI.subset ha)
        congr 2 <;>
          (ext x; simp only [mem_union, mem_erase, mem_sdiff] at this ⊢
           by_cases hx : x = a <;> [subst hx; skip] <;> tauto)
      · rw [card_union_of_disjoint (disjoint_right.mpr fun a ha => (hd' a ha).1),
          card_union_of_disjoint (disjoint_right.mpr fun a ha => (hd' a ha).2), hc]
        have := card_sdiff_add_card_inter P Q
        have := card_sdiff_add_card_inter Q P
        rw [inter_comm Q P] at this
        omega)
  have hflip : h Sᶜ = (-1) ^ p * h (ofSlices Q P) := by
    refine Eq.trans (congrArg h (ext_slice ?_ ?_)) (key.trans (congrArg _ (congrArg h ?_)))
    · ext a; simp [P, Q]; tauto
    · ext a; simp [P, Q]; tauto
    · congr 1 <;> (ext a; simp; tauto)
  rw [prod_placeSign_compl, hflip]
  push_cast
  have hm : #(symmDiff P Q) = #(P \ Q) + #(Q \ P) :=
    card_union_of_disjoint disjoint_sdiff_sdiff
  obtain ⟨q, hq⟩ : ∃ q, #(symmDiff P Q) = 2 * q := ⟨k - p, by omega⟩
  have hch : (-1 : ℝ) ^ (#(symmDiff P Q)).choose 2 = (-1) ^ q := by
    have e : (2 * q).choose 2 = q * (2 * q - 1) := by
      rw [Nat.choose_two_right, mul_assoc, Nat.mul_div_cancel_left _ two_pos]
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · simp [hq]
    · rw [hq, e, mul_comm, pow_mul]
      rw [Odd.neg_one_pow ⟨q - 1, by omega⟩]
  rw [pow_add, hch, show k = q + p by omega, pow_add]
  ring

end HodgeRiemann
