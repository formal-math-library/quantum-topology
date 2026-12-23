/-
Lemmas on the Hogancamp–Mellit recursion: the unfolding rules of the family `p(v, w)`,
its admissibility and the uniqueness of admissible assignments.
-/
import Canon.TorusLinkHomology.HogancampMellit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Lemmas on the Hogancamp–Mellit family

* `HogancampMellit.poly_append_true_true` and its companions unfold `poly` along the last digits.
* `HogancampMellit.pair_induction` is the induction principle that follows the recursion.
* `HogancampMellit.isAdmissible_poly`: the family is an admissible assignment.
* `HogancampMellit.IsAdmissible.eq_poly`: every admissible assignment is the family.
* `HogancampMellit.poly_comm`: symmetry in the two sequences.
* `HogancampMellit.poly_pair_false`, `HogancampMellit.poly_pair_false_triple_false`: the values
  for the Hopf link and the trefoil.
* `HogancampMellit.poly_torus_four_six`: the value `p(0000, 000000)` for the torus link
  `T(4, 6)`, Example 1.3 of Hogancamp and Mellit.
* `HogancampMellit.poly_replicate_true`: the value `p(1ˡ, 1ˡ)` of their Example 4.7.
* `HogancampMellit.poly_true_true_false_false`: the value `p(1100, 110000)` of their
  Example 4.8.
-/

noncomputable section

namespace HogancampMellit

open MvPolynomial

/-- The variable `q` is not the constant `1`. -/
theorem q_ne_one : q ≠ 1 := by
  intro h
  have h1 : (X 0 : MvPolynomial (Fin 3) ℚ) = 1 := by
    apply IsFractionRing.injective (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ))
    rw [map_one]
    exact h
  have := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) h1
  simp at this

/-- The denominator `1 - q` does not vanish. -/
theorem one_sub_q_ne_zero : (1 : FractionRing (MvPolynomial (Fin 3) ℚ)) - q ≠ 0 :=
  sub_ne_zero.mpr (Ne.symm q_ne_one)

/-- The variable `q` is not zero. -/
theorem q_ne_zero : q ≠ 0 := by
  intro h
  have h1 : (X 0 : MvPolynomial (Fin 3) ℚ) = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ))
    rw [map_zero]
    exact h
  exact MvPolynomial.X_ne_zero _ h1

/-- The variable `a` is not zero. -/
theorem a_ne_zero : a ≠ 0 := by
  intro h
  have h1 : (X 2 : MvPolynomial (Fin 3) ℚ) = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ))
    rw [map_zero]
    exact h
  exact MvPolynomial.X_ne_zero _ h1

/-- The variable `t` is not zero. -/
theorem t_ne_zero : t ≠ 0 := by
  intro h
  have h1 : (X 1 : MvPolynomial (Fin 3) ℚ) = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ))
    rw [map_zero]
    exact h
  exact MvPolynomial.X_ne_zero _ h1

/-- The value of the family on an empty first sequence. -/
theorem poly_nil_left (w : List Bool) : poly [] w = ((1 + a) / (1 - q)) ^ w.length := by
  rw [poly]
  simp

/-- The value of the family on an empty second sequence. -/
theorem poly_nil_right (v : List Bool) : poly v [] = ((1 + a) / (1 - q)) ^ v.length := by
  rw [poly]
  rcases h : v.getLast? with _ | b
  · simp [List.getLast?_eq_none_iff.mp h]
  · cases b <;> simp

/-- Unfolding of the family when both sequences end in a one. -/
theorem poly_append_true_true (v w : List Bool) :
    poly (v ++ [true]) (w ++ [true]) = (t ^ v.count true + a) * poly v w := by
  rw [poly]
  split <;> simp_all

/-- Unfolding of the family when the first sequence ends in a zero and the second in a one. -/
theorem poly_append_false_true (v w : List Bool) :
    poly (v ++ [false]) (w ++ [true]) = poly v (true :: w) := by
  rw [poly]
  split <;> simp_all

/-- Unfolding of the family when the first sequence ends in a one and the second in a zero. -/
theorem poly_append_true_false (v w : List Bool) :
    poly (v ++ [true]) (w ++ [false]) = poly (true :: v) w := by
  rw [poly]
  split <;> simp_all

/-- Unfolding of the family when both sequences end in a zero and the rest of the first has
no one. -/
theorem poly_append_false_false_of_eq (v w : List Bool) (h : v.count true = 0) :
    poly (v ++ [false]) (w ++ [false]) = (1 - q)⁻¹ * poly (true :: v) (true :: w) := by
  rw [poly]
  split <;> simp_all

/-- Unfolding of the family when both sequences end in a zero and the rest of the first has
a one. -/
theorem poly_append_false_false_of_ne (v w : List Bool) (h : v.count true ≠ 0) :
    poly (v ++ [false]) (w ++ [false]) =
      t⁻¹ ^ v.count true * poly (true :: v) (true :: w) +
        q * t⁻¹ ^ v.count true * poly (false :: v) (false :: w) := by
  rw [poly]
  split <;> simp_all

/-- An induction principle for pairs of binary sequences that follows the recursion of `poly`:
a property holds for all pairs once it holds when one sequence is empty and is inherited along
each of the five recursive calls. -/
theorem pair_induction {C : List Bool → List Bool → Prop}
    (nil_left : ∀ w, C [] w) (nil_right : ∀ v, C v [])
    (tt : ∀ v w, C v w → C (v ++ [true]) (w ++ [true]))
    (ft : ∀ v w, C v (true :: w) → C (v ++ [false]) (w ++ [true]))
    (tf : ∀ v w, C (true :: v) w → C (v ++ [true]) (w ++ [false]))
    (ff₀ : ∀ v w, v.count true = 0 → C (true :: v) (true :: w) → C (v ++ [false]) (w ++ [false]))
    (ff : ∀ v w, v.count true ≠ 0 → C (true :: v) (true :: w) → C (false :: v) (false :: w) →
      C (v ++ [false]) (w ++ [false])) :
    ∀ v w, C v w := by
  intro v w
  induction v, w using poly.induct with
  | case1 v w hv =>
    rw [List.getLast?_eq_none_iff.mp hv]
    exact nil_left w
  | case2 v w hw _ =>
    rw [List.getLast?_eq_none_iff.mp hw]
    exact nil_right v
  | case3 v w hv hw ih =>
    rw [← List.dropLast_append_getLast? _ hv, ← List.dropLast_append_getLast? _ hw]
    exact tt _ _ ih
  | case4 v w hv hw ih =>
    rw [← List.dropLast_append_getLast? _ hv, ← List.dropLast_append_getLast? _ hw]
    exact ft _ _ ih
  | case5 v w hv hw ih =>
    rw [← List.dropLast_append_getLast? _ hv, ← List.dropLast_append_getLast? _ hw]
    exact tf _ _ ih
  | case6 v w hv hw h0 ih =>
    rw [← List.dropLast_append_getLast? _ hv, ← List.dropLast_append_getLast? _ hw]
    exact ff₀ _ _ h0 ih
  | case7 v w hv hw h0 ih1 ih2 =>
    rw [← List.dropLast_append_getLast? _ hv, ← List.dropLast_append_getLast? _ hw]
    exact ff _ _ h0 ih1 ih2

/-- `q` lies in the coefficient semiring. -/
theorem q_mem_coeffSemiring : q ∈ coeffSemiring :=
  Subsemiring.subset_closure (by simp)

/-- `t` lies in the coefficient semiring. -/
theorem t_mem_coeffSemiring : t ∈ coeffSemiring :=
  Subsemiring.subset_closure (by simp)

/-- `t⁻¹` lies in the coefficient semiring. -/
theorem inv_t_mem_coeffSemiring : t⁻¹ ∈ coeffSemiring :=
  Subsemiring.subset_closure (by simp)

/-- `a` lies in the coefficient semiring. -/
theorem a_mem_coeffSemiring : a ∈ coeffSemiring :=
  Subsemiring.subset_closure (by simp)

/-- `(1 - q)⁻¹` lies in the coefficient semiring. -/
theorem inv_one_sub_q_mem_coeffSemiring : (1 - q)⁻¹ ∈ coeffSemiring :=
  Subsemiring.subset_closure (by simp)

/-- The value `(1 + a) / (1 - q)` of the recursion on one strand lies in the coefficient
semiring. -/
theorem unknot_mem_coeffSemiring : (1 + a) / (1 - q) ∈ coeffSemiring := by
  rw [div_eq_mul_inv]
  exact mul_mem (add_mem (one_mem _) a_mem_coeffSemiring) inv_one_sub_q_mem_coeffSemiring

/-- A sequence without ones is unchanged when a zero moves from its end to its front. -/
theorem cons_false_eq_append_false {v : List Bool} (h : v.count true = 0) :
    false :: v = v ++ [false] := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    cases b
    · simp only [List.count_cons_of_ne (by decide : (false : Bool) ≠ true)] at h
      rw [List.cons_append, ← ih h]
    · simp at h

/-- A sequence of zeros has no ones. -/
theorem count_true_replicate_false (n : ℕ) : (List.replicate n false).count true = 0 := by
  simp [List.count_replicate]

/-- A sequence without ones is a sequence of zeros. -/
theorem eq_replicate_of_count_true_eq_zero {v : List Bool} (h : v.count true = 0) :
    v = List.replicate v.length false := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    cases b
    · simp only [List.count_cons_of_ne (by decide : (false : Bool) ≠ true)] at h
      rw [List.length_cons, List.replicate_succ, ← ih h]
    · simp at h

/-- On pairs with equally many ones the values of `poly` lie in `ℕ[q, t^{±1}, a, (1 - q)⁻¹]`. -/
theorem poly_mem_coeffSemiring (v w : List Bool) (h : v.count true = w.count true) :
    poly v w ∈ coeffSemiring := by
  induction v, w using pair_induction with
  | nil_left w =>
    rw [poly_nil_left]
    exact pow_mem unknot_mem_coeffSemiring _
  | nil_right v =>
    rw [poly_nil_right]
    exact pow_mem unknot_mem_coeffSemiring _
  | tt v w ih =>
    rw [poly_append_true_true]
    refine mul_mem (add_mem (pow_mem t_mem_coeffSemiring _) a_mem_coeffSemiring) (ih ?_)
    simpa using h
  | ft v w ih =>
    rw [poly_append_false_true]
    exact ih (by simpa using h)
  | tf v w ih =>
    rw [poly_append_true_false]
    exact ih (by simpa using h)
  | ff₀ v w h0 ih =>
    rw [poly_append_false_false_of_eq _ _ h0]
    exact mul_mem inv_one_sub_q_mem_coeffSemiring (ih (by simpa using h))
  | ff v w h0 ih1 ih2 =>
    rw [poly_append_false_false_of_ne _ _ h0]
    exact add_mem (mul_mem (pow_mem inv_t_mem_coeffSemiring _) (ih1 (by simpa using h)))
      (mul_mem (mul_mem q_mem_coeffSemiring (pow_mem inv_t_mem_coeffSemiring _))
        (ih2 (by simpa using h)))

/-- The family `poly`, restricted to pairs with equally many ones, is admissible. -/
theorem isAdmissible_poly : IsAdmissible fun v w _ => poly v w := by
  refine ⟨fun v w h => poly_mem_coeffSemiring v w h, fun n _ => ?_, fun m _ => ?_,
    fun v w _ _ => poly_append_true_true v w, fun v w _ _ => poly_append_false_true v w,
    fun v w _ _ => poly_append_true_false v w, fun v w h _ _ => ?_⟩
  · simp [poly_nil_left]
  · simp [poly_nil_right]
  · show poly (v ++ [false]) (w ++ [false]) = t⁻¹ ^ v.count true * poly (true :: v) (true :: w) +
      q * t⁻¹ ^ v.count true * poly (false :: v) (false :: w)
    by_cases h0 : v.count true = 0
    · have hw0 : w.count true = 0 := by simpa [h0] using h.symm
      rw [cons_false_eq_append_false h0, cons_false_eq_append_false hw0,
        poly_append_false_false_of_eq _ _ h0, h0]
      have := one_sub_q_ne_zero
      field_simp
      ring
    · exact poly_append_false_false_of_ne v w h0

/-- Every admissible assignment agrees with `poly` on all pairs with equally many ones. -/
theorem IsAdmissible.eq_poly
    {p : (v w : List Bool) → v.count true = w.count true → FractionRing (MvPolynomial (Fin 3) ℚ)}
    (hp : IsAdmissible p) (v w : List Bool) (h : v.count true = w.count true) :
    p v w h = poly v w := by
  obtain ⟨-, h1, h1', h2, h3, h4, h5⟩ := hp
  have congr_p : ∀ (v₁ v₂ w₁ w₂ : List Bool) (_ : v₁ = v₂) (_ : w₁ = w₂)
      (h₁ : v₁.count true = w₁.count true) (h₂ : v₂.count true = w₂.count true),
      p v₁ w₁ h₁ = p v₂ w₂ h₂ := by
    intro v₁ v₂ w₁ w₂ ev ew h₁ h₂
    subst ev ew
    rfl
  induction v, w using pair_induction with
  | nil_left w =>
    have hw : w.count true = 0 := by simpa using h.symm
    rw [poly_nil_left, congr_p [] [] w _ rfl (eq_replicate_of_count_true_eq_zero hw) h
      (by rw [count_true_replicate_false]; rfl),
      h1]
  | nil_right v =>
    have hv : v.count true = 0 := by simpa using h
    rw [poly_nil_right, congr_p v _ [] [] (eq_replicate_of_count_true_eq_zero hv) rfl h
      (by rw [count_true_replicate_false]; rfl),
      h1']
  | tt v w ih =>
    have h' : v.count true = w.count true := by simpa using h
    rw [poly_append_true_true, h2 v w h h', ih h']
  | ft v w ih =>
    have h' : v.count true = (true :: w).count true := by simpa using h
    rw [poly_append_false_true, h3 v w h h', ih h']
  | tf v w ih =>
    have h' : (true :: v).count true = w.count true := by simpa using h
    rw [poly_append_true_false, h4 v w h h', ih h']
  | ff₀ v w h0 ih =>
    have hvw : v.count true = w.count true := by simpa using h
    have hw0 : w.count true = 0 := by rw [← hvw, h0]
    have h' : (true :: v).count true = (true :: w).count true := by simpa using h
    have h'' : (false :: v).count true = (false :: w).count true := by simpa using h
    have key := h5 v w h h' h''
    rw [congr_p (false :: v) (v ++ [false]) (false :: w) (w ++ [false])
      (cons_false_eq_append_false h0) (cons_false_eq_append_false hw0) h'' h, ih h', h0] at key
    rw [poly_append_false_false_of_eq _ _ h0]
    have hq := one_sub_q_ne_zero
    rw [eq_inv_mul_iff_mul_eq₀ hq]
    linear_combination key
  | ff v w h0 ih1 ih2 =>
    have h' : (true :: v).count true = (true :: w).count true := by simpa using h
    have h'' : (false :: v).count true = (false :: w).count true := by simpa using h
    rw [poly_append_false_false_of_ne _ _ h0, h5 v w h h' h'', ih1 h', ih2 h'']

/-- On pairs with equally many ones the family is symmetric in its two arguments. -/
theorem poly_comm (v w : List Bool) (h : v.count true = w.count true) :
    poly v w = poly w v := by
  induction v, w using pair_induction with
  | nil_left w => rw [poly_nil_left, poly_nil_right]
  | nil_right v => rw [poly_nil_left, poly_nil_right]
  | tt v w ih =>
    have h' : v.count true = w.count true := by simpa using h
    rw [poly_append_true_true, poly_append_true_true, ih h', h']
  | ft v w ih =>
    rw [poly_append_false_true, poly_append_true_false, ih (by simpa using h)]
  | tf v w ih =>
    rw [poly_append_true_false, poly_append_false_true, ih (by simpa using h)]
  | ff₀ v w h0 ih =>
    have hvw : v.count true = w.count true := by simpa using h
    have hw0 : w.count true = 0 := by rw [← hvw, h0]
    rw [poly_append_false_false_of_eq _ _ h0, poly_append_false_false_of_eq _ _ hw0,
      ih (by simpa using h)]
  | ff v w h0 ih1 ih2 =>
    have hvw : v.count true = w.count true := by simpa using h
    have hw0 : w.count true ≠ 0 := by rwa [← hvw]
    rw [poly_append_false_false_of_ne _ _ h0, poly_append_false_false_of_ne _ _ hw0,
      ih1 (by simpa using h), ih2 (by simpa using h), hvw]

/-- Relation (3.8) of Hogancamp and Mellit: for zero sequences the fifth relation solves to
`p(0ᵐ⁺¹, 0ⁿ⁺¹) = (1 - q)⁻¹ p(10ᵐ, 10ⁿ)`. -/
theorem poly_replicate_succ (m n : ℕ) :
    poly (List.replicate (m + 1) false) (List.replicate (n + 1) false) =
      (1 - q)⁻¹ * poly (true :: List.replicate m false) (true :: List.replicate n false) := by
  rw [List.replicate_succ', List.replicate_succ',
    poly_append_false_false_of_eq _ _ (count_true_replicate_false m)]

/-! ### Small values -/

/-- `p(∅, ∅) = 1`. -/
theorem poly_nil : poly [] [] = 1 := by
  simp [poly_nil_left]

/-- `p(1, 1) = 1 + a`. -/
theorem poly_singleton_true : poly [true] [true] = 1 + a := by
  simpa [poly_nil] using poly_append_true_true [] []

/-- `p(11, 11) = (t + a)(1 + a)`. -/
theorem poly_pair_true : poly [true, true] [true, true] = (t + a) * (1 + a) := by
  simpa [poly_singleton_true] using poly_append_true_true [true] [true]

/-- `p(0, 0) = (1 + a) / (1 - q)`. -/
theorem poly_singleton_false : poly [false] [false] = (1 + a) / (1 - q) := by
  have h := poly_append_false_false_of_eq [] [] rfl
  rw [poly_singleton_true] at h
  rw [show ([false] : List Bool) = [] ++ [false] from rfl, h, div_eq_mul_inv, mul_comm]

/-- `p(01, 01) = (1 + a)² / (1 - q)`. -/
theorem poly_false_true : poly [false, true] [false, true] = (1 + a) ^ 2 / (1 - q) := by
  have h := poly_append_true_true [false] [false]
  rw [poly_singleton_false] at h
  rw [show ([false, true] : List Bool) = [false] ++ [true] from rfl, h]
  simp only [List.count_cons_of_ne (by decide : (false : Bool) ≠ true), List.count_nil, pow_zero]
  ring

/-- `p(10, 10) = t⁻¹ (t + a)(1 + a) + q t⁻¹ (1 + a)² / (1 - q)`. -/
theorem poly_true_false :
    poly [true, false] [true, false] =
      t⁻¹ * ((t + a) * (1 + a)) + q * t⁻¹ * ((1 + a) ^ 2 / (1 - q)) := by
  have h := poly_append_false_false_of_ne [true] [true] (by decide)
  rw [poly_pair_true, poly_false_true] at h
  rw [show ([true, false] : List Bool) = [true] ++ [false] from rfl, h]
  simp

/-- `p(00, 00) = t⁻¹ (1 + a)(q + t - q t + a) / (1 - q)²`, the value for the Hopf link. -/
theorem poly_pair_false :
    poly [false, false] [false, false] =
      t⁻¹ * ((1 + a) * (q + t - q * t + a)) / (1 - q) ^ 2 := by
  have h := poly_append_false_false_of_eq [false] [false] rfl
  rw [poly_true_false] at h
  rw [show ([false, false] : List Bool) = [false] ++ [false] from rfl, h]
  have hq := one_sub_q_ne_zero
  have ht := t_ne_zero
  field_simp
  ring

/-- `p(1, 10ᵏ) = 1 + a` for every `k`. -/
theorem poly_singleton_true_cons_replicate (k : ℕ) :
    poly [true] (true :: List.replicate k false) = 1 + a := by
  induction k with
  | zero => exact poly_singleton_true
  | succ k ih =>
    have h := poly_append_true_false [] (true :: List.replicate k false)
    rw [List.replicate_succ', ← List.cons_append]
    exact h.trans ih

/-- `p(0, 0ⁿ) = (1 + a) / (1 - q)` for `n ≥ 1`. -/
theorem poly_singleton_false_replicate (n : ℕ) :
    poly [false] (List.replicate (n + 1) false) = (1 + a) / (1 - q) := by
  have h := poly_append_false_false_of_eq [] (List.replicate n false) rfl
  rw [poly_singleton_true_cons_replicate] at h
  rw [List.replicate_succ']
  exact h.trans (by rw [div_eq_mul_inv, mul_comm])

/-- `p(10, 100) = t⁻¹ (1 + a)(q + t + a)`. -/
theorem poly_true_false_true_false_false :
    poly [true, false] [true, false, false] = t⁻¹ * ((1 + a) * (q + t + a)) := by
  have h1 : poly [true, true] [true, true, false] = (t + a) * (1 + a) :=
    (poly_append_true_false [true] [true, true]).trans poly_pair_true
  have h2 : poly [true] [true, false] = 1 + a := poly_singleton_true_cons_replicate 1
  have h3 : poly [true, false] [false, true] = 1 + a :=
    (poly_append_false_true [true] [false]).trans h2
  have h4 : poly [false, true] [false, true, false] = 1 + a :=
    (poly_append_true_false [false] [false, true]).trans h3
  have h := poly_append_false_false_of_ne [true] [true, false] (by decide)
  rw [h1, h4] at h
  refine h.trans ?_
  simp
  ring

/-- `p(00, 000) = t⁻¹ (1 + a)(q + t + a) / (1 - q)`, the value for the trefoil. -/
theorem poly_pair_false_triple_false :
    poly [false, false] [false, false, false] = t⁻¹ * ((1 + a) * (q + t + a)) / (1 - q) := by
  have h := poly_append_false_false_of_eq [false] [false, false] rfl
  rw [poly_true_false_true_false_false] at h
  exact h.trans (by rw [div_eq_mul_inv, mul_comm])

/-! ### Values along the recursion

The recursion is run on the pairs of binary sequences that are needed for `p(0000, 000000)`, the
value for the torus link `T(4, 6)` of Example 1.3 of Hogancamp and Mellit, and for
`p(1100, 110000)`, the value in their Example 4.8. Each theorem `poly_value_v_w` gives the value
on one pair in which both sequences end in the same digit (the pairs that end in different
digits are renamings of these), cleared of denominators: a power of `t` times a power of `1 - q`
times the value is a polynomial in `q`, `t`, `a`. -/

/-- The fifth relation, cleared of the inverse of `t`. -/
theorem pow_mul_poly_append_false_false (v w : List Bool) (h : v.count true ≠ 0) :
    t ^ v.count true * poly (v ++ [false]) (w ++ [false]) =
      poly (true :: v) (true :: w) + q * poly (false :: v) (false :: w) := by
  have ht : t ^ v.count true * t⁻¹ ^ v.count true = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ t_ne_zero, one_pow]
  rw [poly_append_false_false_of_ne v w h]
  linear_combination (poly (true :: v) (true :: w) + q * poly (false :: v) (false :: w)) * ht

/-- Relation (3.8), cleared of the inverse of `1 - q`. -/
theorem one_sub_q_mul_poly_append_false_false (v w : List Bool) (h : v.count true = 0) :
    (1 - q) * poly (v ++ [false]) (w ++ [false]) = poly (true :: v) (true :: w) := by
  rw [poly_append_false_false_of_eq v w h, mul_inv_cancel_left₀ one_sub_q_ne_zero]

/-- The value `p(1, 1)`, cleared of denominators. -/
theorem poly_value_1_1 :
    poly [true] [true] =
      1 + a := by
  have h : poly [true] [true] = (t ^ (0 : ℕ) + a) * poly [] [] :=
    poly_append_true_true [] []
  have hA : poly [] [] = 1 := poly_nil
  linear_combination h + (t ^ (0 : ℕ) + a) * hA

/-- The value `p(11, 11)`, cleared of denominators. -/
theorem poly_value_11_11 :
    poly [true, true] [true, true] =
      t + a * (t + 1) + a ^ (2 : ℕ) := by
  have h : poly [true, true] [true, true] = (t ^ (1 : ℕ) + a) * poly [true] [true] :=
    poly_append_true_true [true] [true]
  linear_combination h + (t ^ (1 : ℕ) + a) * poly_value_1_1

/-- The value `p(111, 111)`, cleared of denominators. -/
theorem poly_value_111_111 :
    poly [true, true, true] [true, true, true] =
      t ^ (3 : ℕ) + a * (t ^ (3 : ℕ) + t ^ (2 : ℕ) + t) + a ^ (2 : ℕ) * (t ^ (2 : ℕ) + t + 1) +
        a ^ (3 : ℕ) := by
  have h : poly [true, true, true] [true, true, true] = (t ^ (2 : ℕ) + a) * poly [true, true]
      [true, true] :=
    poly_append_true_true [true, true] [true, true]
  linear_combination h + (t ^ (2 : ℕ) + a) * poly_value_11_11

/-- The value `p(1111, 1111)`, cleared of denominators. -/
theorem poly_value_1111_1111 :
    poly [true, true, true, true] [true, true, true, true] =
      t ^ (6 : ℕ) + a * (t ^ (6 : ℕ) + t ^ (5 : ℕ) + t ^ (4 : ℕ) + t ^ (3 : ℕ)) +
        a ^ (2 : ℕ) * (t ^ (5 : ℕ) + t ^ (4 : ℕ) + 2 * t ^ (3 : ℕ) + t ^ (2 : ℕ) + t) +
        a ^ (3 : ℕ) * (t ^ (3 : ℕ) + t ^ (2 : ℕ) + t + 1) + a ^ (4 : ℕ) := by
  have h : poly [true, true, true, true] [true, true, true, true] = (t ^ (3 : ℕ) + a) *
      poly [true, true, true] [true, true, true] :=
    poly_append_true_true [true, true, true] [true, true, true]
  linear_combination h + (t ^ (3 : ℕ) + a) * poly_value_111_111

/-- The value `p(11, 101)`, cleared of denominators. -/
theorem poly_value_11_101 :
    poly [true, true] [true, false, true] =
      t + a * (t + 1) + a ^ (2 : ℕ) := by
  have h : poly [true, true] [true, false, true] = (t ^ (1 : ℕ) + a) * poly [true] [true, false] :=
    poly_append_true_true [true] [true, false]
  have eA : poly [true] [true, false] = poly [true] [true] :=
    poly_append_true_false [] [true]
  rw [eA] at h
  linear_combination h + (t ^ (1 : ℕ) + a) * poly_value_1_1

/-- The value `p(1101, 0111)`, cleared of denominators. -/
theorem poly_value_1101_0111 :
    poly [true, true, false, true] [false, true, true, true] =
      t ^ (3 : ℕ) + a * (t ^ (3 : ℕ) + t ^ (2 : ℕ) + t) + a ^ (2 : ℕ) * (t ^ (2 : ℕ) + t + 1) +
        a ^ (3 : ℕ) := by
  have h : poly [true, true, false, true] [false, true, true, true] = (t ^ (2 : ℕ) + a) *
      poly [true, true, false] [false, true, true] :=
    poly_append_true_true [true, true, false] [false, true, true]
  have eA : poly [true, true, false] [false, true, true] = poly [true, true] [true, false, true] :=
    poly_append_false_true [true, true] [false, true]
  rw [eA] at h
  linear_combination h + (t ^ (2 : ℕ) + a) * poly_value_11_101

/-- The value `p(1110, 111000)`, cleared of denominators. -/
theorem poly_value_1110_111000 :
    t ^ (3 : ℕ) * poly [true, true, true, false] [true, true, true, false, false, false] =
      (t ^ (6 : ℕ) + q * t ^ (3 : ℕ)) + a * (t ^ (6 : ℕ) + t ^ (5 : ℕ) + q * t ^ (3 : ℕ) +
        t ^ (4 : ℕ) + q * t ^ (2 : ℕ) + t ^ (3 : ℕ) + q * t) + a ^ (2 : ℕ) * (t ^ (5 : ℕ) +
        t ^ (4 : ℕ) + q * t ^ (2 : ℕ) + 2 * t ^ (3 : ℕ) + q * t + t ^ (2 : ℕ) + q + t) +
        a ^ (3 : ℕ) * (t ^ (3 : ℕ) + t ^ (2 : ℕ) + q + t + 1) + a ^ (4 : ℕ) := by
  have h : t ^ (3 : ℕ) * poly [true, true, true, false] [true, true, true, false, false, false] =
      poly [true, true, true, true] [true, true, true, true, false, false] + q *
      poly [false, true, true, true] [false, true, true, true, false, false] :=
    pow_mul_poly_append_false_false [true, true, true] [true, true, true, false, false] (by decide)
  have eA : poly [true, true, true, true] [true, true, true, true, false, false] =
      poly [true, true, true, true] [true, true, true, true] :=
    (poly_append_true_false [true, true, true] [true, true, true, true, false]).trans <|
      poly_append_true_false [true, true, true] [true, true, true, true]
  have eB : poly [false, true, true, true] [false, true, true, true, false, false] =
      poly [true, true, false, true] [false, true, true, true] :=
    (poly_append_true_false [false, true, true] [false, true, true, true, false]).trans <|
      poly_append_true_false [true, false, true] [false, true, true, true]
  rw [eA, eB] at h
  linear_combination h + poly_value_1111_1111 + q * poly_value_1101_0111

/-- The value `p(111, 1101)`, cleared of denominators. -/
theorem poly_value_111_1101 :
    poly [true, true, true] [true, true, false, true] =
      t ^ (3 : ℕ) + a * (t ^ (3 : ℕ) + t ^ (2 : ℕ) + t) + a ^ (2 : ℕ) * (t ^ (2 : ℕ) + t + 1) +
        a ^ (3 : ℕ) := by
  have h : poly [true, true, true] [true, true, false, true] = (t ^ (2 : ℕ) + a) * poly [true, true]
      [true, true, false] :=
    poly_append_true_true [true, true] [true, true, false]
  have eA : poly [true, true] [true, true, false] = poly [true, true] [true, true] :=
    poly_append_true_false [true] [true, true]
  rw [eA] at h
  linear_combination h + (t ^ (2 : ℕ) + a) * poly_value_11_11

/-- The value `p(0110, 011000)`, cleared of denominators. -/
theorem poly_value_0110_011000 :
    t ^ (2 : ℕ) * poly [false, true, true, false] [false, true, true, false, false, false] =
      (t ^ (3 : ℕ) + q * t) + a * (t ^ (3 : ℕ) + q * t + t ^ (2 : ℕ) + q + t) +
        a ^ (2 : ℕ) * (t ^ (2 : ℕ) + q + t + 1) + a ^ (3 : ℕ) := by
  have h : t ^ (2 : ℕ) * poly [false, true, true, false] [false, true, true, false, false, false] =
      poly [true, false, true, true] [true, false, true, true, false, false] + q *
      poly [false, false, true, true] [false, false, true, true, false, false] :=
    pow_mul_poly_append_false_false [false, true, true] [false, true, true, false, false]
      (by decide)
  have eA : poly [true, false, true, true] [true, false, true, true, false, false] =
      poly [true, true, true] [true, true, false, true] :=
    (poly_append_true_false [true, false, true] [true, false, true, true, false]).trans <|
      (poly_append_true_false [true, true, false] [true, false, true, true]).trans <|
      poly_append_false_true [true, true, true] [true, false, true]
  have eB : poly [false, false, true, true] [false, false, true, true, false, false] =
      poly [true, true] [true, true] :=
    (poly_append_true_false [false, false, true] [false, false, true, true, false]).trans <|
      (poly_append_true_false [true, false, false] [false, false, true, true]).trans <|
      (poly_append_false_true [true, true, false] [false, false, true]).trans <|
      (poly_append_false_true [true, true] [true, false, false]).trans <|
      (poly_append_true_false [true] [true, true, false]).trans <| poly_append_true_false [true]
      [true, true]
  rw [eA, eB] at h
  linear_combination h + poly_value_111_1101 + q * poly_value_11_11

/-- The value `p(1100, 110000)`, cleared of denominators. -/
theorem poly_value_1100_110000 :
    t ^ (5 : ℕ) * poly [true, true, false, false] [true, true, false, false, false, false] =
      (t ^ (6 : ℕ) + q * t ^ (4 : ℕ) + q ^ (2 : ℕ) * t ^ (2 : ℕ) + q * t ^ (3 : ℕ)) +
        a * (t ^ (6 : ℕ) + q * t ^ (4 : ℕ) + t ^ (5 : ℕ) + q ^ (2 : ℕ) * t ^ (2 : ℕ) +
        2 * q * t ^ (3 : ℕ) + t ^ (4 : ℕ) + q ^ (2 : ℕ) * t + 2 * q * t ^ (2 : ℕ) + t ^ (3 : ℕ) +
        q * t) + a ^ (2 : ℕ) * (t ^ (5 : ℕ) + q * t ^ (3 : ℕ) + t ^ (4 : ℕ) + q ^ (2 : ℕ) * t +
        2 * q * t ^ (2 : ℕ) + 2 * t ^ (3 : ℕ) + 2 * q * t + t ^ (2 : ℕ) + q + t) +
        a ^ (3 : ℕ) * (t ^ (3 : ℕ) + q * t + t ^ (2 : ℕ) + q + t + 1) + a ^ (4 : ℕ) := by
  have h : t ^ (2 : ℕ) * poly [true, true, false, false] [true, true, false, false, false, false] =
      poly [true, true, true, false] [true, true, true, false, false, false] + q *
      poly [false, true, true, false] [false, true, true, false, false, false] :=
    pow_mul_poly_append_false_false [true, true, false] [true, true, false, false, false]
      (by decide)
  linear_combination (t ^ (3 : ℕ)) * h + poly_value_1110_111000 + (q * t) * poly_value_0110_011000

/-- The value `p(1111, 11101)`, cleared of denominators. -/
theorem poly_value_1111_11101 :
    poly [true, true, true, true] [true, true, true, false, true] =
      t ^ (6 : ℕ) + a * (t ^ (6 : ℕ) + t ^ (5 : ℕ) + t ^ (4 : ℕ) + t ^ (3 : ℕ)) +
        a ^ (2 : ℕ) * (t ^ (5 : ℕ) + t ^ (4 : ℕ) + 2 * t ^ (3 : ℕ) + t ^ (2 : ℕ) + t) +
        a ^ (3 : ℕ) * (t ^ (3 : ℕ) + t ^ (2 : ℕ) + t + 1) + a ^ (4 : ℕ) := by
  have h : poly [true, true, true, true] [true, true, true, false, true] = (t ^ (3 : ℕ) + a) *
      poly [true, true, true] [true, true, true, false] :=
    poly_append_true_true [true, true, true] [true, true, true, false]
  have eA : poly [true, true, true] [true, true, true, false] = poly [true, true, true]
      [true, true, true] :=
    poly_append_true_false [true, true] [true, true, true]
  rw [eA] at h
  linear_combination h + (t ^ (3 : ℕ) + a) * poly_value_111_111

/-- The value `p(101, 011)`, cleared of denominators. -/
theorem poly_value_101_011 :
    poly [true, false, true] [false, true, true] =
      t + a * (t + 1) + a ^ (2 : ℕ) := by
  have h : poly [true, false, true] [false, true, true] = (t ^ (1 : ℕ) + a) * poly [true, false]
      [false, true] :=
    poly_append_true_true [true, false] [false, true]
  have eA : poly [true, false] [false, true] = poly [true] [true] :=
    (poly_append_false_true [true] [false]).trans <| poly_append_true_false [] [true]
  rw [eA] at h
  linear_combination h + (t ^ (1 : ℕ) + a) * poly_value_1_1

/-- The value `p(0111, 01101)`, cleared of denominators. -/
theorem poly_value_0111_01101 :
    poly [false, true, true, true] [false, true, true, false, true] =
      t ^ (3 : ℕ) + a * (t ^ (3 : ℕ) + t ^ (2 : ℕ) + t) + a ^ (2 : ℕ) * (t ^ (2 : ℕ) + t + 1) +
        a ^ (3 : ℕ) := by
  have h : poly [false, true, true, true] [false, true, true, false, true] = (t ^ (2 : ℕ) + a) *
      poly [false, true, true] [false, true, true, false] :=
    poly_append_true_true [false, true, true] [false, true, true, false]
  have eA : poly [false, true, true] [false, true, true, false] = poly [true, false, true]
      [false, true, true] :=
    poly_append_true_false [false, true] [false, true, true]
  rw [eA] at h
  linear_combination h + (t ^ (2 : ℕ) + a) * poly_value_101_011

/-- The value `p(1110, 11010)`, cleared of denominators. -/
theorem poly_value_1110_11010 :
    t ^ (3 : ℕ) * poly [true, true, true, false] [true, true, false, true, false] =
      (t ^ (6 : ℕ) + q * t ^ (3 : ℕ)) + a * (t ^ (6 : ℕ) + t ^ (5 : ℕ) + q * t ^ (3 : ℕ) +
        t ^ (4 : ℕ) + q * t ^ (2 : ℕ) + t ^ (3 : ℕ) + q * t) + a ^ (2 : ℕ) * (t ^ (5 : ℕ) +
        t ^ (4 : ℕ) + q * t ^ (2 : ℕ) + 2 * t ^ (3 : ℕ) + q * t + t ^ (2 : ℕ) + q + t) +
        a ^ (3 : ℕ) * (t ^ (3 : ℕ) + t ^ (2 : ℕ) + q + t + 1) + a ^ (4 : ℕ) := by
  have h : t ^ (3 : ℕ) * poly [true, true, true, false] [true, true, false, true, false] =
      poly [true, true, true, true] [true, true, true, false, true] + q *
      poly [false, true, true, true] [false, true, true, false, true] :=
    pow_mul_poly_append_false_false [true, true, true] [true, true, false, true] (by decide)
  linear_combination h + poly_value_1111_11101 + q * poly_value_0111_01101

/-- The value `p(011, 0101)`, cleared of denominators. -/
theorem poly_value_011_0101 :
    poly [false, true, true] [false, true, false, true] =
      t + a * (t + 1) + a ^ (2 : ℕ) := by
  have h : poly [false, true, true] [false, true, false, true] = (t ^ (1 : ℕ) + a) *
      poly [false, true] [false, true, false] :=
    poly_append_true_true [false, true] [false, true, false]
  have eA : poly [false, true] [false, true, false] = poly [true] [true] :=
    (poly_append_true_false [false] [false, true]).trans <|
      (poly_append_false_true [true] [false]).trans <| poly_append_true_false [] [true]
  rw [eA] at h
  linear_combination h + (t ^ (1 : ℕ) + a) * poly_value_1_1

/-- The value `p(110, 1010)`, cleared of denominators. -/
theorem poly_value_110_1010 :
    t ^ (2 : ℕ) * poly [true, true, false] [true, false, true, false] =
      (t ^ (3 : ℕ) + q * t) + a * (t ^ (3 : ℕ) + q * t + t ^ (2 : ℕ) + q + t) +
        a ^ (2 : ℕ) * (t ^ (2 : ℕ) + q + t + 1) + a ^ (3 : ℕ) := by
  have h : t ^ (2 : ℕ) * poly [true, true, false] [true, false, true, false] =
      poly [true, true, true] [true, true, false, true] + q * poly [false, true, true]
      [false, true, false, true] :=
    pow_mul_poly_append_false_false [true, true] [true, false, true] (by decide)
  linear_combination h + poly_value_111_1101 + q * poly_value_011_0101

/-- The value `p(1101, 10101)`, cleared of denominators. -/
theorem poly_value_1101_10101 :
    t ^ (2 : ℕ) * poly [true, true, false, true] [true, false, true, false, true] =
      (t ^ (5 : ℕ) + q * t ^ (3 : ℕ)) + a * (t ^ (5 : ℕ) + q * t ^ (3 : ℕ) + t ^ (4 : ℕ) +
        q * t ^ (2 : ℕ) + 2 * t ^ (3 : ℕ) + q * t) + a ^ (2 : ℕ) * (t ^ (4 : ℕ) + q * t ^ (2 : ℕ) +
        2 * t ^ (3 : ℕ) + q * t + 2 * t ^ (2 : ℕ) + q + t) + a ^ (3 : ℕ) * (2 * t ^ (2 : ℕ) + q +
        t + 1) + a ^ (4 : ℕ) := by
  have h : poly [true, true, false, true] [true, false, true, false, true] = (t ^ (2 : ℕ) + a) *
      poly [true, true, false] [true, false, true, false] :=
    poly_append_true_true [true, true, false] [true, false, true, false]
  linear_combination (t ^ (2 : ℕ)) * h + (t ^ (2 : ℕ) + a) * poly_value_110_1010

/-- The value `p(10, 100)`, cleared of denominators. -/
theorem poly_value_10_100 :
    t * poly [true, false] [true, false, false] =
      (q + t) + a * (q + t + 1) + a ^ (2 : ℕ) := by
  have h : t ^ (1 : ℕ) * poly [true, false] [true, false, false] = poly [true, true]
      [true, true, false] + q * poly [false, true] [false, true, false] :=
    pow_mul_poly_append_false_false [true] [true, false] (by decide)
  have eA : poly [true, true] [true, true, false] = poly [true, true] [true, true] :=
    poly_append_true_false [true] [true, true]
  have eB : poly [false, true] [false, true, false] = poly [true] [true] :=
    (poly_append_true_false [false] [false, true]).trans <|
      (poly_append_false_true [true] [false]).trans <| poly_append_true_false [] [true]
  rw [eA, eB] at h
  linear_combination h + poly_value_11_11 + q * poly_value_1_1

/-- The value `p(101, 1001)`, cleared of denominators. -/
theorem poly_value_101_1001 :
    t * poly [true, false, true] [true, false, false, true] =
      (q * t + t ^ (2 : ℕ)) + a * (q * t + t ^ (2 : ℕ) + q + 2 * t) + a ^ (2 : ℕ) * (q + 2 * t +
        1) + a ^ (3 : ℕ) := by
  have h : poly [true, false, true] [true, false, false, true] = (t ^ (1 : ℕ) + a) *
      poly [true, false] [true, false, false] :=
    poly_append_true_true [true, false] [true, false, false]
  linear_combination t * h + (t ^ (1 : ℕ) + a) * poly_value_10_100

/-- The value `p(00, 000)`, cleared of denominators. -/
theorem poly_value_00_000 :
    t * (1 - q) * poly [false, false] [false, false, false] =
      (q + t) + a * (q + t + 1) + a ^ (2 : ℕ) := by
  have h : (1 - q) * poly [false, false] [false, false, false] = poly [true, false]
      [true, false, false] :=
    one_sub_q_mul_poly_append_false_false [false] [false, false] rfl
  linear_combination t * h + poly_value_10_100

/-- The value `p(001, 0001)`, cleared of denominators. -/
theorem poly_value_001_0001 :
    t * (1 - q) * poly [false, false, true] [false, false, false, true] =
      (q + t) + a * (2 * q + 2 * t + 1) + a ^ (2 : ℕ) * (q + t + 2) + a ^ (3 : ℕ) := by
  have h : poly [false, false, true] [false, false, false, true] = (t ^ (0 : ℕ) + a) *
      poly [false, false] [false, false, false] :=
    poly_append_true_true [false, false] [false, false, false]
  linear_combination (t * (1 - q)) * h + (t ^ (0 : ℕ) + a) * poly_value_00_000

/-- The value `p(010, 0010)`, cleared of denominators. -/
theorem poly_value_010_0010 :
    t ^ (2 : ℕ) * (1 - q) * poly [false, true, false] [false, false, true, false] =
      (-q ^ (2 : ℕ) * t - q * t ^ (2 : ℕ) + q ^ (2 : ℕ) + 2 * q * t + t ^ (2 : ℕ)) +
        a * (-q ^ (2 : ℕ) * t - q * t ^ (2 : ℕ) + q ^ (2 : ℕ) + q * t + t ^ (2 : ℕ) + 2 * q +
        2 * t) + a ^ (2 : ℕ) * (-q * t + 2 * q + 2 * t + 1) + a ^ (3 : ℕ) := by
  have h : t ^ (1 : ℕ) * poly [false, true, false] [false, false, true, false] =
      poly [true, false, true] [true, false, false, true] + q * poly [false, false, true]
      [false, false, false, true] :=
    pow_mul_poly_append_false_false [false, true] [false, false, true] (by decide)
  linear_combination (t * (1 - q)) * h + ((1 - q)) * poly_value_101_1001 + q * poly_value_001_0001

/-- The value `p(0101, 00101)`, cleared of denominators. -/
theorem poly_value_0101_00101 :
    t ^ (2 : ℕ) * (1 - q) * poly [false, true, false, true] [false, false, true, false, true] =
      (-q ^ (2 : ℕ) * t ^ (2 : ℕ) - q * t ^ (3 : ℕ) + q ^ (2 : ℕ) * t + 2 * q * t ^ (2 : ℕ) +
        t ^ (3 : ℕ)) + a * (-q ^ (2 : ℕ) * t ^ (2 : ℕ) - q * t ^ (3 : ℕ) + t ^ (3 : ℕ) +
        q ^ (2 : ℕ) + 4 * q * t + 3 * t ^ (2 : ℕ)) + a ^ (2 : ℕ) * (-q ^ (2 : ℕ) * t -
        2 * q * t ^ (2 : ℕ) + q ^ (2 : ℕ) + 3 * q * t + 3 * t ^ (2 : ℕ) + 2 * q + 3 * t) +
        a ^ (3 : ℕ) * (-q * t + 2 * q + 3 * t + 1) + a ^ (4 : ℕ) := by
  have h : poly [false, true, false, true] [false, false, true, false, true] = (t ^ (1 : ℕ) + a) *
      poly [false, true, false] [false, false, true, false] :=
    poly_append_true_true [false, true, false] [false, false, true, false]
  linear_combination (t ^ (2 : ℕ) * (1 - q)) * h + (t ^ (1 : ℕ) + a) * poly_value_010_0010

/-- The value `p(1010, 01010)`, cleared of denominators. -/
theorem poly_value_1010_01010 :
    t ^ (4 : ℕ) * (1 - q) * poly [true, false, true, false] [false, true, false, true, false] =
      (-q * t ^ (5 : ℕ) - q ^ (3 : ℕ) * t ^ (2 : ℕ) - 2 * q ^ (2 : ℕ) * t ^ (3 : ℕ) + t ^ (5 : ℕ) +
        q ^ (3 : ℕ) * t + 2 * q ^ (2 : ℕ) * t ^ (2 : ℕ) + 2 * q * t ^ (3 : ℕ)) +
        a * (-q * t ^ (5 : ℕ) - q ^ (3 : ℕ) * t ^ (2 : ℕ) - 2 * q ^ (2 : ℕ) * t ^ (3 : ℕ) -
        q * t ^ (4 : ℕ) + t ^ (5 : ℕ) - q ^ (2 : ℕ) * t ^ (2 : ℕ) + t ^ (4 : ℕ) + q ^ (3 : ℕ) +
        3 * q ^ (2 : ℕ) * t + 4 * q * t ^ (2 : ℕ) + 2 * t ^ (3 : ℕ) + q * t) +
        a ^ (2 : ℕ) * (-q * t ^ (4 : ℕ) - q ^ (3 : ℕ) * t - 3 * q ^ (2 : ℕ) * t ^ (2 : ℕ) -
        2 * q * t ^ (3 : ℕ) + t ^ (4 : ℕ) + q ^ (3 : ℕ) + 2 * q ^ (2 : ℕ) * t +
        2 * q * t ^ (2 : ℕ) + 2 * t ^ (3 : ℕ) + q ^ (2 : ℕ) + 3 * q * t + 2 * t ^ (2 : ℕ) + q + t) +
        a ^ (3 : ℕ) * (-q ^ (2 : ℕ) * t - 2 * q * t ^ (2 : ℕ) + q ^ (2 : ℕ) + 2 * q * t +
        2 * t ^ (2 : ℕ) + q + t + 1) + a ^ (4 : ℕ) := by
  have h : t ^ (2 : ℕ) * poly [true, false, true, false] [false, true, false, true, false] =
      poly [true, true, false, true] [true, false, true, false, true] + q *
      poly [false, true, false, true] [false, false, true, false, true] :=
    pow_mul_poly_append_false_false [true, false, true] [false, true, false, true] (by decide)
  linear_combination (t ^ (2 : ℕ) * (1 - q)) * h + ((1 - q)) * poly_value_1101_10101 +
    q * poly_value_0101_00101

/-- The value `p(1010, 101000)`, cleared of denominators. -/
theorem poly_value_1010_101000 :
    t ^ (6 : ℕ) * (1 - q) * poly [true, false, true, false]
      [true, false, true, false, false, false] =
      (-q * t ^ (7 : ℕ) - q ^ (2 : ℕ) * t ^ (5 : ℕ) + t ^ (7 : ℕ) - q ^ (4 : ℕ) * t ^ (2 : ℕ) -
        2 * q ^ (3 : ℕ) * t ^ (3 : ℕ) - q ^ (2 : ℕ) * t ^ (4 : ℕ) + q * t ^ (5 : ℕ) +
        q ^ (4 : ℕ) * t + 2 * q ^ (3 : ℕ) * t ^ (2 : ℕ) + 2 * q ^ (2 : ℕ) * t ^ (3 : ℕ) +
        q * t ^ (4 : ℕ)) + a * (-q * t ^ (7 : ℕ) - q ^ (2 : ℕ) * t ^ (5 : ℕ) - q * t ^ (6 : ℕ) +
        t ^ (7 : ℕ) - q ^ (4 : ℕ) * t ^ (2 : ℕ) - 2 * q ^ (3 : ℕ) * t ^ (3 : ℕ) -
        2 * q ^ (2 : ℕ) * t ^ (4 : ℕ) + t ^ (6 : ℕ) - q ^ (3 : ℕ) * t ^ (2 : ℕ) -
        q ^ (2 : ℕ) * t ^ (3 : ℕ) + q * t ^ (4 : ℕ) + t ^ (5 : ℕ) + q ^ (4 : ℕ) +
        3 * q ^ (3 : ℕ) * t + 3 * q ^ (2 : ℕ) * t ^ (2 : ℕ) + 3 * q * t ^ (3 : ℕ) + t ^ (4 : ℕ) +
        q ^ (2 : ℕ) * t + q * t ^ (2 : ℕ)) + a ^ (2 : ℕ) * (-q * t ^ (6 : ℕ) -
        q ^ (2 : ℕ) * t ^ (4 : ℕ) - q * t ^ (5 : ℕ) + t ^ (6 : ℕ) - q ^ (4 : ℕ) * t -
        3 * q ^ (3 : ℕ) * t ^ (2 : ℕ) - 3 * q ^ (2 : ℕ) * t ^ (3 : ℕ) - q * t ^ (4 : ℕ) +
        t ^ (5 : ℕ) + q ^ (4 : ℕ) + 2 * q ^ (3 : ℕ) * t + q ^ (2 : ℕ) * t ^ (2 : ℕ) +
        2 * q * t ^ (3 : ℕ) + 2 * t ^ (4 : ℕ) + q ^ (3 : ℕ) + 2 * q ^ (2 : ℕ) * t +
        2 * q * t ^ (2 : ℕ) + t ^ (3 : ℕ) + q ^ (2 : ℕ) + 2 * q * t + t ^ (2 : ℕ)) +
        a ^ (3 : ℕ) * (-q * t ^ (4 : ℕ) - q ^ (3 : ℕ) * t - 2 * q ^ (2 : ℕ) * t ^ (2 : ℕ) -
        q * t ^ (3 : ℕ) + t ^ (4 : ℕ) + q ^ (3 : ℕ) + q ^ (2 : ℕ) * t + q * t ^ (2 : ℕ) +
        t ^ (3 : ℕ) + q ^ (2 : ℕ) + q * t + t ^ (2 : ℕ) + q + t) + a ^ (4 : ℕ) * (-q * t + q +
        t) := by
  have h : t ^ (2 : ℕ) * poly [true, false, true, false] [true, false, true, false, false, false] =
      poly [true, true, false, true] [true, true, false, true, false, false] + q *
      poly [false, true, false, true] [false, true, false, true, false, false] :=
    pow_mul_poly_append_false_false [true, false, true] [true, false, true, false, false]
      (by decide)
  have eA : poly [true, true, false, true] [true, true, false, true, false, false] =
      poly [true, true, true, false] [true, true, false, true, false] :=
    poly_append_true_false [true, true, false] [true, true, false, true, false]
  have eB : poly [false, true, false, true] [false, true, false, true, false, false] =
      poly [true, false, true, false] [false, true, false, true, false] :=
    poly_append_true_false [false, true, false] [false, true, false, true, false]
  rw [eA, eB] at h
  linear_combination (t ^ (4 : ℕ) * (1 - q)) * h + (t * (1 - q)) * poly_value_1110_11010 +
    q * poly_value_1010_01010

/-- The value `p(1100, 10010)`, cleared of denominators. -/
theorem poly_value_1100_10010 :
    t ^ (2 : ℕ) * poly [true, true, false, false] [true, false, false, true, false] =
      (t ^ (3 : ℕ) + q * t) + a * (t ^ (3 : ℕ) + q * t + t ^ (2 : ℕ) + q + t) +
        a ^ (2 : ℕ) * (t ^ (2 : ℕ) + q + t + 1) + a ^ (3 : ℕ) := by
  have h : t ^ (2 : ℕ) * poly [true, true, false, false] [true, false, false, true, false] =
      poly [true, true, true, false] [true, true, false, false, true] + q *
      poly [false, true, true, false] [false, true, false, false, true] :=
    pow_mul_poly_append_false_false [true, true, false] [true, false, false, true] (by decide)
  have eA : poly [true, true, true, false] [true, true, false, false, true] =
      poly [true, true, true] [true, true, true] :=
    (poly_append_false_true [true, true, true] [true, true, false, false]).trans <|
      (poly_append_true_false [true, true] [true, true, true, false]).trans <|
      poly_append_true_false [true, true] [true, true, true]
  have eB : poly [false, true, true, false] [false, true, false, false, true] = poly [true, true]
      [true, true] :=
    (poly_append_false_true [false, true, true] [false, true, false, false]).trans <|
      (poly_append_true_false [false, true] [true, false, true, false]).trans <|
      (poly_append_true_false [true, false] [true, false, true]).trans <|
      (poly_append_false_true [true, true] [true, false]).trans <| poly_append_true_false [true]
      [true, true]
  rw [eA, eB] at h
  linear_combination h + poly_value_111_111 + q * poly_value_11_11

/-- The value `p(110, 11000)`, cleared of denominators. -/
theorem poly_value_110_11000 :
    t ^ (2 : ℕ) * poly [true, true, false] [true, true, false, false, false] =
      (t ^ (3 : ℕ) + q * t) + a * (t ^ (3 : ℕ) + q * t + t ^ (2 : ℕ) + q + t) +
        a ^ (2 : ℕ) * (t ^ (2 : ℕ) + q + t + 1) + a ^ (3 : ℕ) := by
  have h : t ^ (2 : ℕ) * poly [true, true, false] [true, true, false, false, false] =
      poly [true, true, true] [true, true, true, false, false] + q * poly [false, true, true]
      [false, true, true, false, false] :=
    pow_mul_poly_append_false_false [true, true] [true, true, false, false] (by decide)
  have eA : poly [true, true, true] [true, true, true, false, false] = poly [true, true, true]
      [true, true, true] :=
    (poly_append_true_false [true, true] [true, true, true, false]).trans <| poly_append_true_false
      [true, true] [true, true, true]
  have eB : poly [false, true, true] [false, true, true, false, false] = poly [true, true]
      [true, false, true] :=
    (poly_append_true_false [false, true] [false, true, true, false]).trans <|
      (poly_append_true_false [true, false] [false, true, true]).trans <| poly_append_false_true
      [true, true] [false, true]
  rw [eA, eB] at h
  linear_combination h + poly_value_111_111 + q * poly_value_11_101

/-- The value `p(110, 1100)`, cleared of denominators. -/
theorem poly_value_110_1100 :
    t ^ (2 : ℕ) * poly [true, true, false] [true, true, false, false] =
      (t ^ (3 : ℕ) + q * t) + a * (t ^ (3 : ℕ) + q * t + t ^ (2 : ℕ) + q + t) +
        a ^ (2 : ℕ) * (t ^ (2 : ℕ) + q + t + 1) + a ^ (3 : ℕ) := by
  have h : t ^ (2 : ℕ) * poly [true, true, false] [true, true, false, false] =
      poly [true, true, true] [true, true, true, false] + q * poly [false, true, true]
      [false, true, true, false] :=
    pow_mul_poly_append_false_false [true, true] [true, true, false] (by decide)
  have eA : poly [true, true, true] [true, true, true, false] = poly [true, true, true]
      [true, true, true] :=
    poly_append_true_false [true, true] [true, true, true]
  have eB : poly [false, true, true] [false, true, true, false] = poly [true, false, true]
      [false, true, true] :=
    poly_append_true_false [false, true] [false, true, true]
  rw [eA, eB] at h
  linear_combination h + poly_value_111_111 + q * poly_value_101_011

/-- The value `p(100, 0100)`, cleared of denominators. -/
theorem poly_value_100_0100 :
    t ^ (3 : ℕ) * (1 - q) * poly [true, false, false] [false, true, false, false] =
      (-q ^ (3 : ℕ) * t - q ^ (2 : ℕ) * t ^ (2 : ℕ) - q * t ^ (3 : ℕ) + q ^ (3 : ℕ) +
        q ^ (2 : ℕ) * t + q * t ^ (2 : ℕ) + t ^ (3 : ℕ) + q * t) + a * (-q ^ (3 : ℕ) * t -
        q ^ (2 : ℕ) * t ^ (2 : ℕ) - q * t ^ (3 : ℕ) + q ^ (3 : ℕ) + t ^ (3 : ℕ) + q ^ (2 : ℕ) +
        2 * q * t + t ^ (2 : ℕ) + q + t) + a ^ (2 : ℕ) * (-q ^ (2 : ℕ) * t - q * t ^ (2 : ℕ) +
        q ^ (2 : ℕ) + q * t + t ^ (2 : ℕ) + q + t + 1) + a ^ (3 : ℕ) := by
  have h : t ^ (1 : ℕ) * poly [true, false, false] [false, true, false, false] =
      poly [true, true, false] [true, false, true, false] + q * poly [false, true, false]
      [false, false, true, false] :=
    pow_mul_poly_append_false_false [true, false] [false, true, false] (by decide)
  linear_combination (t ^ (2 : ℕ) * (1 - q)) * h + ((1 - q)) * poly_value_110_1010 +
    q * poly_value_010_0010

/-- The value `p(010, 10000)`, cleared of denominators. -/
theorem poly_value_010_10000 :
    t ^ (4 : ℕ) * (1 - q) * poly [false, true, false] [true, false, false, false, false] =
      (-q ^ (4 : ℕ) * t - q ^ (3 : ℕ) * t ^ (2 : ℕ) - q ^ (2 : ℕ) * t ^ (3 : ℕ) - q * t ^ (4 : ℕ) +
        q ^ (4 : ℕ) + q ^ (3 : ℕ) * t + q * t ^ (3 : ℕ) + t ^ (4 : ℕ) + q ^ (2 : ℕ) * t +
        q * t ^ (2 : ℕ)) + a * (-q ^ (4 : ℕ) * t - q ^ (3 : ℕ) * t ^ (2 : ℕ) -
        q ^ (2 : ℕ) * t ^ (3 : ℕ) - q * t ^ (4 : ℕ) + q ^ (4 : ℕ) - q ^ (2 : ℕ) * t ^ (2 : ℕ) +
        t ^ (4 : ℕ) + q ^ (3 : ℕ) + q ^ (2 : ℕ) * t + q * t ^ (2 : ℕ) + t ^ (3 : ℕ) + q ^ (2 : ℕ) +
        2 * q * t + t ^ (2 : ℕ)) + a ^ (2 : ℕ) * (-q ^ (3 : ℕ) * t - q ^ (2 : ℕ) * t ^ (2 : ℕ) -
        q * t ^ (3 : ℕ) + q ^ (3 : ℕ) + t ^ (3 : ℕ) + q ^ (2 : ℕ) + q * t + t ^ (2 : ℕ) + q + t) +
        a ^ (3 : ℕ) * (-q * t + q + t) := by
  have h : t ^ (1 : ℕ) * poly [false, true, false] [true, false, false, false, false] =
      poly [true, false, true] [true, true, false, false, false] + q * poly [false, false, true]
      [false, true, false, false, false] :=
    pow_mul_poly_append_false_false [false, true] [true, false, false, false] (by decide)
  have eA : poly [true, false, true] [true, true, false, false, false] = poly [true, true, false]
      [true, true, false, false] :=
    poly_append_true_false [true, false] [true, true, false, false]
  have eB : poly [false, false, true] [false, true, false, false, false] = poly [true, false, false]
      [false, true, false, false] :=
    poly_append_true_false [false, false] [false, true, false, false]
  rw [eA, eB] at h
  linear_combination (t ^ (3 : ℕ) * (1 - q)) * h + (t * (1 - q)) * poly_value_110_1100 +
    q * poly_value_100_0100

/-- The value `p(1000, 00010)`, cleared of denominators. -/
theorem poly_value_1000_00010 :
    t ^ (5 : ℕ) * (1 - q) * poly [true, false, false, false] [false, false, false, true, false] =
      (-q ^ (5 : ℕ) * t - q ^ (4 : ℕ) * t ^ (2 : ℕ) - q ^ (3 : ℕ) * t ^ (3 : ℕ) -
        q ^ (2 : ℕ) * t ^ (4 : ℕ) - q * t ^ (5 : ℕ) + q ^ (5 : ℕ) + q ^ (4 : ℕ) * t +
        q * t ^ (4 : ℕ) + t ^ (5 : ℕ) + q ^ (3 : ℕ) * t + q ^ (2 : ℕ) * t ^ (2 : ℕ) +
        q * t ^ (3 : ℕ)) + a * (-q ^ (5 : ℕ) * t - q ^ (4 : ℕ) * t ^ (2 : ℕ) -
        q ^ (3 : ℕ) * t ^ (3 : ℕ) - q ^ (2 : ℕ) * t ^ (4 : ℕ) - q * t ^ (5 : ℕ) + q ^ (5 : ℕ) -
        q ^ (3 : ℕ) * t ^ (2 : ℕ) - q ^ (2 : ℕ) * t ^ (3 : ℕ) + t ^ (5 : ℕ) + q ^ (4 : ℕ) +
        q ^ (3 : ℕ) * t + q * t ^ (3 : ℕ) + t ^ (4 : ℕ) + q ^ (3 : ℕ) + 2 * q ^ (2 : ℕ) * t +
        2 * q * t ^ (2 : ℕ) + t ^ (3 : ℕ)) + a ^ (2 : ℕ) * (-q ^ (4 : ℕ) * t -
        q ^ (3 : ℕ) * t ^ (2 : ℕ) - q ^ (2 : ℕ) * t ^ (3 : ℕ) - q * t ^ (4 : ℕ) + q ^ (4 : ℕ) -
        q ^ (2 : ℕ) * t ^ (2 : ℕ) + t ^ (4 : ℕ) + q ^ (3 : ℕ) + q ^ (2 : ℕ) * t + q * t ^ (2 : ℕ) +
        t ^ (3 : ℕ) + q ^ (2 : ℕ) + q * t + t ^ (2 : ℕ)) + a ^ (3 : ℕ) * (-q ^ (2 : ℕ) * t -
        q * t ^ (2 : ℕ) + q ^ (2 : ℕ) + q * t + t ^ (2 : ℕ)) := by
  have h : t ^ (1 : ℕ) * poly [true, false, false, false] [false, false, false, true, false] =
      poly [true, true, false, false] [true, false, false, false, true] + q *
      poly [false, true, false, false] [false, false, false, false, true] :=
    pow_mul_poly_append_false_false [true, false, false] [false, false, false, true] (by decide)
  have eA : poly [true, true, false, false] [true, false, false, false, true] =
      poly [true, true, false] [true, true, false, false, false] :=
    poly_append_false_true [true, true, false] [true, false, false, false]
  have eB : poly [false, true, false, false] [false, false, false, false, true] =
      poly [false, true, false] [true, false, false, false, false] :=
    poly_append_false_true [false, true, false] [false, false, false, false]
  rw [eA, eB] at h
  linear_combination (t ^ (4 : ℕ) * (1 - q)) * h + (t ^ (2 : ℕ) * (1 - q)) * poly_value_110_11000 +
    q * poly_value_010_10000

/-- The value `p(0010, 001000)`, cleared of denominators. -/
theorem poly_value_0010_001000 :
    t ^ (6 : ℕ) * (1 - q) * poly [false, false, true, false]
      [false, false, true, false, false, false] =
      (-q ^ (6 : ℕ) * t - q ^ (5 : ℕ) * t ^ (2 : ℕ) - q ^ (4 : ℕ) * t ^ (3 : ℕ) -
        q ^ (3 : ℕ) * t ^ (4 : ℕ) - q ^ (2 : ℕ) * t ^ (5 : ℕ) - q * t ^ (6 : ℕ) + q ^ (6 : ℕ) +
        q ^ (5 : ℕ) * t + q * t ^ (5 : ℕ) + t ^ (6 : ℕ) + q ^ (4 : ℕ) * t +
        q ^ (3 : ℕ) * t ^ (2 : ℕ) + q ^ (2 : ℕ) * t ^ (3 : ℕ) + q * t ^ (4 : ℕ)) +
        a * (-q ^ (6 : ℕ) * t - q ^ (5 : ℕ) * t ^ (2 : ℕ) - q ^ (4 : ℕ) * t ^ (3 : ℕ) -
        q ^ (3 : ℕ) * t ^ (4 : ℕ) - q ^ (2 : ℕ) * t ^ (5 : ℕ) - q * t ^ (6 : ℕ) + q ^ (6 : ℕ) -
        q ^ (4 : ℕ) * t ^ (2 : ℕ) - q ^ (3 : ℕ) * t ^ (3 : ℕ) - q ^ (2 : ℕ) * t ^ (4 : ℕ) +
        t ^ (6 : ℕ) + q ^ (5 : ℕ) + q ^ (4 : ℕ) * t + q * t ^ (4 : ℕ) + t ^ (5 : ℕ) + q ^ (4 : ℕ) +
        2 * q ^ (3 : ℕ) * t + 2 * q ^ (2 : ℕ) * t ^ (2 : ℕ) + 2 * q * t ^ (3 : ℕ) + t ^ (4 : ℕ)) +
        a ^ (2 : ℕ) * (-q ^ (5 : ℕ) * t - q ^ (4 : ℕ) * t ^ (2 : ℕ) - q ^ (3 : ℕ) * t ^ (3 : ℕ) -
        q ^ (2 : ℕ) * t ^ (4 : ℕ) - q * t ^ (5 : ℕ) + q ^ (5 : ℕ) - q ^ (3 : ℕ) * t ^ (2 : ℕ) -
        q ^ (2 : ℕ) * t ^ (3 : ℕ) + t ^ (5 : ℕ) + q ^ (4 : ℕ) + q ^ (3 : ℕ) * t +
        q ^ (2 : ℕ) * t ^ (2 : ℕ) + q * t ^ (3 : ℕ) + t ^ (4 : ℕ) + q ^ (3 : ℕ) + q ^ (2 : ℕ) * t +
        q * t ^ (2 : ℕ) + t ^ (3 : ℕ)) + a ^ (3 : ℕ) * (-q ^ (3 : ℕ) * t -
        q ^ (2 : ℕ) * t ^ (2 : ℕ) - q * t ^ (3 : ℕ) + q ^ (3 : ℕ) + q ^ (2 : ℕ) * t +
        q * t ^ (2 : ℕ) + t ^ (3 : ℕ)) := by
  have h : t ^ (1 : ℕ) * poly [false, false, true, false]
      [false, false, true, false, false, false] = poly [true, false, false, true]
      [true, false, false, true, false, false] + q * poly [false, false, false, true]
      [false, false, false, true, false, false] :=
    pow_mul_poly_append_false_false [false, false, true] [false, false, true, false, false]
      (by decide)
  have eA : poly [true, false, false, true] [true, false, false, true, false, false] =
      poly [true, true, false, false] [true, false, false, true, false] :=
    poly_append_true_false [true, false, false] [true, false, false, true, false]
  have eB : poly [false, false, false, true] [false, false, false, true, false, false] =
      poly [true, false, false, false] [false, false, false, true, false] :=
    poly_append_true_false [false, false, false] [false, false, false, true, false]
  rw [eA, eB] at h
  linear_combination (t ^ (5 : ℕ) * (1 - q)) * h + (t ^ (3 : ℕ) * (1 - q)) * poly_value_1100_10010 +
    q * poly_value_1000_00010

/-- The value `p(0100, 010000)`, cleared of denominators. -/
theorem poly_value_0100_010000 :
    t ^ (7 : ℕ) * (1 - q) * poly [false, true, false, false]
      [false, true, false, false, false, false] =
      (-q ^ (7 : ℕ) * t - q ^ (6 : ℕ) * t ^ (2 : ℕ) - q ^ (5 : ℕ) * t ^ (3 : ℕ) -
        q ^ (4 : ℕ) * t ^ (4 : ℕ) - q ^ (3 : ℕ) * t ^ (5 : ℕ) - q ^ (2 : ℕ) * t ^ (6 : ℕ) -
        q * t ^ (7 : ℕ) + q ^ (7 : ℕ) + q ^ (6 : ℕ) * t + q * t ^ (6 : ℕ) + t ^ (7 : ℕ) +
        q ^ (5 : ℕ) * t - q ^ (3 : ℕ) * t ^ (3 : ℕ) + q * t ^ (5 : ℕ) + q ^ (4 : ℕ) * t +
        2 * q ^ (3 : ℕ) * t ^ (2 : ℕ) + 2 * q ^ (2 : ℕ) * t ^ (3 : ℕ) + q * t ^ (4 : ℕ)) +
        a * (-q ^ (7 : ℕ) * t - q ^ (6 : ℕ) * t ^ (2 : ℕ) - q ^ (5 : ℕ) * t ^ (3 : ℕ) -
        q ^ (4 : ℕ) * t ^ (4 : ℕ) - q ^ (3 : ℕ) * t ^ (5 : ℕ) - q ^ (2 : ℕ) * t ^ (6 : ℕ) -
        q * t ^ (7 : ℕ) + q ^ (7 : ℕ) - q ^ (5 : ℕ) * t ^ (2 : ℕ) - q ^ (4 : ℕ) * t ^ (3 : ℕ) -
        q ^ (3 : ℕ) * t ^ (4 : ℕ) - q ^ (2 : ℕ) * t ^ (5 : ℕ) + t ^ (7 : ℕ) + q ^ (6 : ℕ) +
        q ^ (5 : ℕ) * t - q ^ (4 : ℕ) * t ^ (2 : ℕ) - 2 * q ^ (3 : ℕ) * t ^ (3 : ℕ) -
        q ^ (2 : ℕ) * t ^ (4 : ℕ) + q * t ^ (5 : ℕ) + t ^ (6 : ℕ) + q ^ (5 : ℕ) +
        2 * q ^ (4 : ℕ) * t + q ^ (3 : ℕ) * t ^ (2 : ℕ) + q ^ (2 : ℕ) * t ^ (3 : ℕ) +
        2 * q * t ^ (4 : ℕ) + t ^ (5 : ℕ) + q ^ (4 : ℕ) + 3 * q ^ (3 : ℕ) * t +
        3 * q ^ (2 : ℕ) * t ^ (2 : ℕ) + 3 * q * t ^ (3 : ℕ) + t ^ (4 : ℕ) + q ^ (2 : ℕ) * t +
        q * t ^ (2 : ℕ)) + a ^ (2 : ℕ) * (-q ^ (6 : ℕ) * t - q ^ (5 : ℕ) * t ^ (2 : ℕ) -
        q ^ (4 : ℕ) * t ^ (3 : ℕ) - q ^ (3 : ℕ) * t ^ (4 : ℕ) - q ^ (2 : ℕ) * t ^ (5 : ℕ) -
        q * t ^ (6 : ℕ) + q ^ (6 : ℕ) - q ^ (4 : ℕ) * t ^ (2 : ℕ) - q ^ (3 : ℕ) * t ^ (3 : ℕ) -
        q ^ (2 : ℕ) * t ^ (4 : ℕ) + t ^ (6 : ℕ) + q ^ (5 : ℕ) - 2 * q ^ (3 : ℕ) * t ^ (2 : ℕ) -
        2 * q ^ (2 : ℕ) * t ^ (3 : ℕ) + t ^ (5 : ℕ) + 2 * q ^ (4 : ℕ) + 3 * q ^ (3 : ℕ) * t +
        2 * q ^ (2 : ℕ) * t ^ (2 : ℕ) + 3 * q * t ^ (3 : ℕ) + 2 * t ^ (4 : ℕ) + q ^ (3 : ℕ) +
        2 * q ^ (2 : ℕ) * t + 2 * q * t ^ (2 : ℕ) + t ^ (3 : ℕ) + q ^ (2 : ℕ) + 2 * q * t +
        t ^ (2 : ℕ)) + a ^ (3 : ℕ) * (-q ^ (4 : ℕ) * t - q ^ (3 : ℕ) * t ^ (2 : ℕ) -
        q ^ (2 : ℕ) * t ^ (3 : ℕ) - q * t ^ (4 : ℕ) + q ^ (4 : ℕ) - q ^ (2 : ℕ) * t ^ (2 : ℕ) +
        t ^ (4 : ℕ) + q ^ (3 : ℕ) + q ^ (2 : ℕ) * t + q * t ^ (2 : ℕ) + t ^ (3 : ℕ) + q ^ (2 : ℕ) +
        q * t + t ^ (2 : ℕ) + q + t) + a ^ (4 : ℕ) * (-q * t + q + t) := by
  have h : t ^ (1 : ℕ) * poly [false, true, false, false]
      [false, true, false, false, false, false] = poly [true, false, true, false]
      [true, false, true, false, false, false] + q * poly [false, false, true, false]
      [false, false, true, false, false, false] :=
    pow_mul_poly_append_false_false [false, true, false] [false, true, false, false, false]
      (by decide)
  linear_combination (t ^ (6 : ℕ) * (1 - q)) * h + poly_value_1010_101000 +
    q * poly_value_0010_001000

/-- The value `p(1000, 100000)`, cleared of denominators. -/
theorem poly_value_1000_100000 :
    t ^ (8 : ℕ) * (1 - q) * poly [true, false, false, false]
      [true, false, false, false, false, false] =
      (-q ^ (8 : ℕ) * t - q ^ (7 : ℕ) * t ^ (2 : ℕ) - q ^ (6 : ℕ) * t ^ (3 : ℕ) -
        q ^ (5 : ℕ) * t ^ (4 : ℕ) - q ^ (4 : ℕ) * t ^ (5 : ℕ) - q ^ (3 : ℕ) * t ^ (6 : ℕ) -
        q ^ (2 : ℕ) * t ^ (7 : ℕ) - q * t ^ (8 : ℕ) + q ^ (8 : ℕ) + q ^ (7 : ℕ) * t +
        q * t ^ (7 : ℕ) + t ^ (8 : ℕ) + q ^ (6 : ℕ) * t - q ^ (4 : ℕ) * t ^ (3 : ℕ) -
        q ^ (3 : ℕ) * t ^ (4 : ℕ) + q * t ^ (6 : ℕ) + q ^ (5 : ℕ) * t +
        2 * q ^ (4 : ℕ) * t ^ (2 : ℕ) + 2 * q ^ (3 : ℕ) * t ^ (3 : ℕ) +
        2 * q ^ (2 : ℕ) * t ^ (4 : ℕ) + q * t ^ (5 : ℕ)) + a * (-q ^ (8 : ℕ) * t -
        q ^ (7 : ℕ) * t ^ (2 : ℕ) - q ^ (6 : ℕ) * t ^ (3 : ℕ) - q ^ (5 : ℕ) * t ^ (4 : ℕ) -
        q ^ (4 : ℕ) * t ^ (5 : ℕ) - q ^ (3 : ℕ) * t ^ (6 : ℕ) - q ^ (2 : ℕ) * t ^ (7 : ℕ) -
        q * t ^ (8 : ℕ) + q ^ (8 : ℕ) - q ^ (6 : ℕ) * t ^ (2 : ℕ) - q ^ (5 : ℕ) * t ^ (3 : ℕ) -
        q ^ (4 : ℕ) * t ^ (4 : ℕ) - q ^ (3 : ℕ) * t ^ (5 : ℕ) - q ^ (2 : ℕ) * t ^ (6 : ℕ) +
        t ^ (8 : ℕ) + q ^ (7 : ℕ) + q ^ (6 : ℕ) * t - q ^ (5 : ℕ) * t ^ (2 : ℕ) -
        2 * q ^ (4 : ℕ) * t ^ (3 : ℕ) - 2 * q ^ (3 : ℕ) * t ^ (4 : ℕ) - q ^ (2 : ℕ) * t ^ (5 : ℕ) +
        q * t ^ (6 : ℕ) + t ^ (7 : ℕ) + q ^ (6 : ℕ) + 2 * q ^ (5 : ℕ) * t +
        q ^ (4 : ℕ) * t ^ (2 : ℕ) + q ^ (2 : ℕ) * t ^ (4 : ℕ) + 2 * q * t ^ (5 : ℕ) + t ^ (6 : ℕ) +
        q ^ (5 : ℕ) + 3 * q ^ (4 : ℕ) * t + 3 * q ^ (3 : ℕ) * t ^ (2 : ℕ) +
        3 * q ^ (2 : ℕ) * t ^ (3 : ℕ) + 3 * q * t ^ (4 : ℕ) + t ^ (5 : ℕ) + q ^ (3 : ℕ) * t +
        q ^ (2 : ℕ) * t ^ (2 : ℕ) + q * t ^ (3 : ℕ)) + a ^ (2 : ℕ) * (-q ^ (7 : ℕ) * t -
        q ^ (6 : ℕ) * t ^ (2 : ℕ) - q ^ (5 : ℕ) * t ^ (3 : ℕ) - q ^ (4 : ℕ) * t ^ (4 : ℕ) -
        q ^ (3 : ℕ) * t ^ (5 : ℕ) - q ^ (2 : ℕ) * t ^ (6 : ℕ) - q * t ^ (7 : ℕ) + q ^ (7 : ℕ) -
        q ^ (5 : ℕ) * t ^ (2 : ℕ) - q ^ (4 : ℕ) * t ^ (3 : ℕ) - q ^ (3 : ℕ) * t ^ (4 : ℕ) -
        q ^ (2 : ℕ) * t ^ (5 : ℕ) + t ^ (7 : ℕ) + q ^ (6 : ℕ) - 2 * q ^ (4 : ℕ) * t ^ (2 : ℕ) -
        3 * q ^ (3 : ℕ) * t ^ (3 : ℕ) - 2 * q ^ (2 : ℕ) * t ^ (4 : ℕ) + t ^ (6 : ℕ) +
        2 * q ^ (5 : ℕ) + 3 * q ^ (4 : ℕ) * t + 2 * q ^ (3 : ℕ) * t ^ (2 : ℕ) +
        2 * q ^ (2 : ℕ) * t ^ (3 : ℕ) + 3 * q * t ^ (4 : ℕ) + 2 * t ^ (5 : ℕ) + q ^ (4 : ℕ) +
        2 * q ^ (3 : ℕ) * t + q ^ (2 : ℕ) * t ^ (2 : ℕ) + 2 * q * t ^ (3 : ℕ) + t ^ (4 : ℕ) +
        q ^ (3 : ℕ) + 2 * q ^ (2 : ℕ) * t + 2 * q * t ^ (2 : ℕ) + t ^ (3 : ℕ)) +
        a ^ (3 : ℕ) * (-q ^ (5 : ℕ) * t - q ^ (4 : ℕ) * t ^ (2 : ℕ) - q ^ (3 : ℕ) * t ^ (3 : ℕ) -
        q ^ (2 : ℕ) * t ^ (4 : ℕ) - q * t ^ (5 : ℕ) + q ^ (5 : ℕ) - q ^ (3 : ℕ) * t ^ (2 : ℕ) -
        q ^ (2 : ℕ) * t ^ (3 : ℕ) + t ^ (5 : ℕ) + q ^ (4 : ℕ) + q ^ (3 : ℕ) * t + q * t ^ (3 : ℕ) +
        t ^ (4 : ℕ) + q ^ (3 : ℕ) + q ^ (2 : ℕ) * t + q * t ^ (2 : ℕ) + t ^ (3 : ℕ) + q ^ (2 : ℕ) +
        q * t + t ^ (2 : ℕ)) + a ^ (4 : ℕ) * (-q ^ (2 : ℕ) * t - q * t ^ (2 : ℕ) + q ^ (2 : ℕ) +
        q * t + t ^ (2 : ℕ)) := by
  have h : t ^ (1 : ℕ) * poly [true, false, false, false]
      [true, false, false, false, false, false] = poly [true, true, false, false]
      [true, true, false, false, false, false] + q * poly [false, true, false, false]
      [false, true, false, false, false, false] :=
    pow_mul_poly_append_false_false [true, false, false] [true, false, false, false, false]
      (by decide)
  linear_combination (t ^ (7 : ℕ) * (1 - q)) * h +
    (t ^ (2 : ℕ) * (1 - q)) * poly_value_1100_110000 + q * poly_value_0100_010000

/-- The value `p(0000, 000000)`, cleared of denominators. -/
theorem poly_value_0000_000000 :
    t ^ (8 : ℕ) * (1 - q) ^ (2 : ℕ) * poly [false, false, false, false]
      [false, false, false, false, false, false] =
      (-q ^ (8 : ℕ) * t - q ^ (7 : ℕ) * t ^ (2 : ℕ) - q ^ (6 : ℕ) * t ^ (3 : ℕ) -
        q ^ (5 : ℕ) * t ^ (4 : ℕ) - q ^ (4 : ℕ) * t ^ (5 : ℕ) - q ^ (3 : ℕ) * t ^ (6 : ℕ) -
        q ^ (2 : ℕ) * t ^ (7 : ℕ) - q * t ^ (8 : ℕ) + q ^ (8 : ℕ) + q ^ (7 : ℕ) * t +
        q * t ^ (7 : ℕ) + t ^ (8 : ℕ) + q ^ (6 : ℕ) * t - q ^ (4 : ℕ) * t ^ (3 : ℕ) -
        q ^ (3 : ℕ) * t ^ (4 : ℕ) + q * t ^ (6 : ℕ) + q ^ (5 : ℕ) * t +
        2 * q ^ (4 : ℕ) * t ^ (2 : ℕ) + 2 * q ^ (3 : ℕ) * t ^ (3 : ℕ) +
        2 * q ^ (2 : ℕ) * t ^ (4 : ℕ) + q * t ^ (5 : ℕ)) + a * (-q ^ (8 : ℕ) * t -
        q ^ (7 : ℕ) * t ^ (2 : ℕ) - q ^ (6 : ℕ) * t ^ (3 : ℕ) - q ^ (5 : ℕ) * t ^ (4 : ℕ) -
        q ^ (4 : ℕ) * t ^ (5 : ℕ) - q ^ (3 : ℕ) * t ^ (6 : ℕ) - q ^ (2 : ℕ) * t ^ (7 : ℕ) -
        q * t ^ (8 : ℕ) + q ^ (8 : ℕ) - q ^ (6 : ℕ) * t ^ (2 : ℕ) - q ^ (5 : ℕ) * t ^ (3 : ℕ) -
        q ^ (4 : ℕ) * t ^ (4 : ℕ) - q ^ (3 : ℕ) * t ^ (5 : ℕ) - q ^ (2 : ℕ) * t ^ (6 : ℕ) +
        t ^ (8 : ℕ) + q ^ (7 : ℕ) + q ^ (6 : ℕ) * t - q ^ (5 : ℕ) * t ^ (2 : ℕ) -
        2 * q ^ (4 : ℕ) * t ^ (3 : ℕ) - 2 * q ^ (3 : ℕ) * t ^ (4 : ℕ) - q ^ (2 : ℕ) * t ^ (5 : ℕ) +
        q * t ^ (6 : ℕ) + t ^ (7 : ℕ) + q ^ (6 : ℕ) + 2 * q ^ (5 : ℕ) * t +
        q ^ (4 : ℕ) * t ^ (2 : ℕ) + q ^ (2 : ℕ) * t ^ (4 : ℕ) + 2 * q * t ^ (5 : ℕ) + t ^ (6 : ℕ) +
        q ^ (5 : ℕ) + 3 * q ^ (4 : ℕ) * t + 3 * q ^ (3 : ℕ) * t ^ (2 : ℕ) +
        3 * q ^ (2 : ℕ) * t ^ (3 : ℕ) + 3 * q * t ^ (4 : ℕ) + t ^ (5 : ℕ) + q ^ (3 : ℕ) * t +
        q ^ (2 : ℕ) * t ^ (2 : ℕ) + q * t ^ (3 : ℕ)) + a ^ (2 : ℕ) * (-q ^ (7 : ℕ) * t -
        q ^ (6 : ℕ) * t ^ (2 : ℕ) - q ^ (5 : ℕ) * t ^ (3 : ℕ) - q ^ (4 : ℕ) * t ^ (4 : ℕ) -
        q ^ (3 : ℕ) * t ^ (5 : ℕ) - q ^ (2 : ℕ) * t ^ (6 : ℕ) - q * t ^ (7 : ℕ) + q ^ (7 : ℕ) -
        q ^ (5 : ℕ) * t ^ (2 : ℕ) - q ^ (4 : ℕ) * t ^ (3 : ℕ) - q ^ (3 : ℕ) * t ^ (4 : ℕ) -
        q ^ (2 : ℕ) * t ^ (5 : ℕ) + t ^ (7 : ℕ) + q ^ (6 : ℕ) - 2 * q ^ (4 : ℕ) * t ^ (2 : ℕ) -
        3 * q ^ (3 : ℕ) * t ^ (3 : ℕ) - 2 * q ^ (2 : ℕ) * t ^ (4 : ℕ) + t ^ (6 : ℕ) +
        2 * q ^ (5 : ℕ) + 3 * q ^ (4 : ℕ) * t + 2 * q ^ (3 : ℕ) * t ^ (2 : ℕ) +
        2 * q ^ (2 : ℕ) * t ^ (3 : ℕ) + 3 * q * t ^ (4 : ℕ) + 2 * t ^ (5 : ℕ) + q ^ (4 : ℕ) +
        2 * q ^ (3 : ℕ) * t + q ^ (2 : ℕ) * t ^ (2 : ℕ) + 2 * q * t ^ (3 : ℕ) + t ^ (4 : ℕ) +
        q ^ (3 : ℕ) + 2 * q ^ (2 : ℕ) * t + 2 * q * t ^ (2 : ℕ) + t ^ (3 : ℕ)) +
        a ^ (3 : ℕ) * (-q ^ (5 : ℕ) * t - q ^ (4 : ℕ) * t ^ (2 : ℕ) - q ^ (3 : ℕ) * t ^ (3 : ℕ) -
        q ^ (2 : ℕ) * t ^ (4 : ℕ) - q * t ^ (5 : ℕ) + q ^ (5 : ℕ) - q ^ (3 : ℕ) * t ^ (2 : ℕ) -
        q ^ (2 : ℕ) * t ^ (3 : ℕ) + t ^ (5 : ℕ) + q ^ (4 : ℕ) + q ^ (3 : ℕ) * t + q * t ^ (3 : ℕ) +
        t ^ (4 : ℕ) + q ^ (3 : ℕ) + q ^ (2 : ℕ) * t + q * t ^ (2 : ℕ) + t ^ (3 : ℕ) + q ^ (2 : ℕ) +
        q * t + t ^ (2 : ℕ)) + a ^ (4 : ℕ) * (-q ^ (2 : ℕ) * t - q * t ^ (2 : ℕ) + q ^ (2 : ℕ) +
        q * t + t ^ (2 : ℕ)) := by
  have h : (1 - q) * poly [false, false, false, false] [false, false, false, false, false, false] =
      poly [true, false, false, false] [true, false, false, false, false, false] :=
    one_sub_q_mul_poly_append_false_false [false, false, false] [false, false, false, false, false]
      rfl
  linear_combination (t ^ (8 : ℕ) * (1 - q)) * h + poly_value_1000_100000

/-- Example 1.3 of Hogancamp and Mellit: the value `p(0000, 000000)` for the torus link
`T(4, 6)`, in the form in which the source prints it. -/
theorem poly_torus_four_six :
    poly [false, false, false, false] [false, false, false, false, false, false] =
      t⁻¹ ^ (8 : ℕ) * (1 + a) / (1 - q) ^ (2 : ℕ) *
        ((-q ^ (8 : ℕ) * t - q ^ (7 : ℕ) * t ^ (2 : ℕ) - q ^ (6 : ℕ) * t ^ (3 : ℕ) -
            q ^ (5 : ℕ) * t ^ (4 : ℕ) - q ^ (4 : ℕ) * t ^ (5 : ℕ) - q ^ (3 : ℕ) * t ^ (6 : ℕ) -
            q ^ (2 : ℕ) * t ^ (7 : ℕ) - q * t ^ (8 : ℕ) + q ^ (8 : ℕ) + q ^ (7 : ℕ) * t +
            q * t ^ (7 : ℕ) + t ^ (8 : ℕ) + q ^ (6 : ℕ) * t - q ^ (4 : ℕ) * t ^ (3 : ℕ) -
            q ^ (3 : ℕ) * t ^ (4 : ℕ) + q * t ^ (6 : ℕ) + q ^ (5 : ℕ) * t +
            2 * q ^ (4 : ℕ) * t ^ (2 : ℕ) + 2 * q ^ (3 : ℕ) * t ^ (3 : ℕ) +
            2 * q ^ (2 : ℕ) * t ^ (4 : ℕ) + q * t ^ (5 : ℕ)) +
          a * (-q ^ (7 : ℕ) * t - q ^ (6 : ℕ) * t ^ (2 : ℕ) - q ^ (5 : ℕ) * t ^ (3 : ℕ) -
            q ^ (4 : ℕ) * t ^ (4 : ℕ) - q ^ (3 : ℕ) * t ^ (5 : ℕ) - q ^ (2 : ℕ) * t ^ (6 : ℕ) -
            q * t ^ (7 : ℕ) + q ^ (7 : ℕ) - q ^ (5 : ℕ) * t ^ (2 : ℕ) -
            q ^ (4 : ℕ) * t ^ (3 : ℕ) - q ^ (3 : ℕ) * t ^ (4 : ℕ) - q ^ (2 : ℕ) * t ^ (5 : ℕ) +
            t ^ (7 : ℕ) + q ^ (6 : ℕ) + q ^ (5 : ℕ) * t - q ^ (4 : ℕ) * t ^ (2 : ℕ) -
            2 * q ^ (3 : ℕ) * t ^ (3 : ℕ) - q ^ (2 : ℕ) * t ^ (4 : ℕ) + q * t ^ (5 : ℕ) +
            t ^ (6 : ℕ) + q ^ (5 : ℕ) + 3 * q ^ (4 : ℕ) * t + 3 * q ^ (3 : ℕ) * t ^ (2 : ℕ) +
            3 * q ^ (2 : ℕ) * t ^ (3 : ℕ) + 3 * q * t ^ (4 : ℕ) + t ^ (5 : ℕ) +
            q ^ (3 : ℕ) * t + q ^ (2 : ℕ) * t ^ (2 : ℕ) + q * t ^ (3 : ℕ)) +
          a ^ (2 : ℕ) * (-q ^ (5 : ℕ) * t - q ^ (4 : ℕ) * t ^ (2 : ℕ) -
            q ^ (3 : ℕ) * t ^ (3 : ℕ) - q ^ (2 : ℕ) * t ^ (4 : ℕ) - q * t ^ (5 : ℕ) +
            q ^ (5 : ℕ) - q ^ (3 : ℕ) * t ^ (2 : ℕ) - q ^ (2 : ℕ) * t ^ (3 : ℕ) + t ^ (5 : ℕ) +
            q ^ (4 : ℕ) + q ^ (3 : ℕ) * t + q * t ^ (3 : ℕ) + t ^ (4 : ℕ) + q ^ (3 : ℕ) +
            2 * q ^ (2 : ℕ) * t + 2 * q * t ^ (2 : ℕ) + t ^ (3 : ℕ)) +
          a ^ (3 : ℕ) * (-q ^ (2 : ℕ) * t - q * t ^ (2 : ℕ) + q ^ (2 : ℕ) + q * t + t ^ (2 : ℕ))) := by
  have ht : t ^ (8 : ℕ) * t⁻¹ ^ (8 : ℕ) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ t_ne_zero, one_pow]
  have hq : (1 - q) ^ (2 : ℕ) * ((1 - q) ^ (2 : ℕ))⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero _ one_sub_q_ne_zero)
  have key : ∀ x y u w c p : FractionRing (MvPolynomial (Fin 3) ℚ),
      x * y * (u * c * w * p) = x * u * (y * w) * (c * p) := by
    intros
    ring
  refine mul_left_cancel₀
    (mul_ne_zero (pow_ne_zero 8 t_ne_zero) (pow_ne_zero 2 one_sub_q_ne_zero)) ?_
  rw [poly_value_0000_000000, div_eq_mul_inv, key, ht, hq, one_mul, one_mul]
  ring

/-- The value `p(1100, 110000)`, which by Theorem 4.6 of Hogancamp and Mellit is, up to the
factor `((1 - q)(1 - q t⁻¹))⁻¹`, the Poincaré series of the trefoil coloured by the second
symmetric power: the polynomial of their Example 4.8. -/
theorem poly_true_true_false_false :
    poly [true, true, false, false] [true, true, false, false, false, false] =
      t⁻¹ ^ (5 : ℕ) * (1 + a) * (t + a) *
        (t ^ (5 : ℕ) + q * t ^ (3 : ℕ) + q ^ (2 : ℕ) * t + q * t ^ (2 : ℕ) +
          a * (t ^ (3 : ℕ) + q * t + t ^ (2 : ℕ) + q) + a ^ (2 : ℕ)) := by
  have ht : t ^ (5 : ℕ) * t⁻¹ ^ (5 : ℕ) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ t_ne_zero, one_pow]
  have key : ∀ x u c p : FractionRing (MvPolynomial (Fin 3) ℚ),
      x * (u * c * p) = x * u * (c * p) := by
    intros
    ring
  refine mul_left_cancel₀ (pow_ne_zero 5 t_ne_zero) ?_
  rw [poly_value_1100_110000, mul_assoc (t⁻¹ ^ (5 : ℕ) * (1 + a)), key, ht, one_mul]
  ring

/-- Example 4.7 of Hogancamp and Mellit: `p(1ˡ, 1ˡ) = (1 + a)(t + a) ⋯ (tˡ⁻¹ + a)`. -/
theorem poly_replicate_true (l : ℕ) :
    poly (List.replicate l true) (List.replicate l true) = ∏ i ∈ Finset.range l, (t ^ i + a) := by
  induction l with
  | zero => simp [poly_nil]
  | succ l ih =>
    rw [List.replicate_succ', poly_append_true_true, ih, Finset.prod_range_succ,
      List.count_replicate_self, mul_comm]

end HogancampMellit
