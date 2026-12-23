/-
The unreduced Hogancamp–Mellit family and the induction that identifies ranks with coefficients.
-/
import Canon.Lemmas.TorusLinkHomology.HogancampMellit
import Canon.Lemmas.TorusLinkHomology.Expansion

/-!
# The induction of Hogancamp and Mellit, on the level of ranks

Hogancamp and Mellit compute the triply graded homology of the torus links by attaching a complex
`C(v, w)` to every pair of binary sequences with equally many ones and relating the homology of
`C(v, w)` to that of the complexes of smaller pairs. This file contains the part of the argument
that does not mention complexes: if a family of numbers `r v w i j k` (the ranks of the homology
of `C(v, w)` in degree `(i, j, k)`) obeys the relations that the complexes produce, then
`r v w i j k` is a coefficient of the expansion of an explicit rational function.

The rational function is the *unreduced* one, `g(v, w) = p(v, w)` for sequences without a one and
`g(v, w) = p(v, w) / (1 - q)` otherwise (`HogancampMellit.unreduced`): here the complex of a pair
with `l ≥ 1` ones contains a symmetrizer on `l` strands whose homology is free over a polynomial
ring in one variable of degree `q`, whereas the complexes of Hogancamp and Mellit contain the
reduced symmetrizer. The relations are, with `l` the number of ones of `v`,

* `g(∅, 0ⁿ) = g(0ⁿ, ∅) = ((1 + a) / (1 - q))ⁿ`;
* `g(v1, w1) = (1 + a) / (1 - q) · g(v, w)` for `l = 0` (a new strand);
* `g(v1, w1) = (t ^ l + a) g(v, w)` for `l ≥ 1` (the Markov move at the symmetrizer);
* `g(v0, w1) = g(v, 1w)` and `g(v1, w0) = g(1v, w)`;
* `g(v0, w0) = t ^ (-l) g(1v, 1w) + q t ^ (-l) g(0v, 0w)` for `l ≥ 1` (the triangle of the
  symmetrizer);
* `g(0ᵐ⁺¹, 0ⁿ⁺¹) = g(10ᵐ, 10ⁿ)` (the symmetrizer on one strand is trivial).

## Main results

* `HogancampMellit.expansionCoeff_t_pow_add_a_mul`,
  `HogancampMellit.expansionCoeff_q_mul_inv_t_pow_mul`: multiplication by `t ^ l + a` and by
  `q t ^ (-l)` on coefficients.
* `HogancampMellit.exists_forall_lt_expansionCoeff_eq_zero`: every expansion is bounded below in
  the exponent of `Q`.
* `HogancampMellit.induction_of_rules`: the induction.
-/

noncomputable section

namespace HogancampMellit

/-! ### Coefficients of products -/

/-- Multiplying by `t ^ n` shifts the exponents of `Q` and `T` by `-2 n` and `2 n`. -/
theorem expansionCoeff_t_pow_mul (n : ℕ) (x : FractionRing (MvPolynomial (Fin 3) ℚ))
    (i j k : ℤ) :
    expansionCoeff (t ^ n * x) i j k = expansionCoeff x (i + 2 * n) j (k - 2 * n) := by
  induction n generalizing i k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, expansionCoeff_t_mul, ih]
    congr 1 <;> push_cast <;> ring

/-- Multiplication by `t ^ l + a` on coefficients. -/
theorem expansionCoeff_t_pow_add_a_mul (l : ℕ) (x : FractionRing (MvPolynomial (Fin 3) ℚ))
    (i j k : ℤ) :
    expansionCoeff ((t ^ l + a) * x) i j k =
      expansionCoeff x (i + 2 * l) j (k - 2 * l) + expansionCoeff x (i + 2) (j - 1) k := by
  rw [add_mul, expansionCoeff_add, expansionCoeff_t_pow_mul, expansionCoeff_a_mul]

/-- Multiplication by `q t ^ (-l)` on coefficients. -/
theorem expansionCoeff_q_mul_inv_t_pow_mul (l : ℕ) (x : FractionRing (MvPolynomial (Fin 3) ℚ))
    (i j k : ℤ) :
    expansionCoeff (q * t⁻¹ ^ l * x) i j k = expansionCoeff x (i - 2 - 2 * l) j (k + 2 * l) := by
  rw [mul_assoc, expansionCoeff_q_mul, expansionCoeff_inv_t_pow_mul]

/-- Multiplication by `(1 + a) / (1 - q)` on coefficients: the coefficients of the product are
the partial sums along the exponent of `Q` of those of `(1 + a) x`, written as a recursion. -/
theorem expansionCoeff_unknot_mul (x : FractionRing (MvPolynomial (Fin 3) ℚ)) (i j k : ℤ) :
    expansionCoeff ((1 + a) / (1 - q) * x) i j k =
      expansionCoeff ((1 + a) / (1 - q) * x) (i - 2) j k + expansionCoeff x i j k +
        expansionCoeff x (i + 2) (j - 1) k := by
  have h : (1 + a) / (1 - q) * x = (x + a * x) * (1 - q)⁻¹ := by
    rw [div_eq_mul_inv]
    ring
  rw [h, expansionCoeff_mul_inv_one_sub_q, expansionCoeff_add, expansionCoeff_a_mul]
  ring

/-- The expansion of a rational function is bounded below in the exponent of `Q`: its
coefficients vanish for all sufficiently small exponents of `Q`, whatever the other two. -/
theorem exists_forall_lt_expansionCoeff_eq_zero (x : FractionRing (MvPolynomial (Fin 3) ℚ)) :
    ∃ i₀ : ℤ, ∀ i < i₀, ∀ j k : ℤ, expansionCoeff x i j k = 0 := by
  refine ⟨(ofLex (expansion x).order).1, fun i hi j k => ?_⟩
  refine HahnSeries.coeff_eq_zero_of_lt_order ?_
  exact Prod.Lex.toLex_lt_toLex.2 (Or.inl hi)

/-- A recursion along steps of two with a starting point has at most one solution: two sequences
that vanish far to the left and have the same differences `r i - r (i - 2)` are equal. -/
theorem eq_of_sub_two {G : Type*} [AddCommGroup G] {r r' : ℤ → G}
    (h : ∀ i, r i - r (i - 2) = r' i - r' (i - 2))
    (h₀ : ∃ i₀, ∀ i < i₀, r i = 0) (h₀' : ∃ i₀, ∀ i < i₀, r' i = 0) (i : ℤ) : r i = r' i := by
  obtain ⟨c, hc⟩ := h₀
  obtain ⟨c', hc'⟩ := h₀'
  have key : ∀ m : ℕ, r i - r' i = r (i - 2 * m) - r' (i - 2 * m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h' := h (i - 2 * m)
      have e : i - 2 * ((m + 1 : ℕ) : ℤ) = i - 2 * m - 2 := by push_cast; ring
      rw [ih, e]
      rw [sub_eq_sub_iff_add_eq_add] at h' ⊢
      rw [h', add_comm]
  have hm := key (i - min c c' + 1).toNat
  have h1 : r (i - 2 * ((i - min c c' + 1).toNat : ℤ)) = 0 := hc _ (by omega)
  have h2 : r' (i - 2 * ((i - min c c' + 1).toNat : ℤ)) = 0 := hc' _ (by omega)
  rwa [h1, h2, sub_self, sub_eq_zero] at hm

/-! ### The unreduced family -/

/-- The unreduced rational function `g(v, w)` of a pair of binary sequences: the function
`p(v, w)` of Hogancamp and Mellit when `v` has no one, and `p(v, w) / (1 - q)` otherwise. -/
def unreduced (v w : List Bool) : FractionRing (MvPolynomial (Fin 3) ℚ) :=
  if v.count true = 0 then poly v w else (1 - q)⁻¹ * poly v w

theorem unreduced_of_eq {v : List Bool} (h : v.count true = 0) (w : List Bool) :
    unreduced v w = poly v w :=
  if_pos h

theorem unreduced_of_ne {v : List Bool} (h : v.count true ≠ 0) (w : List Bool) :
    unreduced v w = (1 - q)⁻¹ * poly v w :=
  if_neg h

/-- On zero sequences the unreduced function is the function of Hogancamp and Mellit. -/
theorem unreduced_replicate_false (m : ℕ) (w : List Bool) :
    unreduced (List.replicate m false) w = poly (List.replicate m false) w :=
  unreduced_of_eq (count_true_replicate_false m) w

theorem unreduced_nil_left (w : List Bool) :
    unreduced [] w = ((1 + a) / (1 - q)) ^ w.length := by
  rw [unreduced_of_eq (by simp), poly_nil_left]

theorem unreduced_nil_right {v : List Bool} (h : v.count true = 0) :
    unreduced v [] = ((1 + a) / (1 - q)) ^ v.length := by
  rw [unreduced_of_eq h, poly_nil_right]

/-- `g(v1, w1) = (1 + a) / (1 - q) · g(v, w)` for a sequence `v` without a one. -/
theorem unreduced_append_true_true_of_eq {v : List Bool} (h : v.count true = 0) (w : List Bool) :
    unreduced (v ++ [true]) (w ++ [true]) = (1 + a) / (1 - q) * unreduced v w := by
  rw [unreduced_of_ne (by simp), unreduced_of_eq h, poly_append_true_true, h, pow_zero,
    div_eq_mul_inv]
  ring

/-- `g(v1, w1) = (t ^ l + a) g(v, w)` for a sequence `v` with `l ≥ 1` ones. -/
theorem unreduced_append_true_true {v : List Bool} (h : v.count true ≠ 0) (w : List Bool) :
    unreduced (v ++ [true]) (w ++ [true]) = (t ^ v.count true + a) * unreduced v w := by
  rw [unreduced_of_ne (by simp), unreduced_of_ne h, poly_append_true_true]
  ring

/-- `g(v0, w1) = g(v, 1w)`. -/
theorem unreduced_append_false_true (v w : List Bool) :
    unreduced (v ++ [false]) (w ++ [true]) = unreduced v (true :: w) := by
  by_cases h : v.count true = 0
  · rw [unreduced_of_eq (by simpa using h), unreduced_of_eq h, poly_append_false_true]
  · rw [unreduced_of_ne (by simpa using h), unreduced_of_ne h, poly_append_false_true]

/-- `g(v1, w0) = g(1v, w)`. -/
theorem unreduced_append_true_false (v w : List Bool) :
    unreduced (v ++ [true]) (w ++ [false]) = unreduced (true :: v) w := by
  rw [unreduced_of_ne (by simp), unreduced_of_ne (by simp), poly_append_true_false]

/-- `g(v0, w0) = t ^ (-l) g(1v, 1w) + q t ^ (-l) g(0v, 0w)` for a sequence `v` with `l ≥ 1`
ones. -/
theorem unreduced_append_false_false {v : List Bool} (h : v.count true ≠ 0) (w : List Bool) :
    unreduced (v ++ [false]) (w ++ [false]) =
      t⁻¹ ^ v.count true * unreduced (true :: v) (true :: w) +
        q * t⁻¹ ^ v.count true * unreduced (false :: v) (false :: w) := by
  rw [unreduced_of_ne (by simpa using h), unreduced_of_ne (by simp),
    unreduced_of_ne (by simpa using h), poly_append_false_false_of_ne _ _ h]
  ring

/-- `g(0ᵐ⁺¹, 0ⁿ⁺¹) = g(10ᵐ, 10ⁿ)`. -/
theorem unreduced_replicate_succ (m n : ℕ) :
    unreduced (List.replicate (m + 1) false) (List.replicate (n + 1) false) =
      unreduced (true :: List.replicate m false) (true :: List.replicate n false) := by
  rw [unreduced_replicate_false, unreduced_of_ne (by simp), poly_replicate_succ]

/-! ### The induction -/

/-- **The induction of Hogancamp and Mellit on the level of ranks.** Let `E v w` be a property of
pairs of binary sequences and `r v w i j k` rational numbers (to be thought of as: the homology
of the complex `C(v, w)` is free of finite rank in every degree and vanishes in odd homological
degrees, and `r v w i j k` is its rank in degree `(i, j, k)`). Write `l` for the number of ones
of `v`. Suppose that

* the pairs `(∅, 0ⁿ)` and `(0ᵐ, ∅)` have the property, with the ranks of a polynomial ring;
* a pair `(v, w)` of zero sequences with the property passes it to `(v1, w1)`, whose ranks are
  determined by the recursion
  `r (v1, w1) i = r (v1, w1) (i - 2) + r (v, w) i + (the shift by a of r (v, w)) i`
  and vanish for `i` small;
* a pair `(v, w)` with `l ≥ 1` passes the property to `(v1, w1)`, with ranks multiplied by
  `t ^ l + a`;
* `(v, 1w)` passes the property to `(v0, w1)` and `(1v, w)` passes it to `(v1, w0)`, with the
  same ranks;
* for `l ≥ 1`, the pairs `(1v, 1w)` and `(0v, 0w)` pass the property to `(v0, w0)`, with
  `r (v0, w0) = t ^ (-l) r (1v, 1w) + q t ^ (-l) r (0v, 0w)`;
* `(10ᵐ, 10ⁿ)` passes the property to `(0ᵐ⁺¹, 0ⁿ⁺¹)`, with the same ranks.

Then every pair with equally many ones has the property, and its ranks are the coefficients of
the unreduced function. -/
theorem induction_of_rules (E : List Bool → List Bool → Prop)
    (r : List Bool → List Bool → ℤ → ℤ → ℤ → ℚ)
    (nil_left : ∀ n, E [] (List.replicate n false) ∧ ∀ i j k,
      r [] (List.replicate n false) i j k = expansionCoeff (((1 + a) / (1 - q)) ^ n) i j k)
    (nil_right : ∀ m, E (List.replicate m false) [] ∧ ∀ i j k,
      r (List.replicate m false) [] i j k = expansionCoeff (((1 + a) / (1 - q)) ^ m) i j k)
    (strand : ∀ v w : List Bool, v.count true = 0 → w.count true = 0 → E v w →
      (∀ j k, ∃ i₀, ∀ i < i₀, r v w i j k = 0) →
      E (v ++ [true]) (w ++ [true]) ∧
      (∀ i j k, r (v ++ [true]) (w ++ [true]) i j k =
        r (v ++ [true]) (w ++ [true]) (i - 2) j k + r v w i j k + r v w (i + 2) (j - 1) k) ∧
      ∀ j k, ∃ i₀, ∀ i < i₀, r (v ++ [true]) (w ++ [true]) i j k = 0)
    (markov : ∀ v w : List Bool, v.count true = w.count true → v.count true ≠ 0 → E v w →
      E (v ++ [true]) (w ++ [true]) ∧
      ∀ i j k, r (v ++ [true]) (w ++ [true]) i j k =
        r v w (i + 2 * v.count true) j (k - 2 * v.count true) + r v w (i + 2) (j - 1) k)
    (ft : ∀ v w : List Bool, v.count true = (true :: w).count true → E v (true :: w) →
      E (v ++ [false]) (w ++ [true]) ∧
      ∀ i j k, r (v ++ [false]) (w ++ [true]) i j k = r v (true :: w) i j k)
    (tf : ∀ v w : List Bool, (true :: v).count true = w.count true → E (true :: v) w →
      E (v ++ [true]) (w ++ [false]) ∧
      ∀ i j k, r (v ++ [true]) (w ++ [false]) i j k = r (true :: v) w i j k)
    (triangle : ∀ v w : List Bool, v.count true = w.count true → v.count true ≠ 0 →
      E (true :: v) (true :: w) → E (false :: v) (false :: w) →
      E (v ++ [false]) (w ++ [false]) ∧
      ∀ i j k, r (v ++ [false]) (w ++ [false]) i j k =
        r (true :: v) (true :: w) (i - 2 * v.count true) j (k + 2 * v.count true) +
          r (false :: v) (false :: w) (i - 2 - 2 * v.count true) j (k + 2 * v.count true))
    (zeros : ∀ m n, E (true :: List.replicate m false) (true :: List.replicate n false) →
      E (List.replicate (m + 1) false) (List.replicate (n + 1) false) ∧
      ∀ i j k, r (List.replicate (m + 1) false) (List.replicate (n + 1) false) i j k =
        r (true :: List.replicate m false) (true :: List.replicate n false) i j k)
    (v w : List Bool) (h : v.count true = w.count true) :
    E v w ∧ ∀ i j k, r v w i j k = expansionCoeff (unreduced v w) i j k := by
  induction v, w using pair_induction with
  | nil_left w =>
    have hw : w = List.replicate w.length false :=
      eq_replicate_of_count_true_eq_zero (by simpa using h.symm)
    rw [unreduced_nil_left, hw, List.length_replicate]
    exact nil_left w.length
  | nil_right v =>
    have hv0 : v.count true = 0 := by simpa using h
    have hv : v = List.replicate v.length false := eq_replicate_of_count_true_eq_zero hv0
    rw [unreduced_nil_right hv0, hv, List.length_replicate]
    exact nil_right v.length
  | tt v w ih =>
    have h' : v.count true = w.count true := by simpa using h
    obtain ⟨hE, hr⟩ := ih h'
    by_cases h0 : v.count true = 0
    · obtain ⟨hE', hr', hr₀⟩ := strand v w h0 (h' ▸ h0) hE fun j k => by
        obtain ⟨i₀, hi₀⟩ := exists_forall_lt_expansionCoeff_eq_zero (unreduced v w)
        exact ⟨i₀, fun i hi => by rw [hr, hi₀ i hi]⟩
      refine ⟨hE', fun i j k => ?_⟩
      refine eq_of_sub_two (r := fun i => r (v ++ [true]) (w ++ [true]) i j k)
        (r' := fun i => expansionCoeff (unreduced (v ++ [true]) (w ++ [true])) i j k)
        (fun i => ?_) (hr₀ j k) ?_ i
      · show r (v ++ [true]) (w ++ [true]) i j k - r (v ++ [true]) (w ++ [true]) (i - 2) j k =
          expansionCoeff (unreduced (v ++ [true]) (w ++ [true])) i j k -
            expansionCoeff (unreduced (v ++ [true]) (w ++ [true])) (i - 2) j k
        rw [hr' i j k, unreduced_append_true_true_of_eq h0, expansionCoeff_unknot_mul _ i j k,
          hr, hr]
        ring
      · obtain ⟨i₀, hi₀⟩ :=
          exists_forall_lt_expansionCoeff_eq_zero (unreduced (v ++ [true]) (w ++ [true]))
        exact ⟨i₀, fun i hi => hi₀ i hi j k⟩
    · obtain ⟨hE', hr'⟩ := markov v w h' h0 hE
      refine ⟨hE', fun i j k => ?_⟩
      rw [hr', hr, hr, unreduced_append_true_true h0, expansionCoeff_t_pow_add_a_mul]
  | ft v w ih =>
    have h' : v.count true = (true :: w).count true := by simpa using h
    obtain ⟨hE, hr⟩ := ih h'
    obtain ⟨hE', hr'⟩ := ft v w h' hE
    exact ⟨hE', fun i j k => by rw [hr', hr, unreduced_append_false_true]⟩
  | tf v w ih =>
    have h' : (true :: v).count true = w.count true := by simpa using h
    obtain ⟨hE, hr⟩ := ih h'
    obtain ⟨hE', hr'⟩ := tf v w h' hE
    exact ⟨hE', fun i j k => by rw [hr', hr, unreduced_append_true_false]⟩
  | ff₀ v w h0 ih =>
    have h' : v.count true = w.count true := by simpa using h
    have hv : v = List.replicate v.length false := eq_replicate_of_count_true_eq_zero h0
    have hw : w = List.replicate w.length false :=
      eq_replicate_of_count_true_eq_zero (h' ▸ h0)
    obtain ⟨hE, hr⟩ := ih (by simpa using h)
    rw [hv, hw] at hE hr
    obtain ⟨hE', hr'⟩ := zeros v.length w.length hE
    have hv' : v ++ [false] = List.replicate (v.length + 1) false := by
      rw [List.replicate_succ', ← hv]
    have hw' : w ++ [false] = List.replicate (w.length + 1) false := by
      rw [List.replicate_succ', ← hw]
    rw [hv', hw']
    exact ⟨hE', fun i j k => by rw [hr', hr, unreduced_replicate_succ]⟩
  | ff v w h0 ih1 ih2 =>
    have h' : v.count true = w.count true := by simpa using h
    obtain ⟨hE1, hr1⟩ := ih1 (by simpa using h)
    obtain ⟨hE2, hr2⟩ := ih2 (by simpa using h)
    obtain ⟨hE', hr'⟩ := triangle v w h' h0 hE1 hE2
    refine ⟨hE', fun i j k => ?_⟩
    rw [hr', hr1, hr2, unreduced_append_false_false h0, expansionCoeff_add,
      expansionCoeff_inv_t_pow_mul, expansionCoeff_q_mul_inv_t_pow_mul]

end HogancampMellit
