/-
The unreduced Elias–Hogancamp series and the induction that identifies ranks with coefficients.
-/
import Canon.Lemmas.TorusLinkHomology.EliasHogancamp
import Canon.TorusLinkHomology.Variables

/-!
# The induction of Elias and Hogancamp, on the level of ranks

Elias and Hogancamp compute the triply graded homology of the full twist by attaching a complex
`C_v` to every binary sequence `v` and relating the homology of `C_v` to that of the complexes of
smaller sequences. This file contains the part of the argument that does not mention complexes:
if a family of integers `r v i j k` (the ranks of the homology of `C_v` in degree `(i, j, k)`)
obeys the relations that the complexes produce, then `r v i j k` is a coefficient of an explicit
power series.

The series is the *unreduced* one, `g_v = f_v` for a sequence `v` without a one and
`g_v = f_v / (1 - q)` otherwise (`EliasHogancamp.unreducedFamily`): the complex of a sequence with
a one contains a symmetrizer, whose homology is free over a polynomial ring in one variable of
degree `q`. The relations are

* `g_∅ = 1`;
* `g_{0ᵏ1} = (1 + a) / (1 - q) · g_{0ᵏ}` (a new strand next to a full twist);
* `g_{v1} = (t ^ |v| + a) g_v` for `v` with a one (the Markov move);
* `g_{v0} = q g_{0v} + g_{1v}` for `v` with a one (the triangle of the symmetrizer);
* `g_{0ⁿ⁺¹} = g_{10ⁿ}` (the symmetrizer on one strand is trivial).

## Main results

* `EliasHogancamp.qatCoeff_X_mul`, `EliasHogancamp.qatCoeff_C_X_one_pow_mul`,
  `EliasHogancamp.qatCoeff_C_X_zero_mul`: multiplication by `q`, `t ^ l`, `a` on coefficients.
* `EliasHogancamp.induction_of_rules`: the induction.
-/

namespace EliasHogancamp

open PowerSeries

/-! ### Coefficients in the variables `Q`, `A`, `T` -/

/-- The condition under which `Q ^ i * A ^ j * T ^ k` comes from a monomial in `q`, `a`, `t`. -/
theorem qatIndex_eq_some {i j k : ℤ} (d e g : ℕ) (hi : i = 2 * d - 2 * e - 2 * g) (hj : j = e)
    (hk : k = 2 * g) : qatIndex i j k = some (d, e, g) := by
  subst hi hj hk
  unfold qatIndex
  rw [if_pos ⟨by omega, by omega, by omega, by omega, by omega⟩]
  have h1 : ((2 * (d : ℤ) - 2 * e - 2 * g + 2 * e + 2 * g) / 2).toNat = d := by omega
  have h2 : ((2 * (g : ℤ)) / 2).toNat = g := by omega
  rw [h1, h2, Int.toNat_natCast]

/-- The coefficient of `Q ^ (2d - 2e - 2g) * A ^ e * T ^ (2g)` in `f(Q², Q⁻²A, T²Q⁻²)` is the
coefficient of `q ^ d * a ^ e * t ^ g` in `f`. -/
theorem qatCoeff_of_eq (f : PowerSeries (MvPolynomial (Fin 2) ℤ)) {i j k : ℤ} (d e g : ℕ)
    (hi : i = 2 * d - 2 * e - 2 * g) (hj : j = e) (hk : k = 2 * g) :
    qatCoeff f i j k =
      MvPolynomial.coeff (Finsupp.single 0 e + Finsupp.single 1 g) (coeff d f) := by
  unfold qatCoeff
  rw [qatIndex_eq_some d e g hi hj hk]

/-- The coefficient of `Q ^ i * A ^ j * T ^ k` vanishes unless the exponents come from a monomial
in `q`, `a`, `t`. -/
theorem qatCoeff_eq_zero (f : PowerSeries (MvPolynomial (Fin 2) ℤ)) {i j k : ℤ}
    (h : ¬(0 ≤ j ∧ 0 ≤ k ∧ i % 2 = 0 ∧ k % 2 = 0 ∧ 0 ≤ i + 2 * j + k)) :
    qatCoeff f i j k = 0 := by
  unfold qatCoeff qatIndex
  rw [if_neg h]

/-- The exponents `(i, j, k)` either come from a monomial `q ^ d * a ^ e * t ^ g` or fail the
condition for that. -/
theorem exists_index_or (i j k : ℤ) :
    (∃ d e g : ℕ, i = 2 * d - 2 * e - 2 * g ∧ j = e ∧ k = 2 * g) ∨
      ¬(0 ≤ j ∧ 0 ≤ k ∧ i % 2 = 0 ∧ k % 2 = 0 ∧ 0 ≤ i + 2 * j + k) := by
  by_cases h : 0 ≤ j ∧ 0 ≤ k ∧ i % 2 = 0 ∧ k % 2 = 0 ∧ 0 ≤ i + 2 * j + k
  · refine Or.inl ⟨((i + 2 * j + k) / 2).toNat, j.toNat, (k / 2).toNat, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
  · exact Or.inr h

/-- For fixed `j` and `k` the coefficients of `Q ^ i * A ^ j * T ^ k` vanish for `i` small. -/
theorem qatCoeff_eq_zero_of_lt (f : PowerSeries (MvPolynomial (Fin 2) ℤ)) {i j k : ℤ}
    (h : i < -2 * j - k) : qatCoeff f i j k = 0 :=
  qatCoeff_eq_zero f fun h' => by omega

theorem qatCoeff_add (f f' : PowerSeries (MvPolynomial (Fin 2) ℤ)) (i j k : ℤ) :
    qatCoeff (f + f') i j k = qatCoeff f i j k + qatCoeff f' i j k := by
  rcases exists_index_or i j k with ⟨d, e, g, hi, hj, hk⟩ | h
  · rw [qatCoeff_of_eq _ d e g hi hj hk, qatCoeff_of_eq _ d e g hi hj hk,
      qatCoeff_of_eq _ d e g hi hj hk, map_add, MvPolynomial.coeff_add]
  · rw [qatCoeff_eq_zero _ h, qatCoeff_eq_zero _ h, qatCoeff_eq_zero _ h, add_zero]

/-- The series `1` is the monomial `Q ^ 0 * A ^ 0 * T ^ 0`. -/
theorem qatCoeff_one (i j k : ℤ) :
    qatCoeff 1 i j k = if i = 0 ∧ j = 0 ∧ k = 0 then 1 else 0 := by
  rcases exists_index_or i j k with ⟨d, e, g, hi, hj, hk⟩ | h
  · rw [qatCoeff_of_eq _ d e g hi hj hk, coeff_one]
    by_cases hd : d = 0
    · rw [if_pos hd, MvPolynomial.coeff_one]
      by_cases heg : e = 0 ∧ g = 0
      · rw [if_pos (by rw [heg.1, heg.2]; simp), if_pos (by omega)]
      · rw [if_neg, if_neg (by omega)]
        intro h0
        apply heg
        have h1 := DFunLike.congr_fun h0 0
        have h2 := DFunLike.congr_fun h0 1
        simp at h1 h2
        omega
    · rw [if_neg hd, MvPolynomial.coeff_zero, if_neg]
      rintro ⟨h1, h2, h3⟩
      omega
  · rw [qatCoeff_eq_zero _ h, if_neg]
    rintro ⟨rfl, rfl, rfl⟩
    exact h (by omega)

/-- Multiplication by `q = Q²` moves the coefficients by two steps in the `Q`-degree. -/
theorem qatCoeff_X_mul (f : PowerSeries (MvPolynomial (Fin 2) ℤ)) (i j k : ℤ) :
    qatCoeff (X * f) i j k = qatCoeff f (i - 2) j k := by
  rcases exists_index_or i j k with ⟨d, e, g, hi, hj, hk⟩ | h
  · rw [qatCoeff_of_eq _ d e g hi hj hk]
    cases d with
    | zero =>
      rw [coeff_zero_X_mul, MvPolynomial.coeff_zero, qatCoeff_eq_zero]
      rintro ⟨-, -, -, -, h⟩
      push_cast at hi
      omega
    | succ d =>
      rw [coeff_succ_X_mul, qatCoeff_of_eq _ d e g (by push_cast at hi ⊢; omega) hj hk]
  · rw [qatCoeff_eq_zero _ h, qatCoeff_eq_zero]
    rintro ⟨h1, h2, h3, h4, h5⟩
    exact h ⟨h1, h2, by omega, h4, by omega⟩

/-- Multiplication by `t ^ l = T ^ (2l) * Q ^ (-2l)` on coefficients. -/
theorem qatCoeff_C_X_one_pow_mul (l : ℕ) (f : PowerSeries (MvPolynomial (Fin 2) ℤ))
    (i j k : ℤ) :
    qatCoeff (C (MvPolynomial.X 1 ^ l) * f) i j k = qatCoeff f (i + 2 * l) j (k - 2 * l) := by
  rcases exists_index_or i j k with ⟨d, e, g, hi, hj, hk⟩ | h
  · rw [qatCoeff_of_eq _ d e g hi hj hk, coeff_C_mul, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.coeff_monomial_mul', one_mul]
    by_cases hl : l ≤ g
    · obtain ⟨g', rfl⟩ := Nat.exists_eq_add_of_le hl
      have hle : Finsupp.single (1 : Fin 2) l ≤ Finsupp.single 0 e + Finsupp.single 1 (l + g') := by
        intro x
        fin_cases x <;> simp
      have hsub : Finsupp.single (0 : Fin 2) e + Finsupp.single 1 (l + g') - Finsupp.single 1 l =
          Finsupp.single 0 e + Finsupp.single 1 g' := by
        ext x
        fin_cases x <;> simp
      rw [if_pos hle, hsub, qatCoeff_of_eq _ d e g' (by push_cast at hi ⊢; omega) hj
        (by push_cast at hk ⊢; omega)]
    · rw [if_neg, qatCoeff_eq_zero]
      · rintro ⟨-, h, -⟩
        omega
      · intro hle
        have := hle 1
        simp at this
        omega
  · rw [qatCoeff_eq_zero _ h, qatCoeff_eq_zero]
    rintro ⟨h1, h2, h3, h4, h5⟩
    exact h ⟨h1, by omega, by omega, by omega, by omega⟩

/-- Multiplication by `a = A * Q ^ (-2)` on coefficients. -/
theorem qatCoeff_C_X_zero_mul (f : PowerSeries (MvPolynomial (Fin 2) ℤ)) (i j k : ℤ) :
    qatCoeff (C (MvPolynomial.X 0) * f) i j k = qatCoeff f (i + 2) (j - 1) k := by
  rcases exists_index_or i j k with ⟨d, e, g, hi, hj, hk⟩ | h
  · rw [qatCoeff_of_eq _ d e g hi hj hk, coeff_C_mul, ← pow_one (MvPolynomial.X 0),
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul', one_mul]
    cases e with
    | zero =>
      rw [if_neg, qatCoeff_eq_zero]
      · rintro ⟨h, -⟩
        omega
      · intro hle
        have := hle 0
        simp at this
    | succ e =>
      have hle : Finsupp.single (0 : Fin 2) 1 ≤ Finsupp.single 0 (e + 1) + Finsupp.single 1 g := by
        intro x
        fin_cases x <;> simp
      have hsub : Finsupp.single (0 : Fin 2) (e + 1) + Finsupp.single 1 g - Finsupp.single 0 1 =
          Finsupp.single 0 e + Finsupp.single 1 g := by
        ext x
        fin_cases x <;> simp
      rw [if_pos hle, hsub, qatCoeff_of_eq _ d e g (by push_cast at hi ⊢; omega)
        (by push_cast at hj ⊢; omega) hk]
  · rw [qatCoeff_eq_zero _ h, qatCoeff_eq_zero]
    rintro ⟨h1, h2, h3, h4, h5⟩
    exact h ⟨by omega, h2, by omega, h4, by omega⟩

/-- Multiplication by `t ^ l + a` on coefficients. -/
theorem qatCoeff_C_mul (l : ℕ) (f : PowerSeries (MvPolynomial (Fin 2) ℤ)) (i j k : ℤ) :
    qatCoeff (C (MvPolynomial.X 1 ^ l + MvPolynomial.X 0) * f) i j k =
      qatCoeff f (i + 2 * l) j (k - 2 * l) + qatCoeff f (i + 2) (j - 1) k := by
  rw [map_add, add_mul, qatCoeff_add, qatCoeff_C_X_one_pow_mul, qatCoeff_C_X_zero_mul]

/-- Division by `1 - q` on coefficients: the coefficients of `f / (1 - q)` are the partial sums
of those of `f` along the `Q`-degree, written as a recursion. -/
theorem qatCoeff_mk_one_mul (f : PowerSeries (MvPolynomial (Fin 2) ℤ)) (i j k : ℤ) :
    qatCoeff (mk 1 * f) i j k = qatCoeff (mk 1 * f) (i - 2) j k + qatCoeff f i j k := by
  have h : mk 1 * f = X * (mk 1 * f) + f := by
    linear_combination f * mk_one_mul_one_sub_eq_one (MvPolynomial (Fin 2) ℤ)
  conv_lhs => rw [h]
  rw [qatCoeff_add, qatCoeff_X_mul]

/-- A recursion along steps of two with a starting point has at most one solution: two sequences
of integers that vanish far to the left and have the same differences `r i - r (i - 2)` are
equal. -/
theorem eq_of_sub_two {r r' : ℤ → ℤ} (h : ∀ i, r i - r (i - 2) = r' i - r' (i - 2))
    (h₀ : ∃ i₀, ∀ i < i₀, r i = 0) (h₀' : ∃ i₀, ∀ i < i₀, r' i = 0) (i : ℤ) : r i = r' i := by
  obtain ⟨a, ha⟩ := h₀
  obtain ⟨b, hb⟩ := h₀'
  have key : ∀ m : ℕ, r i - r' i = r (i - 2 * m) - r' (i - 2 * m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ih]
      have := h (i - 2 * m)
      have e : i - 2 * ((m + 1 : ℕ) : ℤ) = i - 2 * m - 2 := by push_cast; ring
      rw [e]
      linarith
  have hm := key (i - min a b + 1).toNat
  have h1 : r (i - 2 * ((i - min a b + 1).toNat : ℤ)) = 0 := ha _ (by omega)
  have h2 : r' (i - 2 * ((i - min a b + 1).toNat : ℤ)) = 0 := hb _ (by omega)
  rw [h1, h2] at hm
  linarith

/-! ### The unreduced series -/

/-- The unreduced series `g_v` of a binary sequence: the series `f_v` of Elias and Hogancamp for
a sequence without a one, and `f_v / (1 - q)` for a sequence with a one. -/
noncomputable def unreducedFamily (v : List Bool) : PowerSeries (MvPolynomial (Fin 2) ℤ) :=
  if true ∈ v then mk 1 * series v else series v

theorem unreducedFamily_of_mem {v : List Bool} (h : true ∈ v) :
    unreducedFamily v = mk 1 * series v :=
  if_pos h

theorem unreducedFamily_of_not_mem {v : List Bool} (h : true ∉ v) :
    unreducedFamily v = series v :=
  if_neg h

theorem unreducedFamily_nil : unreducedFamily [] = 1 := by
  rw [unreducedFamily_of_not_mem (by simp), series_nil]

/-- On a zero sequence the unreduced series is the series of Elias and Hogancamp. -/
theorem unreducedFamily_replicate_false (n : ℕ) :
    unreducedFamily (List.replicate n false) = series (List.replicate n false) :=
  unreducedFamily_of_not_mem (by simp)

/-- A sequence without a one is a zero sequence. -/
theorem eq_replicate_false {v : List Bool} (h : true ∉ v) :
    v = List.replicate v.length false := by
  refine List.eq_replicate_iff.2 ⟨rfl, fun b hb => ?_⟩
  cases b
  · rfl
  · exact absurd hb h

/-- `g_{v1} = (t ^ |v| + a) g_v` for a sequence `v` with a one. -/
theorem unreducedFamily_append_true {v : List Bool} (h : true ∈ v) :
    unreducedFamily (v ++ [true]) =
      C (MvPolynomial.X 1 ^ v.count true + MvPolynomial.X 0) * unreducedFamily v := by
  rw [unreducedFamily_of_mem (by simp), unreducedFamily_of_mem h, series_append_true]
  ring

/-- `g_{v1} = (1 + a) / (1 - q) · g_v` for a sequence `v` without a one. -/
theorem unreducedFamily_append_true_of_not_mem {v : List Bool} (h : true ∉ v) :
    unreducedFamily (v ++ [true]) =
      mk 1 * (C (MvPolynomial.X 1 ^ 0 + MvPolynomial.X 0) * unreducedFamily v) := by
  rw [unreducedFamily_of_mem (by simp), unreducedFamily_of_not_mem h, series_append_true,
    List.count_eq_zero.2 h]

/-- `g_{v0} = q g_{0v} + g_{1v}` for a sequence `v` with a one. -/
theorem unreducedFamily_append_false {v : List Bool} (h : true ∈ v) :
    unreducedFamily (v ++ [false]) =
      X * unreducedFamily (false :: v) + unreducedFamily (true :: v) := by
  rw [unreducedFamily_of_mem (by simp [h]), unreducedFamily_of_mem (by simp [h]),
    unreducedFamily_of_mem (by simp), series_append_false]
  ring

/-- `g_{0ⁿ⁺¹} = g_{10ⁿ}`. -/
theorem unreducedFamily_replicate_succ (n : ℕ) :
    unreducedFamily (List.replicate (n + 1) false) =
      unreducedFamily (true :: List.replicate n false) := by
  rw [unreducedFamily_replicate_false, unreducedFamily_of_mem (by simp), List.replicate_succ',
    series_append_false_of_not_mem (by simp)]

/-! ### The induction -/

/-- **The induction of Elias and Hogancamp on the level of ranks.** Let `E v` be a property of
binary sequences and `r v i j k` integers (to be thought of as: the homology of the complex `C_v`
is free of finite rank in every degree and vanishes in odd homological degrees, and `r v i j k` is
its rank in degree `(i, j, k)`). Suppose that

* the empty sequence has the property, with the rank of the ground ring;
* a zero sequence `0ⁿ` with the property passes it to `0ⁿ1`, whose ranks are determined by the
  recursion `r (0ⁿ1) i = r (0ⁿ1) (i - 2) + r (0ⁿ) i + (the shift by a of r (0ⁿ)) i` and vanish for
  `i` small;
* a sequence `v` with a one passes the property to `v1`, with ranks multiplied by `t ^ |v| + a`;
* for `v` with a one, `0v` and `1v` pass the property to `v0`, with `r (v0) = q r (0v) + r (1v)`;
* `10ⁿ` passes the property to `0ⁿ⁺¹`, with the same ranks.

Then every sequence has the property, and its ranks are the coefficients of the unreduced
series. -/
theorem induction_of_rules (E : List Bool → Prop) (r : List Bool → ℤ → ℤ → ℤ → ℤ)
    (nil : E [] ∧ ∀ i j k, r [] i j k = if i = 0 ∧ j = 0 ∧ k = 0 then 1 else 0)
    (strand : ∀ n, E (List.replicate n false) →
      (∀ j k, ∃ i₀, ∀ i < i₀, r (List.replicate n false) i j k = 0) →
      E (List.replicate n false ++ [true]) ∧
      (∀ i j k, r (List.replicate n false ++ [true]) i j k =
        r (List.replicate n false ++ [true]) (i - 2) j k + r (List.replicate n false) i j k +
          r (List.replicate n false) (i + 2) (j - 1) k) ∧
      ∀ j k, ∃ i₀, ∀ i < i₀, r (List.replicate n false ++ [true]) i j k = 0)
    (markov : ∀ v, true ∈ v → E v → E (v ++ [true]) ∧
      ∀ i j k, r (v ++ [true]) i j k =
        r v (i + 2 * v.count true) j (k - 2 * v.count true) + r v (i + 2) (j - 1) k)
    (triangle : ∀ v, true ∈ v → E (false :: v) → E (true :: v) → E (v ++ [false]) ∧
      ∀ i j k, r (v ++ [false]) i j k = r (false :: v) (i - 2) j k + r (true :: v) i j k)
    (zeros : ∀ n, E (true :: List.replicate n false) → E (List.replicate (n + 1) false) ∧
      ∀ i j k, r (List.replicate (n + 1) false) i j k = r (true :: List.replicate n false) i j k)
    (v : List Bool) :
    E v ∧ ∀ i j k, r v i j k = qatCoeff (unreducedFamily v) i j k := by
  induction v using append_induction with
  | nil => exact ⟨nil.1, fun i j k => by rw [nil.2, unreducedFamily_nil, qatCoeff_one]⟩
  | append_true u ih =>
    by_cases hu : true ∈ u
    · obtain ⟨hE, hr⟩ := markov u hu ih.1
      refine ⟨hE, fun i j k => ?_⟩
      rw [hr, ih.2, ih.2, unreducedFamily_append_true hu, qatCoeff_C_mul]
    · have hrep := eq_replicate_false hu
      obtain ⟨hE, hr, hr₀⟩ := strand u.length (hrep ▸ ih.1) (fun j k =>
        ⟨-2 * j - k, fun i hi => by rw [← hrep, ih.2, qatCoeff_eq_zero_of_lt _ hi]⟩)
      rw [← hrep] at hE hr hr₀
      refine ⟨hE, fun i j k => ?_⟩
      refine eq_of_sub_two (r := fun i => r (u ++ [true]) i j k)
        (r' := fun i => qatCoeff (unreducedFamily (u ++ [true])) i j k) (fun i => ?_) (hr₀ j k)
        ⟨-2 * j - k, fun i hi => qatCoeff_eq_zero_of_lt _ hi⟩ i
      show r (u ++ [true]) i j k - r (u ++ [true]) (i - 2) j k =
        qatCoeff (unreducedFamily (u ++ [true])) i j k -
          qatCoeff (unreducedFamily (u ++ [true])) (i - 2) j k
      rw [hr i j k, unreducedFamily_append_true_of_not_mem hu, qatCoeff_mk_one_mul _ i j k,
        qatCoeff_C_mul, ih.2, ih.2]
      push_cast
      ring_nf
  | append_false u hu ih₀ ih₁ =>
    obtain ⟨hE, hr⟩ := triangle u hu ih₀.1 ih₁.1
    refine ⟨hE, fun i j k => ?_⟩
    rw [hr, ih₀.2, ih₁.2, unreducedFamily_append_false hu, qatCoeff_add, qatCoeff_X_mul]
  | zeros u hu ih =>
    have hrep : u ++ [false] = List.replicate (u.length + 1) false := by
      rw [List.replicate_succ', ← eq_replicate_false hu]
    have hrep' : true :: u = true :: List.replicate u.length false := by
      rw [← eq_replicate_false hu]
    obtain ⟨hE, hr⟩ := zeros u.length (hrep' ▸ ih.1)
    rw [← hrep, ← hrep'] at hr
    refine ⟨hrep ▸ hE, fun i j k => ?_⟩
    rw [hr, ih.2, hrep, unreducedFamily_replicate_succ, ← hrep']

end EliasHogancamp
