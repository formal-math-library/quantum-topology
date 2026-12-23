import Canon.Lemmas.SUnitEquation.Index

/-!
# The real inequalities of the vanishing lemma

In the vanishing lemma of the Subspace Theorem a coefficient of an auxiliary polynomial, restricted
to a product of hyperplanes spanned by small `S`-integral points, is estimated place by place.
At one place the logarithm of a term of that coefficient is bounded by an exponent which is linear
in the exponents `I` of a derivative of small order and `J` of a balanced monomial.  This file
proves the three real inequalities that make the product over the places less than `1`.

* `SUnitEquation.sum_exponent_le_of_isBalanced`: the exponent of one place.
* `SUnitEquation.sum_place_exponent_le`: the sum of these bounds over the places is negative.
* `SUnitEquation.mul_log_sub_lt_zero`: the constants lose against the exponent.
-/

namespace SUnitEquation

/-- The exponent of one place.  Let `D ≤ d h * lq h ≤ (1 + ε) * D` for all blocks `h`, let `I`
be the order of a derivative of index less than `ε * m` and `J` a balanced exponent of degree
`d h` in the block `h`.  Then the sum of `I (h, j) * lq h * (κ + δ)` and of
`J (h, i) * lq h * (c i - δ)` is at most `D * m` times
`2 ε (κ + δ) + (∑ c i) / n + 3 ε ∑ |c i| - δ`; here `κ` bounds the `|c i|` and `n` is the
number of coordinates. -/
theorem sum_exponent_le_of_isBalanced {m : ℕ} {ι : Type*} [Fintype ι]
    (hn : 1 ≤ Fintype.card ι) {ε D δ κ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hD : 0 ≤ D)
    (hδ : 0 ≤ δ) (c : ι → ℝ) (hκ : ∀ i, |c i| ≤ κ) (d : Fin m → ℕ) (hd : ∀ h, 0 < d h)
    (lq : Fin m → ℝ) (h1 : ∀ h, D ≤ d h * lq h) (h2 : ∀ h, d h * lq h ≤ (1 + ε) * D)
    (I J : Fin m × ι →₀ ℕ) (hI : ∑ h, ((∑ j, I (h, j) : ℕ) : ℝ) / d h < ε * m)
    (hJ : IsBalanced ε d J) (hJd : ∀ h, ∑ j, J (h, j) = d h) :
    ∑ h, ((∑ j, I (h, j) : ℕ) : ℝ) * (lq h * (κ + δ)) +
        ∑ h, ∑ i, (J (h, i) : ℝ) * (lq h * (c i - δ)) ≤
      D * m * (2 * ε * (κ + δ) + (∑ i, c i) / Fintype.card ι + 3 * ε * ∑ i, |c i| - δ) := by
  have hn0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hκ0 : 0 ≤ κ := (abs_nonneg _).trans (hκ i₀)
  have hdpos : ∀ h, (0 : ℝ) < d h := fun h => by exact_mod_cast hd h
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  -- the derivative
  have hfirst : ∑ h, ((∑ j, I (h, j) : ℕ) : ℝ) * (lq h * (κ + δ)) ≤
      D * m * (2 * ε * (κ + δ)) := by
    have h3 : ∀ h, ((∑ j, I (h, j) : ℕ) : ℝ) * (lq h * (κ + δ)) ≤
        ((∑ j, I (h, j) : ℕ) : ℝ) / d h * ((1 + ε) * D * (κ + δ)) := by
      intro h
      have e : ((∑ j, I (h, j) : ℕ) : ℝ) * (lq h * (κ + δ)) =
          ((∑ j, I (h, j) : ℕ) : ℝ) / d h * (d h * lq h * (κ + δ)) := by
        have := (hdpos h).ne'
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (h2 h) (by linarith))
        (div_nonneg (Nat.cast_nonneg _) (hdpos h).le)
    have h4 : (0 : ℝ) ≤ (1 + ε) * D * (κ + δ) :=
      mul_nonneg (mul_nonneg (by linarith) hD) (by linarith)
    have h5 : 0 ≤ ε * m * D * (κ + δ) * (1 - ε) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hε.le hm0) hD) (by linarith)) (by linarith)
    calc ∑ h, ((∑ j, I (h, j) : ℕ) : ℝ) * (lq h * (κ + δ))
        ≤ ∑ h, ((∑ j, I (h, j) : ℕ) : ℝ) / d h * ((1 + ε) * D * (κ + δ)) :=
          Finset.sum_le_sum fun h _ => h3 h
      _ = (∑ h, ((∑ j, I (h, j) : ℕ) : ℝ) / d h) * ((1 + ε) * D * (κ + δ)) := by
          rw [Finset.sum_mul]
      _ ≤ ε * m * ((1 + ε) * D * (κ + δ)) := mul_le_mul_of_nonneg_right hI.le h4
      _ ≤ D * m * (2 * ε * (κ + δ)) := by linarith
  -- the balanced monomial: its part at the coordinate `i`
  have hT : ∀ i, c i * ∑ h, (J (h, i) : ℝ) / d h * (d h * lq h) ≤
      D * m * (c i / Fintype.card ι + 3 * ε * |c i|) := by
    intro i
    set W : ℝ := ∑ h, (J (h, i) : ℝ) / d h with hW
    set T : ℝ := ∑ h, (J (h, i) : ℝ) / d h * (d h * lq h) with hT
    have hw : ∀ h, (0 : ℝ) ≤ (J (h, i) : ℝ) / d h := fun h =>
      div_nonneg (Nat.cast_nonneg _) (hdpos h).le
    have hW0 : 0 ≤ W := Finset.sum_nonneg fun h _ => hw h
    have hbal := abs_le.mp (hJ i)
    have hlow : D * W ≤ T := by
      rw [hW, hT, Finset.mul_sum]
      refine Finset.sum_le_sum fun h _ => ?_
      rw [mul_comm D]
      exact mul_le_mul_of_nonneg_left (h1 h) (hw h)
    have hup : T ≤ (1 + ε) * D * W := by
      rw [hW, hT, Finset.mul_sum]
      refine Finset.sum_le_sum fun h _ => ?_
      rw [mul_comm ((1 + ε) * D)]
      exact mul_le_mul_of_nonneg_left (h2 h) (hw h)
    have hmn : (m : ℝ) / Fintype.card ι ≤ m := div_le_self hm0 hn1
    have habs : |T - D * (m / Fintype.card ι)| ≤ 3 * ε * (D * m) := by
      rw [abs_le]
      constructor
      · have : D * (m / Fintype.card ι - ε * m) ≤ D * W :=
          mul_le_mul_of_nonneg_left (by linarith [hbal.1]) hD
        nlinarith [mul_nonneg hD hm0]
      · have h6 : (1 + ε) * D * W ≤ (1 + ε) * D * (m / Fintype.card ι + ε * m) :=
          mul_le_mul_of_nonneg_left (by linarith [hbal.2]) (mul_nonneg (by linarith) hD)
        have h7 : 0 ≤ D * m := mul_nonneg hD hm0
        have h8 : D * (m / Fintype.card ι) ≤ D * m := mul_le_mul_of_nonneg_left hmn hD
        have h9 : 0 ≤ D * (m / Fintype.card ι) := mul_nonneg hD (div_nonneg hm0 hn0.le)
        nlinarith [mul_nonneg hε.le h7, mul_nonneg hε.le h9, mul_nonneg hε.le (mul_nonneg hε.le h7),
          mul_le_mul_of_nonneg_left h8 hε.le,
          mul_le_mul_of_nonneg_left hε1 (mul_nonneg hε.le h7)]
    have h10 : c i * (T - D * (m / Fintype.card ι)) ≤ |c i| * (3 * ε * (D * m)) :=
      (le_abs_self _).trans ((abs_mul _ _).le.trans
        (mul_le_mul_of_nonneg_left habs (abs_nonneg _)))
    have e : D * m * (c i / Fintype.card ι + 3 * ε * |c i|) =
        c i * (D * (m / Fintype.card ι)) + |c i| * (3 * ε * (D * m)) := by ring
    rw [e]
    linarith
  have hsecond : ∑ h, ∑ i, (J (h, i) : ℝ) * (lq h * (c i - δ)) ≤
      D * m * ((∑ i, c i) / Fintype.card ι + 3 * ε * ∑ i, |c i| - δ) := by
    have e1 : ∀ h i, (J (h, i) : ℝ) * (lq h * (c i - δ)) =
        c i * ((J (h, i) : ℝ) / d h * (d h * lq h)) - δ * ((J (h, i) : ℝ) / d h * (d h * lq h)) := by
      intro h i
      have := (hdpos h).ne'
      field_simp
    have e2 : ∀ h, ∑ i, (J (h, i) : ℝ) / d h * (d h * lq h) = d h * lq h := by
      intro h
      rw [← Finset.sum_mul, ← Finset.sum_div]
      have : ∑ i, (J (h, i) : ℝ) = d h := by exact_mod_cast hJd h
      rw [this, div_self (hdpos h).ne', one_mul]
    have e3 : ∑ h, ∑ i, (J (h, i) : ℝ) * (lq h * (c i - δ)) =
        ∑ i, c i * ∑ h, (J (h, i) : ℝ) / d h * (d h * lq h) - δ * ∑ h, (d h * lq h) := by
      simp_rw [e1, Finset.sum_sub_distrib, ← Finset.mul_sum, e2]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
    have h11 : ∑ i, c i * ∑ h, (J (h, i) : ℝ) / d h * (d h * lq h) ≤
        ∑ i, D * m * (c i / Fintype.card ι + 3 * ε * |c i|) :=
      Finset.sum_le_sum fun i _ => hT i
    have e4 : ∑ i, D * m * (c i / Fintype.card ι + 3 * ε * |c i|) =
        D * m * ((∑ i, c i) / Fintype.card ι + 3 * ε * ∑ i, |c i|) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    have h12 : (m : ℝ) * D ≤ ∑ h, (d h * lq h) := by
      have := Finset.sum_le_sum (s := Finset.univ) fun h _ => h1 h
      simpa using this
    have h13 : δ * (m * D) ≤ δ * ∑ h, (d h * lq h) := mul_le_mul_of_nonneg_left h12 hδ
    rw [e3]
    rw [e4] at h11
    linarith
  have e : D * m * (2 * ε * (κ + δ) + (∑ i, c i) / Fintype.card ι + 3 * ε * ∑ i, |c i| - δ) =
      D * m * (2 * ε * (κ + δ)) +
        D * m * ((∑ i, c i) / Fintype.card ι + 3 * ε * ∑ i, |c i| - δ) := by ring
  rw [e]
  exact add_le_add hfirst hsecond

/-- The sum over the places of the bounds of `sum_exponent_le_of_isBalanced`, with
`κ v = ∑ i, |c v i|`, is at most `-(5 δ / 16)` when the exponents `c` have sum at most `δ / 4`
and `ε` is small. -/
theorem sum_place_exponent_le {V ι : Type*} [Fintype V] [Nonempty V] [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) (c : V → ι → ℝ) {δ ε : ℝ} (hδ : 0 < δ)
    (hc : ∑ v, ∑ i, c v i ≤ δ / 4) (hε : 0 < ε) (hε8 : ε ≤ 1 / 8)
    (hεc : ε * (16 * (∑ v, ∑ i, |c v i|) + 1) ≤ δ) :
    ∑ v, (2 * ε * ((∑ i, |c v i|) + δ) + (∑ i, c v i) / Fintype.card ι +
        3 * ε * ∑ i, |c v i| - δ) ≤ -(5 * δ / 16) := by
  have hn2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hι
  have hs1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  set A : ℝ := ∑ v, ∑ i, |c v i| with hA
  set B : ℝ := ∑ v, ∑ i, c v i with hB
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun i _ => abs_nonneg _
  have e : ∑ v, (2 * ε * ((∑ i, |c v i|) + δ) + (∑ i, c v i) / Fintype.card ι +
        3 * ε * ∑ i, |c v i| - δ) =
      5 * ε * A + 2 * ε * (Fintype.card V * δ) + B / Fintype.card ι - Fintype.card V * δ := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [e]
  have h1 : B / Fintype.card ι ≤ δ / 8 := by
    rw [div_le_iff₀ (by linarith)]
    rcases le_total 0 B with h | h
    · nlinarith
    · nlinarith
  have h2 : ε * A ≤ δ / 16 := by nlinarith
  have h3 : 2 * ε * (Fintype.card V * δ) ≤ Fintype.card V * δ / 4 := by
    have : 0 ≤ (Fintype.card V : ℝ) * δ := mul_nonneg (by linarith) hδ.le
    nlinarith
  have h4 : δ ≤ Fintype.card V * δ := by nlinarith
  linarith

/-- The constants lose against the exponent: if `d h * lq h ≤ (1 + ε) * D` and every `lq h` is at
least `7 * Λ / δ + 1`, then `(∑ d h) * Λ - D * m * (5 δ / 16) < 0`. -/
theorem mul_log_sub_lt_zero {m : ℕ} (hm : 0 < m) {Λ δ D ε : ℝ} (hδ : 0 < δ) (hD : 0 < D)
    (hε1 : ε ≤ 1) (d : Fin m → ℕ) (lq : Fin m → ℝ)
    (hlq : ∀ h, 7 * Λ / δ + 1 ≤ lq h) (h2 : ∀ h, d h * lq h ≤ (1 + ε) * D) :
    (∑ h, d h : ℕ) * Λ + D * m * -(5 * δ / 16) < 0 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hterm : ∀ h, (d h : ℝ) * Λ ≤ 2 * D * δ / 7 := by
    intro h
    have hd0 : (0 : ℝ) ≤ d h := Nat.cast_nonneg _
    have h3 : (d h : ℝ) * (7 * Λ / δ + 1) ≤ 2 * D :=
      (mul_le_mul_of_nonneg_left (hlq h) hd0).trans ((h2 h).trans (by nlinarith))
    have h4 : (d h : ℝ) * (7 * Λ / δ) ≤ 2 * D := by nlinarith
    have h5 : (d h : ℝ) * (7 * Λ / δ) = 7 * (d h * Λ) / δ := by ring
    rw [h5, div_le_iff₀ hδ] at h4
    linarith
  have hsum : ((∑ h, d h : ℕ) : ℝ) * Λ ≤ m * (2 * D * δ / 7) := by
    rw [Nat.cast_sum, Finset.sum_mul]
    have := Finset.sum_le_sum (s := Finset.univ) fun h _ => hterm h
    simpa using this
  have hpos : 0 < D * m * δ := mul_pos (mul_pos hD hm0) hδ
  nlinarith

end SUnitEquation
