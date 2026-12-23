import Canon.Lemmas.SmallIndexSubfactors.Obstructions.OneLeafSpokeUpper

/-!
# The sides of a stable quadruple point with three children

With `r k = d cheb k / cheb (k + 1)` and `s k = d / cheb (k + 1)`, four sides `a ≤ b ≤ c ≤ m` of
positive length with ratios adding up to `d ^ 2` in `(5, 21 / 4]` that satisfy the inequality of
the minors and the inequality of a pair of equal sides are `1, 1, k, k` or one of eight sets.

## Main results

* `FarTopology.Subf.sides_of_square`: the list of the sides.
-/

open GapArithmetic SmallIndexSubfactors

namespace FarTopology.Subf

/-- The squared difference at the sides `2, 2` next to `1` and `5`. -/
private theorem pair_two_five {X : ℝ} (h5 : 5 < X) (h21 : X ≤ 21 / 4) :
    4 * ((X - 1) ^ 2 * (X - 1) * (X ^ 3 - 5 * X ^ 2 + 6 * X - 1) -
        X * (X * (X ^ 2 - 4 * X + 3)) * (X - 2) ^ 2) *
          ((X - 1) * (X ^ 3 - 5 * X ^ 2 + 6 * X - 1)) <
      (X * (X ^ 2 - 4 * X + 3) * (X - 1) - X * (X ^ 3 - 5 * X ^ 2 + 6 * X - 1)) ^ 2 *
        (X - 1) ^ 2 * (X - 2) ^ 2 := by
  obtain ⟨u, rfl⟩ : ∃ u, X = 21 / 4 - u := ⟨21 / 4 - X, by ring⟩
  have hu : 0 ≤ u := by linarith
  have hq : 0 ≤ 1 / 4 - u := by linarith
  nlinarith [pow_nonneg hu 2, pow_nonneg hu 3, pow_nonneg hu 4, pow_nonneg hu 5, pow_nonneg hu 6,
    pow_nonneg hu 7, pow_nonneg hu 8, mul_nonneg hu hq, mul_nonneg (pow_nonneg hu 3) hq,
    mul_nonneg (pow_nonneg hu 5) hq, mul_nonneg (pow_nonneg hu 7) hq]

/-- The minors at the sides `3` and at least `6` next to `1` and `2`. -/
private theorem minor_three_six {X : ℝ} (h5 : 5 < X) (h21 : X ≤ 21 / 4) :
    X * (X ^ 2 - 3 * X + 1) * (X - 1) * (X ^ 3 - 6 * X ^ 2 + 10 * X - 4) +
        (2 / 9 * X + 9 / 8) * ((X ^ 2 - 3 * X + 1) * (X ^ 3 - 6 * X ^ 2 + 10 * X - 4) +
          (X - 1) * (X - 2)) <
      X * (X - 2) * (X ^ 3 - 5 * X ^ 2 + 6 * X - 1) * ((X - 1) * (X - 2)) := by
  obtain ⟨u, rfl⟩ : ∃ u, X = 21 / 4 - u := ⟨21 / 4 - X, by ring⟩
  have hu : 0 ≤ u := by linarith
  have hq : 0 ≤ 1 / 4 - u := by linarith
  nlinarith [pow_nonneg hu 2, pow_nonneg hu 3, pow_nonneg hu 4, pow_nonneg hu 5, pow_nonneg hu 6,
    mul_nonneg hu hq, mul_nonneg (pow_nonneg hu 3) hq, mul_nonneg (pow_nonneg hu 5) hq]

/-- The minors at two sides of at least `4` next to `1` and `2`. -/
private theorem minor_four_four {X : ℝ} (h5 : 5 < X) (h21 : X ≤ 21 / 4) :
    X * (X - 1) * (X ^ 2 - 4 * X + 3) ^ 2 + (2 / 9 * X + 9 / 8) * (X ^ 2 - 4 * X + 3) ^ 2 +
        (X - 1) * (X - 2) <
      (X ^ 2 - 3 * X + 1) ^ 2 * ((X - 1) * (X - 2)) := by
  obtain ⟨u, rfl⟩ : ∃ u, X = 21 / 4 - u := ⟨21 / 4 - X, by ring⟩
  have hu : 0 ≤ u := by linarith
  have hq : 0 ≤ 1 / 4 - u := by linarith
  nlinarith [pow_nonneg hu 2, pow_nonneg hu 3, pow_nonneg hu 4, pow_nonneg hu 5,
    mul_nonneg hu hq, mul_nonneg (pow_nonneg hu 3) hq]

/-- The minors at two sides of at least `3` and `4` next to `1` and at least `3`. -/
private theorem minor_three_four {X : ℝ} (h5 : 5 < X) (h21 : X ≤ 21 / 4) :
    X * (X ^ 2 - 4 * X + 3) + (2 / 9 * X + 9 / 8) * (X - 1) <
      X * (X - 2) * ((X ^ 2 - 3 * X + 1) * (X - 1) - X * (X ^ 2 - 4 * X + 3)) := by
  obtain ⟨u, rfl⟩ : ∃ u, X = 21 / 4 - u := ⟨21 / 4 - X, by ring⟩
  have hu : 0 ≤ u := by linarith
  have hq : 0 ≤ 1 / 4 - u := by linarith
  nlinarith [pow_nonneg hu 2, pow_nonneg hu 3, mul_nonneg hu hq]

/-- The pair at the sides `2, 2` next to `1` and `5`, with the ratios written out. -/
private theorem ratio_two_five {X : ℝ} (h5 : 5 < X) (h21 : X ≤ 21 / 4)
    (A5 : 0 < X ^ 3 - 5 * X ^ 2 + 6 * X - 1) :
    4 * (1 / (X - 2)) ^ 2 * (((X - 1) / (X - 2)) ^ 2 -
        X / (X - 1) * (X * (X ^ 2 - 4 * X + 3) / (X ^ 3 - 5 * X ^ 2 + 6 * X - 1))) <
      (X / (X - 1) - X * (X ^ 2 - 4 * X + 3) / (X ^ 3 - 5 * X ^ 2 + 6 * X - 1)) ^ 2 *
        ((X - 1) / (X - 2)) ^ 2 := by
  have h1 : 0 < X - 1 := by linarith
  have h2 : 0 < X - 2 := by linarith
  have hp := pair_two_five h5 h21
  generalize hA : X ^ 3 - 5 * X ^ 2 + 6 * X - 1 = A at *
  generalize hB : X ^ 2 - 4 * X + 3 = B at *
  rw [← sub_pos] at hp ⊢
  refine (div_pos hp (mul_pos (mul_pos (pow_pos h1 2) (pow_pos A5 2))
    (pow_pos h2 4))).trans_eq ?_
  field_simp
  ring

/-- The minors at `1, 2, 3, 6`, with the ratios written out. -/
private theorem ratio_three_six {X d : ℝ} (h5 : 5 < X) (h21 : X ≤ 21 / 4)
    (hdl : d ≤ 2 / 9 * X + 9 / 8) (A3 : 0 < X ^ 2 - 3 * X + 1)
    (A6 : 0 < X ^ 3 - 6 * X ^ 2 + 10 * X - 4) :
    X / (X - 1) * ((X - 1) / (X - 2)) + d / (X - 1) * (1 / (X - 2)) +
        d / (X ^ 2 - 3 * X + 1) * (1 / (X ^ 3 - 6 * X ^ 2 + 10 * X - 4)) <
      X * (X - 2) / (X ^ 2 - 3 * X + 1) *
        ((X ^ 3 - 5 * X ^ 2 + 6 * X - 1) / (X ^ 3 - 6 * X ^ 2 + 10 * X - 4)) := by
  have h1 : 0 < X - 1 := by linarith
  have h2 : 0 < X - 2 := by linarith
  have h := mul_le_mul_of_nonneg_right hdl (add_nonneg (mul_nonneg A3.le A6.le)
    (mul_nonneg h1.le h2.le))
  have hp := minor_three_six h5 h21
  generalize hA : X ^ 3 - 6 * X ^ 2 + 10 * X - 4 = A at *
  generalize hB : X ^ 2 - 3 * X + 1 = B at *
  generalize hC : X ^ 3 - 5 * X ^ 2 + 6 * X - 1 = C at *
  rw [← sub_pos]
  refine lt_of_lt_of_eq (div_pos (show 0 < X * (X - 2) * C * ((X - 1) * (X - 2)) -
      X * B * (X - 1) * A - d * (B * A + (X - 1) * (X - 2)) by linarith)
    (mul_pos (mul_pos h1 h2) (mul_pos A3 A6))) ?_
  field_simp
  ring

/-- The minors at `1, 2, 4, 4`, with the ratios written out. -/
private theorem ratio_four_four {X d : ℝ} (h5 : 5 < X) (h21 : X ≤ 21 / 4)
    (hdl : d ≤ 2 / 9 * X + 9 / 8) (A5 : 0 < X ^ 2 - 4 * X + 3) :
    X / (X - 1) * ((X - 1) / (X - 2)) + d / (X - 1) * (1 / (X - 2)) +
        1 / (X ^ 2 - 4 * X + 3) * (1 / (X ^ 2 - 4 * X + 3)) <
      (X ^ 2 - 3 * X + 1) / (X ^ 2 - 4 * X + 3) *
        ((X ^ 2 - 3 * X + 1) / (X ^ 2 - 4 * X + 3)) := by
  have h1 : 0 < X - 1 := by linarith
  have h2 : 0 < X - 2 := by linarith
  have h := mul_le_mul_of_nonneg_right hdl (sq_nonneg (X ^ 2 - 4 * X + 3))
  have hp := minor_four_four h5 h21
  generalize hA : X ^ 2 - 4 * X + 3 = A at *
  generalize hB : X ^ 2 - 3 * X + 1 = B at *
  rw [← sub_pos]
  refine lt_of_lt_of_eq (div_pos (show 0 < B ^ 2 * ((X - 1) * (X - 2)) -
      X * (X - 1) * A ^ 2 - d * A ^ 2 - (X - 1) * (X - 2) by linarith)
    (mul_pos (mul_pos h1 h2) (pow_pos A5 2))) ?_
  field_simp
  ring

/-- The minors at `1, 3, 3, 4`, with the ratios written out. -/
private theorem ratio_three_four {X d : ℝ} (h5 : 5 < X) (h21 : X ≤ 21 / 4) (hX : d ^ 2 = X)
    (hdl : d ≤ 2 / 9 * X + 9 / 8) (A3 : 0 < X ^ 2 - 3 * X + 1) (A5 : 0 < X ^ 2 - 4 * X + 3) :
    d / (X - 1) * (d / (X ^ 2 - 3 * X + 1)) +
        d / (X ^ 2 - 3 * X + 1) * (1 / (X ^ 2 - 4 * X + 3)) <
      X * (X - 2) / (X ^ 2 - 3 * X + 1) *
        ((X ^ 2 - 3 * X + 1) / (X ^ 2 - 4 * X + 3) - X / (X - 1)) := by
  have h1 : 0 < X - 1 := by linarith
  have h := mul_le_mul_of_nonneg_right hdl h1.le
  have hp := minor_three_four h5 h21
  generalize hA : X ^ 2 - 4 * X + 3 = A at *
  generalize hB : X ^ 2 - 3 * X + 1 = B at *
  rw [← sub_pos]
  refine lt_of_lt_of_eq (div_pos (show 0 < X * (X - 2) * (B * (X - 1) - X * A) - X * A -
      d * (X - 1) by linarith) (mul_pos h1 (mul_pos A3 A5))) ?_
  field_simp
  linear_combination A * hX

/-- Three sides of two edges and one of three, with the ratios written out. -/
private theorem ratio_two_three {X : ℝ} (h5 : 5 < X) (h21 : X ≤ 21 / 4)
    (A3 : 0 < X ^ 2 - 3 * X + 1) :
    X < 3 * ((X - 1) / (X - 2)) + X * (X - 2) / (X ^ 2 - 3 * X + 1) := by
  have h2 : 0 < X - 2 := by linarith
  rw [← sub_pos]
  refine lt_of_lt_of_eq (div_pos (show 0 < 3 * (X - 1) * (X ^ 2 - 3 * X + 1) +
      X * (X - 2) * (X - 2) - X * (X - 2) * (X ^ 2 - 3 * X + 1) by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h5.le) (sub_nonneg.2 h5.le))
      (sub_nonneg.2 h21), mul_nonneg (sub_nonneg.2 h5.le) (sub_nonneg.2 h21)])
    (mul_pos h2 A3)) ?_
  generalize X ^ 2 - 3 * X + 1 = B at A3 ⊢
  field_simp

/-- The inequality of a pair of equal sides `x` next to `y` and `z`. -/
def PairBound (r s : ℕ → ℝ) (x y z : ℕ) : Prop :=
  r y ≠ r z → (r y - r z) ^ 2 * r x ^ 2 ≤ 4 * s x ^ 2 * (r x ^ 2 - r y * r z)

/-- **The sides.** -/
theorem sides_of_square {d : ℝ} (hd : 2 < d) (h5 : 5 < d ^ 2) (h21 : d ^ 2 ≤ 21 / 4)
    {r s : ℕ → ℝ} (hr : ∀ k, r k = d * cheb d k / cheb d (k + 1))
    (hs : ∀ k, s k = d / cheb d (k + 1)) {a b c m : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcm : c ≤ m) (hsum : r a + r b + r c + r m = d ^ 2)
    (hA : r c * r m ≤ r a * r b + s a * s b + s c * s m)
    (hab' : a = b → PairBound r s a c m) (hbc' : b = c → PairBound r s b a m) :
    (a = 1 ∧ b = 1 ∧ c = m ∧ 2 ≤ m) ∨
      (a, b, c, m) ∈ [(1, 2, 2, 2), (1, 2, 2, 3), (1, 2, 2, 4), (1, 2, 3, 3), (1, 2, 3, 4),
        (1, 2, 3, 5), (1, 3, 3, 3), (2, 2, 2, 2)] := by
  obtain ⟨hpos, hmono'⟩ := strictMono_cheb_ratio hd
  have hmono : StrictMono r := by rwa [funext hr]
  have hd0 : 0 < d := by linarith
  have hdl : d ≤ 2 / 9 * d ^ 2 + 9 / 8 := by nlinarith [sq_nonneg (d - 9 / 4)]
  have hcmono : Monotone fun k => cheb d (k + 1) :=
    monotone_nat_of_le_succ fun k => (cheb_pos_and_le_succ hd.le (k + 1)).2
  have hsle : ∀ {i j : ℕ}, i ≤ j → s j ≤ s i := fun {i j} hij => by
    rw [hs, hs]; exact div_le_div_of_nonneg_left hd0.le (hpos _) (hcmono hij)
  have hs0 : ∀ k, 0 ≤ s k := fun k => by rw [hs]; exact (div_pos hd0 (hpos _)).le
  have hr0 : ∀ k, 0 < r k := fun k => by rw [hr]; exact div_pos (mul_pos hd0 (hpos _)) (hpos _)
  have c2 := cheb_two d
  have c3 : cheb d 3 = d * (d ^ 2 - 2) := by rw [cheb_add_two, c2, cheb_one]; ring
  have c4 : cheb d 4 = (d ^ 2) ^ 2 - 3 * d ^ 2 + 1 := by rw [cheb_add_two, c3, c2]; ring
  have c5 : cheb d 5 = d * ((d ^ 2) ^ 2 - 4 * d ^ 2 + 3) := by rw [cheb_add_two, c4, c3]; ring
  have c6 : cheb d 6 = (d ^ 2) ^ 3 - 5 * (d ^ 2) ^ 2 + 6 * d ^ 2 - 1 := by
    rw [cheb_add_two, c5, c4]; ring
  have c7 : cheb d 7 = d * ((d ^ 2) ^ 3 - 6 * (d ^ 2) ^ 2 + 10 * d ^ 2 - 4) := by
    rw [cheb_add_two, c6, c5]; ring
  have n3 := hpos 3; have n4 := hpos 4; have n5 := hpos 5; have n6 := hpos 6; have n7 := hpos 7
  rw [c3] at n3; rw [c4] at n4; rw [c5] at n5; rw [c6] at n6; rw [c7] at n7
  have A3 := pos_of_mul_pos_right n3 hd0.le
  have A5 := pos_of_mul_pos_right n5 hd0.le
  have A7 := pos_of_mul_pos_right n7 hd0.le
  have A1 : 0 < d ^ 2 - 1 := by linarith
  have e1 : r 1 = d ^ 2 / (d ^ 2 - 1) := by rw [hr, cheb_one, c2, ← sq]
  have e2 : r 2 = (d ^ 2 - 1) / (d ^ 2 - 2) := by rw [hr, c2, c3]; field_simp
  have e3 : r 3 = d ^ 2 * (d ^ 2 - 2) / ((d ^ 2) ^ 2 - 3 * d ^ 2 + 1) := by
    rw [hr, c3, c4, ← mul_assoc, ← sq]
  have e4 : r 4 = ((d ^ 2) ^ 2 - 3 * d ^ 2 + 1) / ((d ^ 2) ^ 2 - 4 * d ^ 2 + 3) := by
    rw [hr, c4, c5]; field_simp
  have e5 : r 5 = d ^ 2 * ((d ^ 2) ^ 2 - 4 * d ^ 2 + 3) /
      ((d ^ 2) ^ 3 - 5 * (d ^ 2) ^ 2 + 6 * d ^ 2 - 1) := by
    rw [hr, c5, c6, ← mul_assoc, ← sq]
  have e6 : r 6 = ((d ^ 2) ^ 3 - 5 * (d ^ 2) ^ 2 + 6 * d ^ 2 - 1) /
      ((d ^ 2) ^ 3 - 6 * (d ^ 2) ^ 2 + 10 * d ^ 2 - 4) := by
    rw [hr, c6, c7]; field_simp
  have f1 : s 1 = d / (d ^ 2 - 1) := by rw [hs, c2]
  have f2 : s 2 = 1 / (d ^ 2 - 2) := by rw [hs, c3]; field_simp
  have f3 : s 3 = d / ((d ^ 2) ^ 2 - 3 * d ^ 2 + 1) := by rw [hs, c4]
  have f4 : s 4 = 1 / ((d ^ 2) ^ 2 - 4 * d ^ 2 + 3) := by rw [hs, c5]; field_simp
  have f6 : s 6 = 1 / ((d ^ 2) ^ 3 - 6 * (d ^ 2) ^ 2 + 10 * d ^ 2 - 4) := by
    rw [hs, c7]; field_simp
  -- two sides of equal length next to two others
  have hpair : ∀ {x y z : ℕ}, PairBound r s x y z → r y ≠ r z → r y * r z < r x ^ 2 :=
    fun {x y z} h hne => by
      by_contra hle
      have h' := h hne
      have h1 : 0 < (r y - r z) ^ 2 * r x ^ 2 := by
        have := sub_ne_zero.2 hne
        have := hr0 x
        positivity
      linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
        (sq_nonneg (s x))) (sub_nonpos.2 (not_lt.1 hle))]
  rcases (show a = 1 ∨ 2 ≤ a by omega) with rfl | ha2
  · rcases (show b = 1 ∨ b = 2 ∨ 3 ≤ b by omega) with rfl | rfl | hb
    · -- two sides of one edge
      left
      have hcm' : c = m := hmono.injective <| by
        by_contra hne
        have hc1 := hmono.monotone hbc
        have hm1 := hmono.monotone (le_trans hbc hcm)
        linarith [hpair (hab' rfl) hne, mul_le_mul hc1 hm1 (hr0 1).le (hr0 c).le, sq (r 1)]
      subst hcm'
      refine ⟨rfl, rfl, rfl, ?_⟩
      by_contra hc2
      obtain rfl : c = 1 := by omega
      rw [e1] at hsum
      field_simp at hsum
      nlinarith
    · rcases (show c = 2 ∨ c = 3 ∨ 4 ≤ c by omega) with rfl | rfl | hc
      · rcases (show m = 2 ∨ m = 3 ∨ m = 4 ∨ 5 ≤ m by omega) with rfl | rfl | rfl | hm <;>
          try simp
        have hm5 := hmono.monotone hm
        have h15 : r 1 < r 5 := hmono (by norm_num)
        have h := hbc' rfl (by linarith)
        have key : 4 * s 2 ^ 2 * (r 2 ^ 2 - r 1 * r 5) < (r 1 - r 5) ^ 2 * r 2 ^ 2 := by
          rw [e1, e2, e5, f2]
          exact ratio_two_five h5 h21 (by linarith)
        have h2 : (r 1 - r 5) ^ 2 ≤ (r 1 - r m) ^ 2 := by
          linarith [pow_le_pow_left₀ (sub_nonneg.2 h15.le) (sub_le_sub_right hm5 (r 1)) 2]
        linarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (r 2)),
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm5 (hr0 1).le)
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg (s 2)))]
      · rcases (show m = 3 ∨ m = 4 ∨ m = 5 ∨ 6 ≤ m by omega) with rfl | rfl | rfl | hm <;>
          try simp
        have key : r 1 * r 2 + s 1 * s 2 + s 3 * s 6 < r 3 * r 6 := by
          rw [e1, e2, e3, e6, f1, f2, f3, f6]
          exact ratio_three_six h5 h21 hdl n4 A7
        linarith [mul_le_mul_of_nonneg_left (hmono.monotone hm) (hr0 3).le,
          mul_le_mul_of_nonneg_left (hsle hm) (hs0 3)]
      · exfalso
        have key : r 1 * r 2 + s 1 * s 2 + s 4 * s 4 < r 4 * r 4 := by
          rw [e1, e2, e4, f1, f2, f4]
          exact ratio_four_four h5 h21 hdl A5
        linarith [mul_le_mul (hmono.monotone hc) (hmono.monotone (le_trans hc hcm)) (hr0 4).le
          (hr0 c).le, mul_le_mul (hsle hc) (hsle (le_trans hc hcm)) (hs0 m) (hs0 4)]
    · rcases (show m = 3 ∨ 4 ≤ m by omega) with rfl | hm
      · obtain ⟨rfl, rfl⟩ : b = 3 ∧ c = 3 := by omega
        simp
      exfalso
      have key : s 1 * s 3 + s 3 * s 4 < r 3 * (r 4 - r 1) := by
        rw [e1, e3, e4, f1, f3, f4]
        exact ratio_three_four h5 h21 rfl hdl n4 A5
      have h14 : r 1 ≤ r 4 := hmono.monotone (by norm_num)
      have hc3 := le_trans hb hbc
      linarith [mul_le_mul (hmono.monotone hc3) (sub_le_sub_right (hmono.monotone hm) (r 1))
          (sub_nonneg.2 h14) (hr0 c).le,
        mul_le_mul_of_nonneg_left (hmono.monotone hbc) (hr0 1).le,
        mul_le_mul_of_nonneg_left (hsle hb) (hs0 1),
        mul_le_mul (hsle hc3) (hsle hm) (hs0 m) (hs0 3)]
  · -- all sides of two edges or more
    rcases (show m = 2 ∨ 3 ≤ m by omega) with rfl | hm
    · obtain ⟨rfl, rfl, rfl⟩ : a = 2 ∧ b = 2 ∧ c = 2 := by omega
      simp
    exfalso
    have key : d ^ 2 < 3 * r 2 + r 3 := by
      rw [e2, e3]
      exact ratio_two_three h5 h21 n4
    linarith [hmono.monotone ha2, hmono.monotone (le_trans ha2 hab),
      hmono.monotone (le_trans ha2 (le_trans hab hbc)), hmono.monotone hm]

end FarTopology.Subf
