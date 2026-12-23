import Canon.Lemmas.SmallIndexSubfactors.Obstructions.WeedCBelowFive

/-!
# Bounds at the branch square between index five and `21 / 4`

For `5 < d ^ 2 ≤ 21 / 4` consecutive weights of a chain from depth three on have quotient in
`[8 / 5, 173 / 100]`. With bounds on the weights of two branches, in the unit of the end of the
chain, this decides on which side the inequality of the square at a triple point fails.

## Main results

* `FarTopology.Subf.exists_chain_ratio`: the bounds along the chain.
* `FarTopology.Subf.square_lt_of_bounds`: the failure, from bounds on the branches.
* `FarTopology.Subf.square_lt_of_lower_bounds`: the failure, from lower bounds alone, which may
  depend on the modulus and the quotient.
* `FarTopology.Subf.false_of_square_lt`: the contradiction with the inequality of the square.
-/

namespace FarTopology.Subf

open GapArithmetic SmallIndexSubfactors

/-- `√5 < d ≤ √21 / 2` in decimals. -/
theorem modulus_bounds {d : ℝ} (hd : 0 < d) (h5 : 5 < d ^ 2) (h21 : d ^ 2 ≤ 21 / 4) :
    2236 / 1000 ≤ d ∧ d ≤ 2292 / 1000 :=
  ⟨by nlinarith, by nlinarith⟩

/-- From depth three on the weights of a chain grow by a factor in `[8 / 5, 173 / 100]`, and are
at least `67 / 10`, when `5 < d ^ 2 ≤ 21 / 4`. -/
theorem exists_chain_ratio {d : ℝ} (hd : 0 < d) (h5 : 5 < d ^ 2) (h21 : d ^ 2 ≤ 21 / 4) (k : ℕ) :
    ∃ r : ℝ, cheb d (k + 4) = r * cheb d (k + 3) ∧ 8 / 5 ≤ r ∧ r ≤ 173 / 100 ∧
      67 / 10 ≤ cheb d (k + 3) := by
  obtain ⟨hd1, hd2⟩ := modulus_bounds hd h5 h21
  induction k with
  | zero =>
    have e3 : cheb d 3 = d * (d ^ 2 - 2) := by rw [cheb_add_two, cheb_two, cheb_one]; ring
    have e4 : cheb d 4 = d ^ 4 - 3 * d ^ 2 + 1 := by rw [cheb_add_two, e3, cheb_two]; ring
    have h3 : 67 / 10 ≤ cheb d 3 := by rw [e3]; nlinarith
    have hne : cheb d 3 ≠ 0 := by linarith
    refine ⟨cheb d 4 / cheb d 3, (div_mul_cancel₀ _ hne).symm, ?_, ?_, h3⟩
    · rw [le_div_iff₀ (by linarith), e3, e4]
      nlinarith [mul_nonneg (sub_nonneg.2 hd1) (sub_nonneg.2 h5.le)]
    · rw [div_le_iff₀ (by linarith), e3, e4]
      nlinarith [mul_nonneg (sub_nonneg.2 hd2) (sub_nonneg.2 h5.le), mul_pos hd hd]
  | succ k ih =>
    obtain ⟨r, hr, hr1, hr2, hv⟩ := ih
    have hv0 : 0 < cheb d (k + 3) := by linarith
    have hne : cheb d (k + 4) ≠ 0 := (cheb_pos_and_le_succ (by linarith) (k + 4)).1.ne'
    refine ⟨cheb d (k + 5) / cheb d (k + 4), (div_mul_cancel₀ _ hne).symm, ?_, ?_, ?_⟩
    · rw [cheb_add_two, hr, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hd1 (show (0 : ℝ) ≤ r by linarith)]
    · rw [cheb_add_two, hr, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hd2 (show (0 : ℝ) ≤ r by linarith)]
    · exact hv.trans (cheb_pos_and_le_succ (by linarith) (k + 3)).2

/-- With the branches `β v`, `γ v` in given intervals the square fails on the lower side, as
soon as it fails at the two ends of the interval of the chain quotient. -/
theorem square_lt_of_bounds {d v r β γ bl bh cl ch : ℝ} (hd : d ≤ 2292 / 1000)
    (hv : 67 / 10 ≤ v) (hr1 : 8 / 5 ≤ r) (hr2 : r ≤ 173 / 100) (hbl : 0 < bl) (hcl : 0 < cl)
    (hb1 : bl ≤ β) (hb2 : β ≤ bh) (hc1 : cl ≤ γ) (hc2 : γ ≤ ch)
    (hlow : 2 * (bh * ch) <
      67 / 10 * (bl * cl * (16 / 5 - 2292 / 1000) - 8 / 5 + bl + cl))
    (hhigh : 2 * (bh * ch) <
      67 / 10 * (bl * cl * (346 / 100 - 2292 / 1000) - 173 / 100 + bl + cl)) :
    2 * (β * v * (γ * v)) <
      β * v * (γ * v) * (r * v - (d * v - r * v)) - v ^ 2 * (r * v - β * v - γ * v) := by
  have hvp : 0 < v := by linarith
  have hlin : bl * cl * (2 * r - 2292 / 1000) - r + bl + cl ≤ β * γ * (2 * r - d) - r + β + γ := by
    have h1 : bl * cl ≤ β * γ := mul_le_mul hb1 hc1 hcl.le (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (show (0 : ℝ) ≤ 2 * r - d by linarith),
      mul_nonneg (mul_pos hbl hcl).le (show (0 : ℝ) ≤ 2292 / 1000 - d by linarith)]
  have hT : β * γ ≤ bh * ch := mul_le_mul hb2 hc2 (by linarith) (by linarith)
  have hK : 2 * (bh * ch) < 67 / 10 * (bl * cl * (2 * r - 2292 / 1000) - r + bl + cl) := by
    rcases le_total 1 (2 * (bl * cl)) with h | h
    · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hr1)]
    · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hr2)]
  have hKv : 2 * (β * γ) < v * (β * γ * (2 * r - d) - r + β + γ) := by
    have hpos : 0 ≤ β * γ * (2 * r - d) - r + β + γ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hv hpos]
  nlinarith [mul_lt_mul_of_pos_left hKv (pow_pos hvp 2)]

/-- The square fails on the lower side as soon as it does so for lower bounds of the branches
`β v`, `γ v`. -/
theorem square_lt_of_lower_bounds {d v r β γ bl cl : ℝ} (hd : d ≤ 2292 / 1000)
    (hv : 67 / 10 ≤ v) (hr : 8 / 5 ≤ r) (hbl : 0 < bl) (hcl : 0 < cl) (hb : bl ≤ β)
    (hc : cl ≤ γ)
    (hlow : 0 < bl * cl * (67 / 10 * (2 * r - d) - 2) + 67 / 10 * (bl + cl - r)) :
    2 * (β * v * (γ * v)) <
      β * v * (γ * v) * (r * v - (d * v - r * v)) - v ^ 2 * (r * v - β * v - γ * v) := by
  have hvp : 0 < v := by linarith
  have h1 : bl * cl ≤ β * γ := mul_le_mul hb hc hcl.le (by linarith)
  have h2 : 0 < β * γ * (67 / 10 * (2 * r - d) - 2) + 67 / 10 * (β + γ - r) := by
    nlinarith [mul_nonneg (sub_nonneg.2 h1)
      (show (0 : ℝ) ≤ 67 / 10 * (2 * r - d) - 2 by linarith)]
  have hpos : 0 ≤ β * γ * (2 * r - d) - r + β + γ := by nlinarith
  have hKv : 2 * (β * γ) < v * (β * γ * (2 * r - d) - r + β + γ) := by
    nlinarith [mul_le_mul_of_nonneg_right hv hpos]
  nlinarith [mul_lt_mul_of_pos_left hKv (pow_pos hvp 2)]

/-- The square inequality and its strict failure contradict one another. -/
theorem false_of_square_lt {v s u b b' : ℝ} (hb : 0 < b) (hb' : 0 < b')
    (hsq : (v ^ 2 * (s - b - b') - b * b' * (s - u)) ^ 2 ≤ (2 * (b * b')) ^ 2)
    (hlt : 2 * (b * b') < b * b' * (s - u) - v ^ 2 * (s - b - b')) : False := by
  have := mul_pos hb hb'
  nlinarith

end FarTopology.Subf
