/-
The squares of the turns of the values of a character of a finite group.
-/
import Canon.Lemmas.Walker.CorrectionSum.Turn

/-!
# Squares of turns over a finite group

For a homomorphism from a finite group to the circle this file adds up the squares of the turns of
its values and of the opposite points.

## Main results

* `ComparisonTheorems.Walker.sum_turn_neg_sq`, `ComparisonTheorems.Walker.sum_turn_sq_of_mem`,
  `ComparisonTheorems.Walker.sum_turn_sq_of_forall_ne`
-/

open Real Finset

noncomputable section

namespace ComparisonTheorems.Walker

section FiniteGroup

variable {C : Type*} [Group C] [Fintype C] (θ : C →* Circle)

/-- A root of unity of order dividing `n` is one of the `n` points `exp (2πi k / n)`. -/
theorem exists_eq_exp_of_pow_eq_one {n : ℕ} (hn : 0 < n) {z : Circle} (hz : z ^ n = 1) :
    ∃ k < n, Circle.exp (2 * π * (k / n)) = z := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← exp_turn z, ← Circle.exp_natCast_mul, Circle.exp_eq_one] at hz
  obtain ⟨m, hm⟩ := hz
  have hm' : (n : ℝ) * turn z = m := mul_left_cancel₀ two_pi_pos.ne' (by linarith)
  refine ⟨(m % n).toNat, by have := Int.emod_lt_of_pos m (Int.natCast_pos.2 hn); omega, ?_⟩
  rw [← exp_turn z, Circle.exp_eq_exp]
  refine ⟨-(m / n), ?_⟩
  have h0 : (((m % n).toNat : ℤ) : ℝ) = ((m % n : ℤ) : ℝ) := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hn.ne'))]
  have h1 : ((m % n : ℤ) : ℝ) = m - n * ((m / n : ℤ) : ℝ) := by
    rw [Int.emod_def]; push_cast; ring
  rw [Int.cast_natCast] at h0
  rw [h0, h1, ← hm']
  push_cast
  field_simp
  ring

omit [Fintype C] in
/-- A homomorphism from a finite group has a positive number of values. -/
theorem card_range_pos [Finite C] : 0 < Nat.card θ.range :=
  have : Finite θ.range := Set.finite_range θ
  Nat.card_pos

/-- The values of a homomorphism from a finite group to the circle are the `n`th roots of unity, all
equally often. -/
theorem sum_comp_circleHom (f : Circle → ℝ) :
    ∑ ψ, f (θ ψ) = (Fintype.card C : ℝ) / Nat.card θ.range *
      ∑ k ∈ range (Nat.card θ.range), f (Circle.exp (2 * π * (k / Nat.card θ.range))) := by
  classical
  set n := Nat.card θ.range
  have hn : 0 < n := card_range_pos θ
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set ζ : ℕ → Circle := fun k => Circle.exp (2 * π * (k / n))
  have hζ : Set.InjOn ζ (range n) := fun k hk l hl h => by
    have hmem : ∀ k ∈ (range n : Set ℕ), 2 * π * ((k : ℝ) / n) ∈ Set.Ico 0 (2 * π) := fun k hk => by
      have hk' : (k : ℝ) < n := by exact_mod_cast Finset.mem_range.1 (Finset.mem_coe.1 hk)
      exact ⟨by positivity, mul_lt_of_lt_one_right two_pi_pos
        ((div_lt_one (by positivity)).2 hk')⟩
    have h := mul_left_cancel₀ two_pi_pos.ne'
      (Circle.exp_injOn_Ico (by simp) (hmem k hk) (hmem l hl) h)
    exact_mod_cast (div_left_inj' hn').1 h
  have hsub : univ.image θ ⊆ (range n).image ζ := fun z hz => by
    obtain ⟨ψ, -, rfl⟩ := Finset.mem_image.1 hz
    have h : θ ψ ^ n = 1 :=
      congrArg Subtype.val (pow_card_eq_one' (x := (⟨θ ψ, ψ, rfl⟩ : θ.range)))
    obtain ⟨k, hk, h⟩ := exists_eq_exp_of_pow_eq_one hn h
    exact Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, h⟩
  have hcard : #(univ.image θ) = n := by
    rw [← Set.ncard_coe_finset, coe_image, coe_univ, Set.image_univ, ← MonoidHom.coe_range]
    rfl
  have himage : univ.image θ = (range n).image ζ :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injOn hζ, Finset.card_range, hcard])
  have hfib : ∀ z ∈ univ.image θ, (#{ψ | θ ψ = z} : ℝ) = Fintype.card C / n := fun z hz => by
    have hr : ∀ w ∈ univ.image θ, w ∈ Set.range θ := fun w hw => by simpa using hw
    have h : Fintype.card C = n * #{ψ | θ ψ = z} := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_image θ univ,
        Finset.sum_congr rfl fun w hw =>
          MonoidHom.card_fiber_eq_of_mem_range θ (hr w hw) (hr z hz),
        Finset.sum_const, hcard, smul_eq_mul]
    rw [h, Nat.cast_mul, mul_div_cancel_left₀ _ hn']
  rw [Finset.sum_comp f θ, Finset.sum_congr rfl fun z hz => by
    rw [nsmul_eq_mul, hfib z hz], ← Finset.mul_sum, himage, Finset.sum_image hζ]

/-- The sum of the squares of an arithmetic progression. -/
theorem sum_range_sub_mul_sq (a b : ℝ) (n : ℕ) :
    ∑ k ∈ range n, (a - b * k) ^ 2 =
      n * a ^ 2 - a * b * (n * (n - 1)) + b ^ 2 * (n * (n - 1) * (2 * n - 1)) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- The sum of the squares of the turns of the points opposite to the values of a homomorphism from
a finite group to the circle with `n` values. -/
theorem sum_turn_neg_sq :
    ∑ ψ, turn (-θ ψ) ^ 2 = Fintype.card C * (1 + 2 / (Nat.card θ.range : ℝ) ^ 2) / 12 := by
  have hn : (Nat.card θ.range : ℝ) ≠ 0 := by exact_mod_cast (card_range_pos θ).ne'
  have h := sum_comp_circleHom θ fun z => turn (-z⁻¹) ^ 2
  simp only [← inv_neg, turn_inv_sq] at h
  rw [h]
  set n := Nat.card θ.range
  rw [Finset.sum_congr rfl (g := fun k : ℕ => (1 / 2 - 1 / (n : ℝ) * k) ^ 2) fun k hk => ?_,
    sum_range_sub_mul_sq]
  · field_simp
    ring
  · have hk : (k : ℝ) < n := by exact_mod_cast Finset.mem_range.1 hk
    have hk' : (k : ℝ) / n < 1 := (div_lt_one (by positivity)).2 hk
    have hk0 : 0 ≤ (k : ℝ) / n := by positivity
    rw [← turn_inv_sq, inv_neg, ← neg_one_mul, ← exp_pi, ← Circle.exp_neg, ← Circle.exp_add,
      show π + -(2 * π * (k / n)) = 2 * π * (1 / 2 - 1 / n * k) by ring, turn_exp] <;>
    · rw [one_div_mul_eq_div]
      linarith

/-- The sum of the squares of the turns of the values of a homomorphism from a finite group to the
circle, one of them `-1`. -/
theorem sum_turn_sq_of_mem {ψ₀ : C} (h : θ ψ₀ = -1) :
    ∑ ψ, turn (θ ψ) ^ 2 = Fintype.card C * (1 + 2 / (Nat.card θ.range : ℝ) ^ 2) / 12 := by
  rw [← sum_turn_neg_sq, ← Equiv.sum_comp (Equiv.mulLeft ψ₀)]
  simp [h]

/-- The sum of the squares of the turns of the values of a homomorphism from a finite group to the
circle, none of them `-1`. -/
theorem sum_turn_sq_of_forall_ne (h : ∀ ψ, θ ψ ≠ -1) :
    ∑ ψ, turn (θ ψ) ^ 2 = Fintype.card C * (1 - 1 / (Nat.card θ.range : ℝ) ^ 2) / 12 := by
  set n := Nat.card θ.range with hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (card_range_pos θ).ne'
  have hodd : Odd n := by
    have : Finite θ.range := Set.finite_range θ
    by_contra he
    obtain ⟨⟨_, ψ, rfl⟩, hψ⟩ := exists_prime_orderOf_dvd_card' 2
      (Nat.not_odd_iff_even.1 he).two_dvd
    rw [orderOf_eq_prime_iff] at hψ
    refine h ψ ?_
    have h1 : θ ψ ^ 2 = 1 := congrArg Subtype.val hψ.1
    have h2 : θ ψ ≠ 1 := fun h => hψ.2 (Subtype.ext h)
    ext
    have h3 : (θ ψ : ℂ) ^ 2 = 1 ^ 2 := by simpa using congrArg Subtype.val h1
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ h3 with h | h
    · exact absurd (Circle.ext (by simpa using h)) h2
    · simpa using h
  obtain ⟨m, hm⟩ := hodd
  have hn' : (n : ℝ) = 2 * m + 1 := by exact_mod_cast hm
  have hn1 : (n : ℝ) > 0 := by positivity
  have e := sum_comp_circleHom θ fun z => turn z ^ 2
  rw [e, ← hn, show range n = range (m + 1 + m) by rw [hm]; congr 1; ring, Finset.sum_range_add,
    Finset.sum_congr rfl (g := fun k : ℕ => (0 - 1 / (n : ℝ) * k) ^ 2) fun k hk => ?_,
    sum_range_sub_mul_sq,
    Finset.sum_congr rfl (g := fun k : ℕ => (m / n - 1 / (n : ℝ) * k) ^ 2) fun k hk => ?_,
    sum_range_sub_mul_sq]
  · rw [hn']
    push_cast
    field_simp
    ring
  · have hk : (k : ℝ) + 1 ≤ m := by exact_mod_cast Finset.mem_range.1 hk
    have h1 : (m / n - 1 / (n : ℝ) * k) = (m - k) / n := by ring
    have h2 : (m - k : ℝ) / n < 1 / 2 := by
      rw [div_lt_iff₀ hn1]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have h3 : 0 < (m - k : ℝ) / n := div_pos (by linarith) hn1
    rw [h1, ← neg_sq ((m - k : ℝ) / n), ← turn_exp (x := -((m - k : ℝ) / n)) (by linarith)
      (by linarith), ← Circle.exp_sub_two_pi]
    congr 3
    rw [hn']
    push_cast
    field_simp
    ring
  · have hk : (k : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have h2 : (k : ℝ) / n < 1 / 2 := by rw [div_lt_iff₀ hn1]; linarith
    have h3 : 0 ≤ (k : ℝ) / n := by positivity
    rw [turn_exp (by linarith) h2.le]
    ring

end FiniteGroup

end ComparisonTheorems.Walker

end
