import Mathlib.Algebra.BigOperators.Field
import Mathlib.NumberTheory.Niven
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# When the sum of the squared quantum integers is an integer

The numbers `sin ((j + 1) π / ℓ) / sin (π / ℓ)`, `j < ℓ - 1`, are the Frobenius–Perron dimensions
of a category with the fusion rules of quantum `sl₂` at level `ℓ - 2`. The sum of their squares
is `ℓ / (1 - cos (2 π / ℓ))`, an integer only for `ℓ` equal to `2`, `3`, `4` or `6`. They are the
only positive solution of the fusion recursion that vanishes at `ℓ - 1`.
-/

open Real Finset

namespace Canon

/-- The cosines of the multiples of a full turn divided into `ℓ ≥ 2` parts add up to zero. -/
theorem sum_cos_two_pi_mul_div_eq_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∑ k ∈ range ℓ, cos (2 * π * k / ℓ) = 0 := by
  have h := (Complex.isPrimitiveRoot_exp ℓ (by omega)).geom_sum_eq_zero (by omega)
  have h' := congrArg Complex.re h
  rw [Complex.re_sum, Complex.zero_re] at h'
  rw [← h']
  refine sum_congr rfl fun k _ => ?_
  rw [← Complex.exp_nat_mul, show (k : ℂ) * (2 * π * Complex.I / ℓ) =
    ((2 * π * k / ℓ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]

/-- The squares of the quantum integers at level `ℓ - 2` add up to `ℓ / (1 - cos (2 π / ℓ))`. -/
theorem sum_sq_quantumInteger {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∑ j ∈ range (ℓ - 1), (sin ((j + 1) * π / ℓ) / sin (π / ℓ)) ^ 2 =
      ℓ / (1 - cos (2 * π / ℓ)) := by
  have h : ∑ j ∈ range (ℓ - 1), sin ((j + 1) * π / ℓ) ^ 2 = (ℓ : ℝ) / 2 := by
    calc ∑ j ∈ range (ℓ - 1), sin ((j + 1) * π / ℓ) ^ 2
        = ∑ k ∈ range ℓ, sin (k * π / ℓ) ^ 2 := by
          conv_rhs => rw [show ℓ = ℓ - 1 + 1 by omega, sum_range_succ']
          simp [show ℓ - 1 + 1 = ℓ by omega]
      _ = ∑ k ∈ range ℓ, ((1 : ℝ) / 2 - cos (2 * π * k / ℓ) / 2) := by
          refine sum_congr rfl fun k _ => ?_
          rw [sin_sq_eq_half_sub, show 2 * ((k : ℝ) * π / ℓ) = 2 * π * k / ℓ by ring]
      _ = (ℓ : ℝ) / 2 := by
          rw [sum_sub_distrib, ← sum_div (range ℓ) (fun k : ℕ => cos (2 * π * k / ℓ)) 2,
            sum_cos_two_pi_mul_div_eq_zero hℓ]
          simp [div_eq_mul_inv]
  simp only [div_pow]
  rw [← sum_div, h, sin_sq_eq_half_sub, show 2 * (π / (ℓ : ℝ)) = 2 * π / ℓ by ring]
  field_simp

/-- The squares of the quantum integers at level `ℓ - 2` add up to an integer exactly for `ℓ`
equal to `2`, `3`, `4` or `6`. -/
theorem exists_int_sum_sq_quantumInteger_iff {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (∃ m : ℤ, ∑ j ∈ range (ℓ - 1), (sin ((j + 1) * π / ℓ) / sin (π / ℓ)) ^ 2 = m) ↔
      ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 4 ∨ ℓ = 6 := by
  rw [sum_sq_quantumInteger hℓ]
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  constructor
  · rintro ⟨m, hm⟩
    set c := cos (2 * π / ℓ) with hc
    have hle : 2 * π / ℓ ≤ π := by
      rw [div_le_iff₀ hℓ0]
      nlinarith [mul_le_mul_of_nonneg_left (by exact_mod_cast hℓ : (2 : ℝ) ≤ ℓ) pi_pos.le]
    have hpos : 0 < 1 - c := by
      have := cos_lt_cos_of_nonneg_of_le_pi le_rfl hle (by positivity)
      rw [cos_zero] at this
      linarith
    have hrat : ∃ q : ℚ, c = q := by
      have hm0 : (m : ℝ) ≠ 0 := by
        rw [← hm]
        positivity
      refine ⟨1 - (ℓ : ℚ) / m, ?_⟩
      rw [div_eq_iff hpos.ne'] at hm
      push_cast
      rw [hm]
      field_simp
      ring
    have hang := niven_angle_eq ⟨2 / ℓ, by push_cast; ring⟩ hrat ⟨by positivity, hle⟩
    have hπ := pi_ne_zero
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hang
    rcases hang with h | h | h | h | h
    · exact absurd h (by positivity)
    · field_simp at h
      exact Or.inr (Or.inr (Or.inr (by exact_mod_cast (by linarith : (ℓ : ℝ) = 6))))
    · field_simp at h
      exact Or.inr (Or.inr (Or.inl (by exact_mod_cast (by linarith : (ℓ : ℝ) = 4))))
    · field_simp at h
      exact Or.inr (Or.inl (by exact_mod_cast (by linarith : (ℓ : ℝ) = 3)))
    · field_simp at h
      exact Or.inl (by exact_mod_cast (by linarith : (ℓ : ℝ) = 2))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, by simp; norm_num⟩
    · refine ⟨2, ?_⟩
      rw [show (2 : ℝ) * π / (3 : ℕ) = π - π / 3 by push_cast; ring, cos_pi_sub, cos_pi_div_three]
      norm_num
    · refine ⟨4, ?_⟩
      rw [show (2 : ℝ) * π / (4 : ℕ) = π / 2 by push_cast; ring, cos_pi_div_two]
      norm_num
    · refine ⟨12, ?_⟩
      rw [show (2 : ℝ) * π / (6 : ℕ) = π / 3 by push_cast; ring, cos_pi_div_three]
      norm_num

/-- The second quantum integer is `√2` at `ℓ = 4` and `√3` at `ℓ = 6`. -/
theorem quantumInteger_two_at_four_six :
    sin (2 * π / 4) / sin (π / 4) = √2 ∧ sin (2 * π / 6) / sin (π / 6) = √3 := by
  refine ⟨?_, ?_⟩
  · rw [show 2 * π / 4 = π / 2 by ring, sin_pi_div_two, sin_pi_div_four]
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  · rw [show 2 * π / 6 = π / 3 by ring, sin_pi_div_three, sin_pi_div_six]
    field_simp

/-- A sequence obeying the fusion recursion of quantum `sl₂` at level `ℓ - 2`, positive up to
`ℓ - 2` and vanishing at `ℓ - 1`, consists of the quantum integers at that level. -/
theorem eq_quantumInteger_of_recursion {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {d : ℕ → ℝ} (h0 : d 0 = 1)
    (hrec : ∀ j, j + 2 ≤ ℓ - 1 → d (j + 2) = d 1 * d (j + 1) - d j)
    (hpos : ∀ j, j + 2 ≤ ℓ → 0 < d j) (hend : d (ℓ - 1) = 0) :
    ∀ j, j + 1 ≤ ℓ → d j = sin ((j + 1) * π / ℓ) / sin (π / ℓ) := by
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  have hd1 : 0 ≤ d 1 := by
    rcases eq_or_lt_of_le hℓ with h | h
    · rw [show (1 : ℕ) = ℓ - 1 by omega, hend]
    · exact (hpos 1 (by omega)).le
  have hlt : d 1 < 2 := by
    by_contra hge
    rw [not_lt] at hge
    have hmono : ∀ j, j + 2 ≤ ℓ → d j ≤ d (j + 1) := by
      intro j hj
      induction j with
      | zero => rw [h0]; linarith
      | succ j ih =>
        have h := ih (by omega)
        rw [hrec j (by omega)]
        nlinarith [hpos (j + 1) hj]
    have h := hmono (ℓ - 2) (by omega)
    rw [show ℓ - 2 + 1 = ℓ - 1 by omega, hend] at h
    linarith [hpos (ℓ - 2) (by omega)]
  set θ := arccos (d 1 / 2) with hθ
  have hcos : 2 * cos θ = d 1 := by
    rw [hθ, cos_arccos (by linarith) (by linarith)]
    ring
  have hθ0 : 0 < θ := arccos_pos.2 (by linarith)
  have hθπ : θ < π := lt_of_le_of_lt (arccos_le_pi_div_two.2 (by linarith)) (by linarith [pi_pos])
  have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hform : ∀ j, j + 1 ≤ ℓ → d j * sin θ = sin ((j + 1 : ℕ) * θ) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      match j with
      | 0 => simp [h0]
      | 1 =>
        rw [← hcos, show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num, sin_two_mul]
        ring
      | i + 2 =>
        have h₁ := ih (i + 1) (by omega) (by omega)
        have h₂ := ih i (by omega) (by omega)
        rw [hrec i (by omega), sub_mul, mul_assoc, h₁, h₂, ← hcos]
        push_cast
        rw [show ((i : ℝ) + 2 + 1) * θ = ((i : ℝ) + 2) * θ + θ by ring,
          show ((i : ℝ) + 1 + 1) * θ = ((i : ℝ) + 2) * θ by ring,
          show ((i : ℝ) + 1) * θ = ((i : ℝ) + 2) * θ - θ by ring, sin_sub, sin_add]
        ring
  have hl : sin (ℓ * θ) = 0 := by
    have h := hform (ℓ - 1) (by omega)
    rw [hend, zero_mul, show ℓ - 1 + 1 = ℓ by omega] at h
    exact h.symm
  obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 hl
  have hn0 : (0 : ℝ) < n := pos_of_mul_pos_left (hn ▸ mul_pos hℓ0 hθ0) pi_pos.le
  have hnl : (n : ℝ) < ℓ :=
    lt_of_mul_lt_mul_right (hn ▸ mul_lt_mul_of_pos_left hθπ hℓ0) pi_pos.le
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt (by exact_mod_cast hn0 : (0 : ℤ) < n))
  have hm0 : 0 < m := by exact_mod_cast hn0
  have hml : m < ℓ := by exact_mod_cast hnl
  rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | hm
  · have : θ = π / ℓ := by
      rw [eq_div_iff hℓ0.ne', mul_comm, ← hn]
      simp
    intro j hj
    rw [eq_div_iff (this ▸ hsin).ne', ← this, hform j hj, this]
    push_cast
    congr 1
    ring
  · exfalso
    have hdiv := Nat.div_add_mod (ℓ - 1) m
    have hmod := Nat.mod_lt (ℓ - 1) hm0
    set q := (ℓ - 1) / m
    have hq : q + 2 ≤ ℓ := by
      rcases Nat.eq_zero_or_pos q with h | h
      · omega
      · have := Nat.mul_le_mul_right q hm
        omega
    have hge : ℓ ≤ m * (q + 1) := by
      rw [Nat.mul_add, mul_one]
      omega
    have hle : m * (q + 1) < 2 * ℓ := by
      rw [Nat.mul_add, mul_one]
      omega
    have h := hform q (by omega)
    have hnpos : sin ((q + 1 : ℕ) * θ) ≤ 0 := by
      have hge' : (ℓ : ℝ) ≤ m * (q + 1 : ℕ) := by exact_mod_cast hge
      have hle' : (m * (q + 1 : ℕ) : ℝ) ≤ 2 * ℓ := by exact_mod_cast hle.le
      have hn' : (m : ℝ) * π = ℓ * θ := by simpa using hn
      rw [← neg_nonneg, ← sin_sub_pi ((q + 1 : ℕ) * θ)]
      refine sin_nonneg_of_nonneg_of_le_pi ?_ ?_
      · nlinarith [mul_le_mul_of_nonneg_right hge' hθ0.le, hn', pi_pos, hℓ0]
      · nlinarith [mul_le_mul_of_nonneg_right hle' hθ0.le, hn', pi_pos, hℓ0]
    nlinarith [hpos q hq, hsin]

end Canon
