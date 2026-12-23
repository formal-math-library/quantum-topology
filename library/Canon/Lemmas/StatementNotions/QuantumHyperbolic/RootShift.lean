/-
Other determinations of the roots in a symmetrised quantum dilogarithm.
-/
import Canon.Lemmas.SpineCalculus.Dilogarithm.ChargeGauge
import Canon.Lemmas.SpineCalculus.Dilogarithm.RootTwist

/-!
# Other determinations of roots

Multiplying the three roots of a tetrahedron by `N`-th roots of unity `ζ ^ k i` multiplies the
kernel of its symmetrised quantum dilogarithm by a root of unity and moves the charges modulo `N`
by `2 (k 2 - k 1)` and `2 (k 0 - k 2)` times the sign of the tetrahedron.

## Main results

* `SpineCalculus.Dilogarithm.eq_mul_of_sq_eq`: the signs are unique up to a common sign.
* `SpineCalculus.Dilogarithm.chargeKernel_smul`: the kernel sees the ratios of the roots alone.
* `StatementNotions.QuantumHyperbolic.exists_chargeKernel_turn`: the kernel at other determinations.
-/

noncomputable section

open Finset QuantumHyperbolic

namespace SpineCalculus.Dilogarithm

variable {N : ℕ}

/-- Two triples with equal squares and `N`-th powers of sum zero differ by one sign. -/
theorem eq_mul_of_sq_eq (hN : Odd N) {x y : Fin 3 → ℂ} (hx : ∀ i, x i ≠ 0)
    (hsq : ∀ i, y i ^ 2 = x i ^ 2) (h : x 0 ^ N + x 1 ^ N + x 2 ^ N = 0)
    (h' : y 0 ^ N + y 1 ^ N + y 2 ^ N = 0) :
    ∃ s : ℂ, s ≠ 0 ∧ ∀ i, y i = s * x i := by
  have hne : ∀ i, x i ^ N ≠ 0 := fun i => pow_ne_zero _ (hx i)
  have e : ∀ i, y i = x i ∨ y i = -x i := fun i => sq_eq_sq_iff_eq_or_eq_neg.1 (hsq i)
  rcases e 0 with a | a <;> rcases e 1 with b | b <;> rcases e 2 with c | c <;>
    simp only [a, b, c, hN.neg_pow] at h'
  · exact ⟨1, one_ne_zero, fun i => by fin_cases i <;> simp [a, b, c]⟩
  · exact absurd (by linear_combination (h - h') / 2) (hne 2)
  · exact absurd (by linear_combination (h - h') / 2) (hne 1)
  · exact absurd (by linear_combination (h + h') / 2) (hne 0)
  · exact absurd (by linear_combination (h - h') / 2) (hne 0)
  · exact absurd (by linear_combination (h + h') / 2) (hne 1)
  · exact absurd (by linear_combination (h + h') / 2) (hne 2)
  · exact ⟨-1, neg_ne_zero.2 one_ne_zero, fun i => by fin_cases i <;> simp [a, b, c]⟩

variable [NeZero N]

/-- The kernel is homogeneous of degree zero in the roots. -/
theorem chargeKernel_smul (P : Prop) [Decidable P] {l : ℂ} (hl : l ≠ 0) (q : Fin 3 → ℂ)
    (c₀ c₁ α β γ δ : ZMod N) :
    chargeKernel N P (fun i => l * q i) c₀ c₁ α β γ δ = chargeKernel N P q c₀ c₁ α β γ δ := by
  have hr : ∀ a b : ℂ, l * a / (l * b) = a / b := fun a b => mul_div_mul_left a b hl
  have hω : ∀ a b c : ℂ, ∀ n : ZMod N, omega N (l * a) (l * b) (l * c) n = omega N a b c n :=
    fun a b c n => by rw [omega_eq_ratio, omega_eq_ratio a b c, hr, hr]
  have hneg : ∀ a : ℂ, -(l * a) = l * -a := fun a => (mul_neg l a).symm
  simp only [chargeKernel, matrixDilog, matrixDilogInv, hneg, hr, hω, mul_div_assoc l]


end SpineCalculus.Dilogarithm

namespace StatementNotions.QuantumHyperbolic

open SpineCalculus.Dilogarithm

variable {N : ℕ} [NeZero N]

/-- The kernel at roots turned by `N`-th roots of unity is, up to one root of unity, the kernel
with moved charges. -/
theorem exists_chargeKernel_turn (hN : Odd N) (pos : Prop) [Decidable pos] {q : Fin 3 → ℂ}
    (hq : ∀ i, q i ≠ 0) (hsum : q 0 ^ N + q 1 ^ N + q 2 ^ N = 0) (k : Fin 3 → ZMod N)
    (c₀ c₁ : ZMod N) :
    ∃ ξ : ℂ, ξ ^ N = 1 ∧ ∀ α β γ δ : ZMod N,
      chargeKernel N pos (fun i => ZMod.stdAddChar (k i) * q i) c₀ c₁ α β γ δ =
        ξ * chargeKernel N pos q (c₀ + 2 * orient N pos * (k 2 - k 1))
          (c₁ + 2 * orient N pos * (k 0 - k 2)) α β γ δ := by
  set a := k 1 - k 2
  set b := k 0 - k 2
  set u := q 1 / -(q 2)
  set v := q 0 / -(q 2)
  have hq2 : -(q 2) ≠ 0 := neg_ne_zero.2 (hq 2)
  have hu : u ≠ 0 := div_ne_zero (hq 1) hq2
  have hv : v ≠ 0 := div_ne_zero (hq 0) hq2
  have hc : u ^ N + v ^ N = 1 := by
    simp only [u, v, div_pow, hN.neg_pow, ← add_div]
    rw [div_eq_one_iff_eq (neg_ne_zero.2 (pow_ne_zero _ (hq 2)))]
    linear_combination hsum
  have hk : ∀ i, (ZMod.stdAddChar (k i) : ℂ) / ZMod.stdAddChar (k 2) =
      ZMod.stdAddChar (k i - k 2) := fun i => (AddChar.map_sub_eq_div _ _ _).symm
  have hq' : ∀ i, ZMod.stdAddChar (k i) * q i / -(ZMod.stdAddChar (k 2) * q 2) =
      q i / -(q 2) * ZMod.stdAddChar (k i - k 2) := fun i => by
    rw [← mul_neg, mul_div_mul_comm, hk, mul_comm]
  have hz : -(ZMod.stdAddChar (k 2) * q 2) / (ZMod.stdAddChar (k 1) * q 1) =
      (u * ZMod.stdAddChar a)⁻¹ := by rw [← inv_div, hq']
  have hz' : -(q 2) / q 1 = u⁻¹ := (inv_div _ _).symm
  have hω : ∀ n, omega N (u * ZMod.stdAddChar a) (v * ZMod.stdAddChar b) 1 n =
      ZMod.stdAddChar (b * n) * omega N u v 1 (n + a) / omega N u v 1 a := fun n => by
    rw [omega_snd_mul_chi, ← omega_mul_chi hc hv a n, mul_div_assoc,
      mul_div_cancel_right₀ _ (omega_ne_zero hc hv a)]
  obtain ⟨r, hr, hh⟩ := exists_dilogH_mul_chi hN hc hu hv a
  rw [mul_assoc, mul_comm (omega N u v 1 a)] at hh
  have hr0 : r ≠ 0 := fun h => by simp [h, NeZero.ne N] at hr
  have h2 := half_mul_two (N := N) hN
  have key : ∀ {x y x' y' : ZMod N}, x + y = x' + y' →
      (ZMod.stdAddChar x : ℂ) * ZMod.stdAddChar y =
        ZMod.stdAddChar x' * ZMod.stdAddChar y' := fun h => by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, h]
  by_cases hp : pos
  · refine ⟨r * ZMod.stdAddChar (-(b * (half N * c₀))), by rw [mul_pow, hr, one_mul, chi_pow_card],
      fun α β γ δ => ?_⟩
    simp only [chargeKernel, matrixDilog, orient, hp, if_true, mul_one]
    rw [hz, hz', omega_eq_ratio, omega_eq_ratio (q 1) (q 0), hq', hq', hω, hh]
    rw [show k 2 - k 1 = -a by simp [a]]
    have e0 : half N * (c₀ + 2 * -a) = half N * c₀ - a := by linear_combination -a * h2
    have e1 : half N * (c₁ + 2 * b) = half N * c₁ + b := by linear_combination b * h2
    rw [e0, e1]
    simp only [show ((N / 2 + 1 : ℕ) : ZMod N) = half N from rfl]
    by_cases h : γ + δ = β
    · rw [if_pos (by linear_combination h), if_pos (by linear_combination h),
        show γ - half N * c₀ - α + a = γ - (half N * c₀ - a) - α by ring]
      set E := omega N u v 1 (γ - (half N * c₀ - a) - α)
      have hE := omega_ne_zero hc hv a
      set H := dilogH N u⁻¹
      field_simp
      have := key (x := half N * c₁ * (γ - α)) (y := b * (γ - half N * c₀ - α))
        (x' := -(b * (half N * c₀))) (y' := (half N * c₁ + b) * (γ - α)) (by ring)
      linear_combination H * ZMod.stdAddChar (α * δ + half N * α ^ 2) * E * this
    · rw [if_neg fun h' => h (by linear_combination h'),
        if_neg fun h' => h (by linear_combination h')]
      simp
  · refine ⟨r⁻¹ * ZMod.stdAddChar (-(b * (half N * c₀))),
      by rw [mul_pow, inv_pow, hr, inv_one, one_mul, chi_pow_card], fun α β γ δ => ?_⟩
    simp only [chargeKernel, matrixDilogInv, orient, hp, if_false]
    rw [hz, hz', omega_eq_ratio, omega_eq_ratio (q 1 / _) (q 0), hh]
    simp only [div_right_comm _ (ZMod.stdAddChar (1 : ZMod N) : ℂ), hq']
    simp only [show q 1 / -(q 2) = u from rfl, show q 0 / -(q 2) = v from rfl]
    simp only [div_eq_mul_inv _ (ZMod.stdAddChar (1 : ZMod N) : ℂ), ← AddChar.map_neg_eq_inv]
    have hw : (u * ZMod.stdAddChar (-1 : ZMod N)) ^ N + v ^ N = 1 := curve_shift hc
    have hωn : ∀ n, omega N (u * ZMod.stdAddChar a * ZMod.stdAddChar (-1 : ZMod N))
        (v * ZMod.stdAddChar b) 1 n =
        ZMod.stdAddChar (b * n) * omega N (u * ZMod.stdAddChar (-1 : ZMod N)) v 1 (n + a) /
          omega N (u * ZMod.stdAddChar (-1 : ZMod N)) v 1 a := fun n => by
      rw [mul_right_comm u, omega_snd_mul_chi, ← omega_mul_chi hw hv a n, mul_div_assoc,
        mul_div_cancel_right₀ _ (omega_ne_zero hw hv a)]
    rw [hωn, show k 2 - k 1 = -a by simp [a]]
    have e0 : half N * (c₀ + 2 * -1 * -a) = half N * c₀ + a := by linear_combination a * h2
    have e1 : half N * (c₁ + 2 * -1 * b) = half N * c₁ - b := by linear_combination -b * h2
    rw [e0, e1]
    simp only [show ((N / 2 + 1 : ℕ) : ZMod N) = half N from rfl]
    have hgeom : ∀ x : ℂ, (∑ j ∈ range N, x ^ j) * (1 - x) = 1 - x ^ N := fun x => by
      linear_combination -(geom_sum_mul x N)
    have hG : (∑ j ∈ range N, (u * ZMod.stdAddChar a) ^ j) *
        omega N (u * ZMod.stdAddChar (-1 : ZMod N)) v 1 a =
        (∑ j ∈ range N, u ^ j) * omega N u v 1 a := by
      have ha := omega_shift_mul hc hv a
      have h0 : (1 : ℂ) - u ≠ 0 := by
        simpa using one_sub_ne_zero (pow_ne_one hc hv) (0 : ZMod N)
      have hs := hgeom (u * ZMod.stdAddChar a)
      rw [mul_pow, chi_pow_card, mul_one, ← hgeom u] at hs
      refine mul_right_cancel₀ h0 ?_
      linear_combination (∑ j ∈ range N, (u * ZMod.stdAddChar a) ^ j) * ha +
        omega N u v 1 a * hs
    by_cases h : γ + δ = β
    · rw [if_pos (by linear_combination h), if_pos (by linear_combination h),
        show γ + half N * c₀ - α + a = γ + (half N * c₀ + a) - α by ring]
      set E := omega N (u * ZMod.stdAddChar (-1 : ZMod N)) v 1 (γ + (half N * c₀ + a) - α)
      set G := ∑ j ∈ range N, (u * ZMod.stdAddChar a) ^ j
      set P := (ZMod.stdAddChar (-(α * δ) - half N * α ^ 2) : ℂ)
      have hE : E ≠ 0 := omega_ne_zero hw hv _
      have hA := omega_ne_zero hc hv a
      have hA' := omega_ne_zero hw hv a
      have hD : dilogH N u⁻¹ ≠ 0 := dilogH_ne_zero (inv_ne_zero hu) (by
        rw [inv_pow, Ne, inv_eq_one]; exact pow_ne_one hc hv)
      have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
      set H := dilogH N u⁻¹
      have hb := chi_ne_zero (N := N) (b * (γ + half N * c₀ - α))
      have := key (x := half N * c₁ * (γ - α)) (y := 0) (x' := -(b * (half N * c₀)))
        (y' := (half N * c₁ - b) * (γ - α) + b * (γ + half N * c₀ - α) + b * (half N * c₀) -
          b * (half N * c₀)) (by ring)
      field_simp
      rw [AddChar.map_zero_eq_one, mul_one, add_sub_cancel_right, AddChar.map_add_eq_mul] at this
      linear_combination P * G * omega N (u * ZMod.stdAddChar (-1 : ZMod N)) v 1 a * this +
        (ZMod.stdAddChar (-(b * (half N * c₀))) * (ZMod.stdAddChar ((half N * c₁ - b) * (γ - α)) *
          ZMod.stdAddChar (b * (γ + half N * c₀ - α))) * P) * hG
    · rw [if_neg fun h' => h (by linear_combination h'),
        if_neg fun h' => h (by linear_combination h')]
      simp

end StatementNotions.QuantumHyperbolic

end
