/-
The constants of the SO(3) theory at every root of unity of order `2r` or `4r`, `r` odd.
-/
import Canon.Lemmas.WRT.AnomalyFactor
import Canon.Lemmas.WRT.OddLevelPair

/-!
# The constants `η` and `κ` at all roots of the SO(3) theory

Let `r ≥ 3` be odd.  The brackets of the unknots with framing `±1` coloured by the even Kirby
colour are unchanged when `A` is multiplied by a square root of `-1`, as is `η²`.  So a relation
between them that holds at the primitive `2r`-th roots of unity holds at the primitive `4r`-th
roots as well, and it holds at all of the former when it holds at `exp(π i / r)`, by Galois
conjugation.

## Main results

* `WRT.eta_sq_mul_colouredStabilizer_one_mul_neg_one`: `η² ⟨ω⟩_{U₊} ⟨ω⟩_{U₋} = 1`.
* `WRT.inv_kappa_eq`: `κ⁻¹ = η ⟨ω⟩_{U₋}`.
* `WRT.eta_sq_mul_kappa_zpow_mul_colouredStabilizer`: `η² κ ^ (-ε) ⟨ω⟩_{U_ε} = η` for `ε = ±1`.
-/

namespace WRT

open Finset Polynomial Real

/-- The polynomial `S_n` has the parity of `n`. -/
theorem eval_chebyshevS_neg {R : Type*} [CommRing R] (x : R) :
    ∀ n : ℕ, (Chebyshev.S R n).eval (-x) = (-1) ^ n * (Chebyshev.S R n).eval x := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h0 h1 =>
    push_cast at h1 ⊢
    rw [Chebyshev.S_add_two]
    simp only [eval_sub, eval_mul, eval_X, h0, h1]
    ring

/-- Multiplying `A` by a square root of `-1` does not change the brackets of the framed unknots
coloured by the even Kirby colour. -/
theorem colouredStabilizer_levelColours_mul {p : ℕ} (hp : Odd p) (A u : ℂˣ)
    (hu : (u : ℂ) ^ 2 = -1) (ε : ℤ) :
    colouredStabilizer (u * A) (levelColours p) ε = colouredStabilizer A (levelColours p) ε := by
  have hl : -(((u * A) ^ 2 : ℂˣ) : ℂ) - (((u * A) ^ 2)⁻¹ : ℂˣ) =
      -(-((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ)) := by
    simp only [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_mul, mul_pow, hu,
      neg_one_mul, inv_neg]
    ring
  rw [colouredStabilizer_eq_sum, colouredStabilizer_eq_sum, hl]
  refine sum_congr rfl fun i hi => ?_
  rw [levelColours_of_odd hp, mem_filter] at hi
  obtain ⟨m, rfl⟩ := hi.2
  rw [eval_chebyshevS_neg, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  congr 2
  suffices twistFactor (u * A) (2 * m) = twistFactor A (2 * m) by rw [this]
  have h4 : u ^ 4 = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hu]
    simp)
  unfold twistFactor
  rw [mul_pow u A, show 2 * m * (2 * m + 2) = 4 * (m * (m + 1)) by ring, pow_mul u, h4, one_pow,
    one_mul]

/-- Multiplying `A` by a square root of `-1` does not change `η²`. -/
theorem eta_mul_sq (p : ℕ) (A u : ℂˣ) (hu : (u : ℂ) ^ 2 = -1) :
    eta p (u * A) ^ 2 = eta p A ^ 2 := by
  unfold eta
  simp only [Units.val_inv_eq_inv_val, Units.val_mul, mul_pow, mul_inv, inv_pow, hu,
    inv_neg, inv_one]
  ring

/-- There is a rational polynomial whose value at every `2r`-th root of unity `A` is
`η² ⟨ω⟩_{U₊} ⟨ω⟩_{U₋} - 1`. -/
theorem exists_aeval_eq_eta_sq_mul_colouredStabilizer {r : ℕ} (hr : 0 < r) :
    ∃ Q : ℚ[X], ∀ A : ℂˣ, (A : ℂ) ^ (2 * r) = 1 →
      aeval (A : ℂ) Q = eta r A ^ 2 * colouredStabilizer A (levelColours r) 1
        * colouredStabilizer A (levelColours r) (-1) - 1 := by
  refine ⟨C (-(r : ℚ)⁻¹) * (X ^ 2 - X ^ (2 * (2 * r - 1))) ^ 2
    * (∑ i ∈ levelColours r, ((Chebyshev.S ℚ i).comp (-X ^ 2 - X ^ (2 * (2 * r - 1)))) ^ 2
        * ((-1) ^ i * X ^ (i * (i + 2))))
    * (∑ i ∈ levelColours r, ((Chebyshev.S ℚ i).comp (-X ^ 2 - X ^ (2 * (2 * r - 1)))) ^ 2
        * ((-1) ^ i * X ^ ((2 * r - 1) * (i * (i + 2))))) - 1, fun A hA => ?_⟩
  have hinv : ((A : ℂ))⁻¹ = (A : ℂ) ^ (2 * r - 1) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_succ', Nat.sub_add_cancel (by omega), hA]
  have hsq : (Real.sqrt r : ℂ) ^ 2 = r := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg r), Complex.ofReal_natCast]
  unfold eta
  rw [colouredStabilizer_eq_sum, colouredStabilizer_eq_sum]
  simp only [map_sub, map_mul, map_pow, map_one, map_neg, aeval_C, aeval_X, map_sum, aeval_comp,
    Chebyshev.aeval_S, zpow_one, zpow_neg_one, twistFactor, Units.val_mul,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Units.val_inv_eq_inv_val, eq_ratCast,
    Rat.cast_inv, Rat.cast_natCast, mul_inv, inv_pow]
  simp only [pow_mul (A : ℂ) (2 * r - 1), ← hinv,
    show (A : ℂ) ^ (2 * (2 * r - 1)) = ((A : ℂ)⁻¹) ^ 2 by rw [hinv, ← pow_mul, mul_comm]]
  have hc : (Complex.I * (Real.sqrt r : ℂ)) ^ 2 = -(r : ℂ) := by
    rw [mul_pow, hsq, Complex.I_sq, neg_one_mul]
  have hs : ∀ x : ℕ, ((-1 : ℂ) ^ x)⁻¹ = (-1) ^ x := fun x => by rw [← inv_pow, inv_neg_one]
  rw [div_pow, hc]
  simp only [inv_pow, hs, div_eq_mul_inv, inv_neg]
  ring

/-- For `r ≥ 3` odd and a primitive `2r`-th or `4r`-th root of unity `A`,
`η² ⟨ω⟩_{U₊} ⟨ω⟩_{U₋} = 1` for the even Kirby colour. -/
theorem eta_sq_mul_colouredStabilizer_one_mul_neg_one {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * r) ∨ IsPrimitiveRoot (A : ℂ) (4 * r)) :
    eta r A ^ 2 * colouredStabilizer A (levelColours r) 1
      * colouredStabilizer A (levelColours r) (-1) = 1 := by
  have key : ∀ B : ℂˣ, IsPrimitiveRoot (B : ℂ) (2 * r) →
      eta r B ^ 2 * colouredStabilizer B (levelColours r) 1
        * colouredStabilizer B (levelColours r) (-1) = 1 := by
    intro B hB
    obtain ⟨Q, hQ⟩ := exists_aeval_eq_eta_sq_mul_colouredStabilizer (r := r) (by omega)
    let A₀ : ℂˣ := Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)
    have h0 : IsPrimitiveRoot (A₀ : ℂ) (2 * r) := by
      have h := Complex.isPrimitiveRoot_exp (2 * r) (by omega)
      have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rwa [show 2 * (π : ℂ) * Complex.I / ((2 * r : ℕ) : ℂ) = π * Complex.I / r by
        push_cast; field_simp] at h
    have hQ0 : aeval (A₀ : ℂ) Q = 0 := by
      rw [hQ A₀ h0.pow_eq_one,
        eta_sq_mul_colouredStabilizer_one_mul_neg_one_of_coe_eq hr h3 A₀ rfl, sub_self]
    have : NeZero (2 * r) := ⟨by omega⟩
    obtain ⟨j, -, hj, hjB⟩ := h0.isPrimitiveRoot_iff.mp hB
    have h := h0.aeval_pow_eq_zero_of_coprime (by omega) hj hQ0
    rwa [hjB, hQ B hB.pow_eq_one, sub_eq_zero] at h
  rcases hA with hA | hA
  · exact key A hA
  have hu : ((A ^ (r * r) : ℂˣ) : ℂ) ^ 2 = -1 := by
    have h2 : IsPrimitiveRoot ((A : ℂ) ^ (2 * r)) 2 := hA.pow (by omega) (by ring)
    rw [Units.val_pow_eq_pow_val, ← pow_mul, show r * r * 2 = 2 * r * r by ring, pow_mul,
      h2.eq_neg_one_of_two_right, hr.neg_one_pow]
  obtain ⟨N, hN⟩ := hr
  have hB : IsPrimitiveRoot ((A ^ (r * r) * A : ℂˣ) : ℂ) (2 * r) := by
    rw [← pow_succ, Units.val_pow_eq_pow_val, show r * r + 1 = 2 * (2 * (N * N + N) + 1) by
      rw [hN]; ring, pow_mul]
    refine (hA.pow (by omega) (by ring)).pow_of_coprime _ ?_
    have h1 : Nat.Coprime (2 * (N * N + N) + 1) 2 :=
      Nat.coprime_two_right.2 ⟨N * N + N, rfl⟩
    have h2 : Nat.Coprime (2 * (2 * (N * N + N) + 1)) r := by
      rw [show 2 * (2 * (N * N + N) + 1) = 1 + r * r by rw [hN]; ring,
        Nat.coprime_add_mul_right_left]
      exact Nat.coprime_one_left r
    exact Nat.Coprime.mul_right h1 (h2.coprime_mul_left)
  have h := key _ hB
  rwa [eta_mul_sq r A _ hu, colouredStabilizer_levelColours_mul ⟨N, hN⟩ A _ hu,
    colouredStabilizer_levelColours_mul ⟨N, hN⟩ A _ hu] at h

/-- For `r ≥ 3` odd and a primitive `2r`-th or `4r`-th root of unity `A`, `κ⁻¹ = η ⟨ω⟩_{U₋}`. -/
theorem inv_kappa_eq {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * r) ∨ IsPrimitiveRoot (A : ℂ) (4 * r)) :
    (kappa r A)⁻¹ = eta r A * colouredStabilizer A (levelColours r) (-1) := by
  refine inv_eq_of_mul_eq_one_right ?_
  unfold kappa
  linear_combination eta_sq_mul_colouredStabilizer_one_mul_neg_one hr h3 A hA

/-- For `r ≥ 3` odd and a primitive `2r`-th or `4r`-th root of unity `A`, neither constant
vanishes. -/
theorem eta_ne_zero_and_kappa_ne_zero {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * r) ∨ IsPrimitiveRoot (A : ℂ) (4 * r)) :
    eta r A ≠ 0 ∧ kappa r A ≠ 0 := by
  have h := eta_sq_mul_colouredStabilizer_one_mul_neg_one hr h3 A hA
  constructor
  · intro h0
    simp [h0] at h
  · intro h0
    have h' : (eta r A * colouredStabilizer A (levelColours r) 1) *
        (eta r A * colouredStabilizer A (levelColours r) (-1)) = 1 := by linear_combination h
    rw [show eta r A * colouredStabilizer A (levelColours r) 1 = 0 from h0, zero_mul] at h'
    exact zero_ne_one h'

/-- For `r ≥ 3` odd and a primitive `2r`-th or `4r`-th root of unity `A`:
`η² κ ^ (-ε) ⟨ω⟩_{U_ε} = η` for `ε = 1` and `ε = -1`. -/
theorem eta_sq_mul_kappa_zpow_mul_colouredStabilizer {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * r) ∨ IsPrimitiveRoot (A : ℂ) (4 * r)) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) :
    eta r A ^ 2 * kappa r A ^ (-ε) * colouredStabilizer A (levelColours r) ε = eta r A := by
  have hκ := (eta_ne_zero_and_kappa_ne_zero hr h3 A hA).2
  have hk := eta_sq_mul_colouredStabilizer_one_mul_neg_one hr h3 A hA
  have hκ' : kappa r A = eta r A * colouredStabilizer A (levelColours r) 1 := rfl
  rcases hε with rfl | rfl
  · rw [zpow_neg_one, inv_kappa_eq hr h3 A hA]
    linear_combination eta r A * hk
  · rw [neg_neg, zpow_one, hκ']
    linear_combination eta r A * hk

end WRT
