import Canon.Lemmas.ModularData.Integrality
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The indicator sums of modular data

For structure constants `N`, nonzero numbers `d x` that are multiplicative for `N` and invariant
under the duality, and roots of unity `θ x`, consider the sums
`∑ x, ∑ y, N x y z * (d x * d y) * (θ x / θ y) ^ n`.
Divided by `∑ x, d x ^ 2` these are the values that the formula of Bantay, in the form of Ng and
Schauenburg, gives for the `n`-th Frobenius–Schur indicator of the label `z` of a modular
category.  We prove, over a field of characteristic zero, that the sums equal
`(∑ x, d x ^ 2) * d z` for every label `z` exactly when `θ x ^ n = 1` for every label `x`; this is
the numerical content of the equality between the Frobenius–Schur exponent of a modular category
and the order of its `T`-matrix.  The positivity argument is made over the complex numbers, for
real `d x` and `θ x` of absolute value one; the numbers of a field of characteristic zero are
carried there by an embedding of the subfield that they generate.
-/

namespace ModularData

open Finset
open scoped ComplexConjugate

section Field

variable {I k : Type*} [Fintype I] [Field k]
variable {N : I → I → I → ℕ} {dual : I → I} {d θ : I → k}

/-- If all `θ x ^ n` equal one, the `n`-th indicator sum at `z` is `(∑ x, d x ^ 2) * d z`. -/
theorem indicatorSum_eq_of_pow_eq_one
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hmul : ∀ x y, d x * d y = ∑ z, (N x y z : k) * d z)
    (hddual : ∀ x, d (dual x) = d x)
    {n : ℕ} (hθ : ∀ x, θ x ^ n = 1) (z : I) :
    ∑ x, ∑ y, (N x y z : k) * (d x * d y) * (θ x / θ y) ^ n = (∑ x, d x ^ 2) * d z := by
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  have h1 : ∀ y, (N x y z : k) * (d x * d y) * (θ x / θ y) ^ n
      = d x * ((N z (dual x) y : k) * d y) := by
    intro y
    rw [div_pow, hθ x, hθ y, div_one, mul_one, hcomm x y z, hfrob y x z]
    ring
  rw [sum_congr rfl fun y _ => h1 y, ← mul_sum, ← hmul z (dual x), hddual]
  ring

end Field

section Complex

variable {I : Type*} [Fintype I]
variable {N : I → I → I → ℕ} {d θ : I → ℂ}

/-- If the `n`-th indicator sum at every label `z` is `(∑ x, d x ^ 2) * d z`, the numbers `d x`
are real and nonzero and the numbers `θ x` have absolute value one, then every quotient
`θ x / θ y` is an `n`-th root of unity. -/
theorem div_pow_eq_one_of_indicatorSum_eq
    (hmul : ∀ x y, d x * d y = ∑ z, (N x y z : ℂ) * d z)
    (hd : ∀ x, d x ≠ 0) (hdreal : ∀ x, conj (d x) = d x)
    (hθ : ∀ x, ‖θ x‖ = 1) {n : ℕ}
    (h : ∀ z, ∑ x, ∑ y, (N x y z : ℂ) * (d x * d y) * (θ x / θ y) ^ n = (∑ x, d x ^ 2) * d z)
    (x y : I) :
    (θ x / θ y) ^ n = 1 := by
  -- multiply the hypothesis by `d z` and sum over `z`
  have hsum : ∑ x, ∑ y, d x ^ 2 * d y ^ 2 * (θ x / θ y) ^ n = ∑ x, ∑ y, d x ^ 2 * d y ^ 2 := by
    have h1 : ∑ z, (∑ x, ∑ y, (N x y z : ℂ) * (d x * d y) * (θ x / θ y) ^ n) * d z
        = ∑ x, ∑ y, d x ^ 2 * d y ^ 2 * (θ x / θ y) ^ n := by
      simp_rw [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      have h2 : ∀ z, (N x y z : ℂ) * (d x * d y) * (θ x / θ y) ^ n * d z
          = d x * d y * (θ x / θ y) ^ n * ((N x y z : ℂ) * d z) := fun z => by ring
      rw [sum_congr rfl fun z _ => h2 z, ← mul_sum, ← hmul x y]
      ring
    have h3 : ∑ z, (∑ x, ∑ y, (N x y z : ℂ) * (d x * d y) * (θ x / θ y) ^ n) * d z
        = ∑ x, ∑ y, d x ^ 2 * d y ^ 2 := by
      rw [sum_congr rfl fun z _ => by rw [h z]]
      have h4 : ∀ z, (∑ x, d x ^ 2) * d z * d z = (∑ x, d x ^ 2) * d z ^ 2 := fun z => by ring
      rw [sum_congr rfl fun z _ => h4 z, ← mul_sum, sum_mul]
      exact sum_congr rfl fun x _ => by rw [mul_sum]
    rw [← h1, h3]
  -- the real numbers `d x`
  have hre : ∀ x, d x = ((d x).re : ℂ) := fun x => (Complex.conj_eq_iff_re.mp (hdreal x)).symm
  have hre0 : ∀ x, (d x).re ≠ 0 := fun x h0 => hd x (by rw [hre x, h0, Complex.ofReal_zero])
  have hnorm : ∀ x y, ‖(θ x / θ y) ^ n‖ = 1 := fun x y => by
    rw [norm_pow, norm_div, hθ x, hθ y, div_one, one_pow]
  -- take real parts
  have hreal : ∑ x, ∑ y, (d x).re ^ 2 * (d y).re ^ 2 * (1 - ((θ x / θ y) ^ n).re) = 0 := by
    have h5 := congrArg Complex.re hsum
    simp only [Complex.re_sum] at h5
    have h6 : ∀ x y, (d x ^ 2 * d y ^ 2 * (θ x / θ y) ^ n).re
        = (d x).re ^ 2 * (d y).re ^ 2 * ((θ x / θ y) ^ n).re := by
      intro x y
      rw [hre x, hre y, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.re_ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]
    have h7 : ∀ x y, (d x ^ 2 * d y ^ 2).re = (d x).re ^ 2 * (d y).re ^ 2 := by
      intro x y
      rw [hre x, hre y, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re]
    simp_rw [h6, h7] at h5
    simp_rw [mul_sub, mul_one, sum_sub_distrib]
    linarith
  have hle : ∀ x y, ((θ x / θ y) ^ n).re ≤ 1 := fun x y =>
    (Complex.re_le_norm _).trans (hnorm x y).le
  have hterm : ∀ x y, 0 ≤ (d x).re ^ 2 * (d y).re ^ 2 * (1 - ((θ x / θ y) ^ n).re) := fun x y =>
    mul_nonneg (by positivity) (sub_nonneg.mpr (hle x y))
  have hx0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun x _ => Finset.sum_nonneg fun y _ => hterm x y)).mp hreal x (Finset.mem_univ x)
  have hxy0 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hterm x y)).mp hx0 y
    (Finset.mem_univ y)
  have hpos : 0 < (d x).re ^ 2 * (d y).re ^ 2 := by
    have := hre0 x
    have := hre0 y
    positivity
  have hre1 : ((θ x / θ y) ^ n).re = 1 := by
    rcases mul_eq_zero.mp hxy0 with h0 | h0
    · exact absurd h0 hpos.ne'
    · linarith
  -- a complex number of absolute value one with real part one is one
  have him : ((θ x / θ y) ^ n).im = 0 := by
    have h8 := Complex.sq_norm ((θ x / θ y) ^ n)
    rw [hnorm x y, Complex.normSq_apply, hre1] at h8
    nlinarith [h8]
  exact Complex.ext (by rw [hre1, Complex.one_re]) (by rw [him, Complex.one_im])

end Complex

section CharZero

variable {I k : Type*} [Fintype I] [Field k] [CharZero k]
variable {N : I → I → I → ℕ} {dual : I → I} {one : I} {d θ : I → k}

/-- Over a field of characteristic zero, for nonzero multiplicative `d` that is invariant under
the duality and roots of unity `θ x` with `θ one = 1`: the `n`-th indicator sums take the values
`(∑ x, d x ^ 2) * d z` at all labels `z` if and only if `θ x ^ n = 1` for all labels `x`.  The
subfield generated by the numbers `d x` and `θ x` is embedded in `ℂ`, where the `d x` are real
and the `θ x` have absolute value one. -/
theorem indicatorSum_eq_iff_pow_eq_one
    (hdual : Function.Involutive dual)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hmul : ∀ x y, d x * d y = ∑ z, (N x y z : k) * d z)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x)
    (hθ : ∀ x, ∃ m : ℕ, 0 < m ∧ θ x ^ m = 1) (hθ1 : θ one = 1) (n : ℕ) :
    (∀ z, ∑ x, ∑ y, (N x y z : k) * (d x * d y) * (θ x / θ y) ^ n = (∑ x, d x ^ 2) * d z)
      ↔ ∀ x, θ x ^ n = 1 := by
  refine ⟨fun h x => ?_, fun h z => indicatorSum_eq_of_pow_eq_one hfrob hcomm hmul hddual h z⟩
  have hd0 : d ≠ 0 := fun h0 => hd one (congrFun h0 one)
  have hintd : ∀ x, IsIntegral ℚ (d x) := fun x =>
    (isIntegral_of_mul_eq_sum hmul hd0 x).tower_top
  have hintθ : ∀ x, IsIntegral ℚ (θ x) := fun x => by
    obtain ⟨m, hm, hx⟩ := hθ x
    exact IsIntegral.of_pow hm (hx ▸ isIntegral_one)
  -- the subfield generated by the values of `d` and `θ`, and an embedding of it in `ℂ`
  let K : IntermediateField ℚ k := IntermediateField.adjoin ℚ (Set.range d ∪ Set.range θ)
  have halg : Algebra.IsAlgebraic ℚ K :=
    IntermediateField.isAlgebraic_adjoin (by
      rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
      · exact hintd x
      · exact hintθ x)
  let σ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let dK : I → K := fun x =>
    ⟨d x, IntermediateField.subset_adjoin ℚ _ (Or.inl (Set.mem_range_self x))⟩
  let θK : I → K := fun x =>
    ⟨θ x, IntermediateField.subset_adjoin ℚ _ (Or.inr (Set.mem_range_self x))⟩
  let χ : I → ℂ := fun x => σ (dK x)
  let τ : I → ℂ := fun x => σ (θK x)
  have hχ : ∀ x y, χ x * χ y = ∑ z, (N x y z : ℂ) * χ z := by
    intro x y
    have h1 : dK x * dK y = ∑ z, (N x y z : K) * dK z := by
      apply Subtype.ext
      simpa [dK] using hmul x y
    simp only [χ]
    rw [← map_mul, h1, map_sum]
    exact sum_congr rfl fun z _ => by rw [map_mul, map_natCast]
  have hχ0 : ∀ x, χ x ≠ 0 := fun x =>
    (map_ne_zero σ).mpr fun h0 => hd x (congrArg Subtype.val h0)
  have hχreal : ∀ x, conj (χ x) = χ x := by
    intro x
    have h1 := conj_apply_eq_apply_dual hdual hfrob hcomm hχ
      (fun h0 => hχ0 one (congrFun h0 one)) x
    have h2 : dK (dual x) = dK x := Subtype.ext (hddual x)
    simp only [χ] at h1 ⊢
    rw [h1, h2]
  have hτ : ∀ x, ‖τ x‖ = 1 := by
    intro x
    obtain ⟨m, hm, hx⟩ := hθ x
    have h1 : θK x ^ m = 1 := Subtype.ext (by simpa [θK] using hx)
    have h2 : τ x ^ m = 1 := by
      simp only [τ]
      rw [← map_pow, h1, map_one]
    exact Complex.norm_eq_one_of_pow_eq_one h2 hm.ne'
  have hτ1 : τ one = 1 := by
    have h1 : θK one = 1 := Subtype.ext hθ1
    simp only [τ]
    rw [h1, map_one]
  have hsum : ∀ z, ∑ x, ∑ y, (N x y z : ℂ) * (χ x * χ y) * (τ x / τ y) ^ n
      = (∑ x, χ x ^ 2) * χ z := by
    intro z
    have h1 : ∑ x, ∑ y, (N x y z : K) * (dK x * dK y) * (θK x / θK y) ^ n
        = (∑ x, dK x ^ 2) * dK z := by
      apply Subtype.ext
      simpa [dK, θK] using h z
    have h2 := congrArg σ h1
    simpa [χ, τ, map_sum, map_mul, map_pow, map_div₀] using h2
  have h3 := div_pow_eq_one_of_indicatorSum_eq hχ hχ0 hχreal hτ hsum x one
  rw [hτ1, div_one] at h3
  have h4 : θK x ^ n = 1 := σ.toRingHom.injective (by
    simpa [τ] using h3)
  simpa [θK] using congrArg Subtype.val h4

end CharZero

end ModularData
