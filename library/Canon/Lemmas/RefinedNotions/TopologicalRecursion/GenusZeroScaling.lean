/-
Scaling the second function of a spectral curve of genus zero.
-/
import Canon.Lemmas.TopologicalRecursion.Uniqueness
import Canon.FurtherNotions.TopologicalRecursion.GenusZeroCurve

/-!
# Scaling the second function in genus zero

If the function `y` of a spectral curve is replaced by `c y`, then the recursion kernel is divided by
`c`, and `ω_(g,n)` is multiplied by `c ^ (2 - 2 g - n)`.  For `x = log X` and `y = log Y` the number
`c = -1` belongs to the functions `X` and `1 / Y`.  So the sign of the recursion kernel and the
choice between `Y` and `1 / Y` are one and the same convention.

## Main results

* `RefinedNotions.TopologicalRecursion.isGenusZeroInvariants_smul`: the forms for `x` and `c y`.
* `RefinedNotions.TopologicalRecursion.exists_inv`: the curve with the functions `X` and `1 / Y`.
* `RefinedNotions.TopologicalRecursion.form_inv`: its forms are `(-1) ^ n ω_(g,n)`.
-/

noncomputable section

open TopologicalRecursion FurtherNotions.TopologicalRecursion

namespace RefinedNotions.TopologicalRecursion

/-- The differences of the values of `c y` are `c` times those of `y`. -/
theorem valueDiff_smul (c : ℂ) (dy : ℂ → ℂ) (z w : ℂ) :
    valueDiff (c • dy) z w = c * valueDiff dy z w := by
  simp only [valueDiff, Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul]
  ring

/-- If `y` is replaced by `c y`, then `ω_(g,n)` is multiplied by `c ^ (2 - 2 g - n)`. -/
theorem isGenusZeroInvariants_smul {dx dy : ℂ → ℂ} {R : Finset ℂ} {σ : ℂ → ℂ → ℂ}
    {ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ} (h : IsGenusZeroInvariants dx dy R σ ω) {c : ℂ}
    (hc : c ≠ 0) : IsGenusZeroInvariants dx (c • dy) R σ
      fun g n p => c ^ (2 - 2 * g - n : ℤ) * ω g n p := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := h
  have hb (g : ℕ) {n : ℕ} (p : Fin n → ℂ) (z w : ℂ) :
      bracket (fun g n p => c ^ (2 - 2 * g - n : ℤ) * ω g n p) g p z w =
        c ^ (2 - 2 * g - n : ℤ) * bracket ω g p z w := by
    rw [bracket, bracket, mul_add, Finset.mul_sum]
    congr 1
    · split_ifs with hg
      · rw [mul_zero]
      · rw [show (2 - 2 * ((g - 1 : ℕ) : ℤ) - (n + 2 : ℕ) : ℤ) = 2 - 2 * g - n by omega]
    · refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      split_ifs
      · rw [mul_zero]
      · have hJ : J.card + Jᶜ.card = n := by simp
        have hm := Finset.mem_range.1 hm
        rw [mul_mul_mul_comm, ← zpow_add₀ hc]
        congr 2
        omega
  refine ⟨⟨h1, fun a ha => ⟨(h2 a ha).1.const_smul, smul_ne_zero hc (h2 a ha).2⟩, h3⟩, h4,
    fun p hp => by simpa using h5 p hp, fun g n hn p hp => ?_⟩
  obtain ⟨v, hv, hω⟩ := h6 g n hn p hp
  refine ⟨fun a => c ^ (2 - 2 * g - (n + 1 : ℕ) : ℤ) * v a, fun a ha => ?_,
    (congrArg _ hω).trans (Finset.mul_sum _ _ _)⟩
  refine ((hv a ha).const_mul (c ^ (2 - 2 * g - (n + 1 : ℕ) : ℤ))).congr fun r => ?_
  rw [mul_left_comm, ← circleIntegral.integral_const_mul]
  refine congrArg (_ * circleIntegral · a r) (funext fun z => ?_)
  rw [hb, kernel, kernel, valueDiff_smul,
    show (2 - 2 * g - n : ℤ) = 2 - 2 * g - (n + 1 : ℕ) + 1 by push_cast; ring, zpow_add_one₀ hc]
  field_simp

/-- The logarithmic derivative of the inverse of any function. -/
theorem logDeriv_inv_eq_neg (f : ℂ → ℂ) : logDeriv f⁻¹ = (-1 : ℂ) • logDeriv f := by
  funext s
  rw [Pi.smul_apply, neg_one_smul, logDeriv_apply, logDeriv_apply]
  by_cases h0 : f s = 0
  · simp [h0]
  by_cases h : DifferentiableAt ℂ f s
  · rw [Pi.inv_apply, (h.hasDerivAt.inv h0).deriv]
    field_simp
  · rw [deriv_zero_of_not_differentiableAt h, deriv_zero_of_not_differentiableAt fun h' => h ?_]
    · simp
    · simpa using h'.inv (inv_ne_zero h0)

/-- The functions `X` and `1 / Y` make the projective line a spectral curve as well. -/
theorem exists_inv (S : GenusZeroCurve) : ∃ S' : GenusZeroCurve, S'.X = S.X ∧ S'.Y = S.Y⁻¹ :=
  ⟨{ S with
      Y := S.Y⁻¹
      dy := (-1 : ℂ) • S.dy
      form := fun g n p => (-1) ^ (2 - 2 * g - n : ℤ) * S.form g n p
      isMeromorphic_Y := ⟨fun z hz => (S.isMeromorphic_Y.1 z hz).inv,
        fun z hz => (S.isMeromorphic_Y.2 z hz).inv⟩
      dy_eq := by rw [logDeriv_inv_eq_neg, S.dy_eq]
      isGenusZeroInvariants :=
        isGenusZeroInvariants_smul S.isGenusZeroInvariants (neg_ne_zero.2 one_ne_zero) }, rfl, rfl⟩

/-- The recursion on the curve with the functions `X` and `1 / Y` gives the forms
`(-1) ^ n ω_(g,n)`. -/
theorem form_inv {S S' : GenusZeroCurve} (hX : S'.X = S.X) (hY : S'.Y = S.Y⁻¹) {g n : ℕ}
    (hn : 1 ≤ 2 * g + n) {p : Fin (n + 1) → ℂ} (hp : ∀ i, p i ∉ S.ramification)
    (hp' : 2 * g + n = 1 → Function.Injective p) :
    S'.form g (n + 1) p = (-1) ^ (n + 1) * S.form g (n + 1) p := by
  have hS := isGenusZeroInvariants_smul S.isGenusZeroInvariants (neg_ne_zero.2 one_ne_zero)
  have hS' := S'.isGenusZeroInvariants
  rw [S'.dx_eq, S'.dy_eq, hX, hY, ← S.dx_eq, logDeriv_inv_eq_neg, ← S.dy_eq] at hS'
  rw [show S'.ramification = S.ramification from
    Finset.ext fun a => (hS'.1.1 a).trans (hS.1.1 a).symm] at hS'
  rw [hS'.apply_eq hS (fun a ha => (hS'.2.1 a ha).eventually_eq (hS.2.1 a ha)) g n hn p hp
    fun h i => (hp' h).ne (Fin.succ_ne_zero i).symm,
    show (2 - 2 * g - (n + 1 : ℕ) : ℤ) = 2 * (1 - g - (n + 1 : ℕ)) + (n + 1 : ℕ) by ring,
    zpow_add₀ (by norm_num), zpow_mul, zpow_natCast]
  norm_num

end RefinedNotions.TopologicalRecursion
