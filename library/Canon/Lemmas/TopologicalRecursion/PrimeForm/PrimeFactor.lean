/-
The non-perturbative kernel and the prime form.
-/
import Canon.Lemmas.TopologicalRecursion.PrimeForm.Square

/-!
# The factor of the non-perturbative kernel made of prime forms

The prime form of a compact Riemann surface is `E (p, q) = ϑ (a p - a q) / √(dh p dh q)` for the
Abel map `a`, a theta function `ϑ` with an odd half-integral characteristic and the form `dh` given
by its derivative at `0`.  The non-perturbative kernel has a factor made of prime forms, which is
defined by integrals of the Bergman kernel.

## Main results

* `TopologicalRecursion.inversePrimeForm_eq`: the prime form of the end points of a path.
* `TopologicalRecursion.primeFactor_eq`: the factor.
-/

noncomputable section

open Set Filter Supplements.RamifiedRoot
open RiemannSurface (thetaWithCharacteristic)
open scoped Topology Manifold

namespace TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {g : ℕ} {A B : Fin g → ℝ → X} {η : Fin g → X → ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {a : X → Fin g → ℂ}

/-- **The prime form of the end points of a path.** The function `r` is a square root of the
quotient of the forms `dh` and `du`. -/
theorem inversePrimeForm_eq (S : EynardOrantin.SpectralCurve x ℓ A B) (h : IsPeriodData A B η τ)
    (ha : IsAbelMap η τ a) {m n : Fin g → ℤ} (hmn : Odd (∑ k, m k * n k)) {γ : ℝ → X}
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (hi : InjOn γ (Icc 0 1))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ (chartCoeff S.du (γ t))
      (extChartAt 𝓘(ℂ) (γ t) (γ t)) ∧ S.du (γ t) ≠ 0)
    (hu : InjOn (fun s => ∫ t in (0 : ℝ)..s, formAlong S.du γ t) (Icc 0 1))
    (hT : ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℂ (thetaWithCharacteristic τ (fun k => m k / 2)
      fun k => n k / 2) 0 (fun k => η k (γ t)) ≠ 0)
    {r : ℝ → ℂ} (hr : ContinuousOn r (Icc 0 1))
    (hrT : ∀ t ∈ Icc (0 : ℝ) 1, r t ^ 2 * S.du (γ t) = fderiv ℂ (thetaWithCharacteristic τ
      (fun k => m k / 2) fun k => n k / 2) 0 fun k => η k (γ t)) :
    inversePrimeForm S γ 0 1 = r 0 * r 1 / thetaWithCharacteristic τ (fun k => m k / 2)
      (fun k => n k / 2) (abelLift η a γ 1 - abelLift η a γ 0) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hodd := thetaWithCharacteristic_neg τ hmn
  have hne := (ha.hasDerivAt_kernel h S.isNormalised hodd hγ hγ (hT 1 h1) (hT 0 h0)
    (hi.ne h1 h0 one_ne_zero)).1
  rw [eq_div_iff hne, ← ha.exp_half_integral_square h S.isNormalised hodd hγ hi hd hu hT hr hrT]
  exact div_mul_eq_mul_div _ _ _ |>.trans (mul_div_assoc _ _ _)

/-- **The factor made of prime forms.** Let `E` be the prime form at points of embedded disjoint
paths `γ k`, where the functions `r k` are square roots of the quotient of the forms `dh` and `du`.
Then the factor is
`∏_(k < l) E(p_k, p_l) E(o_k, o_l) / (E(p_k, o_l) E(o_k, p_l)) / ∏_k E(p_k, o_k)` for the end points
`o_k = γ_k 0` and `p_k = γ_k 1`. -/
theorem primeFactor_eq (S : EynardOrantin.SpectralCurve x ℓ A B) (h : IsPeriodData A B η τ)
    (ha : IsAbelMap η τ a) {m n : Fin g → ℤ} (hmn : Odd (∑ k, m k * n k)) {N : ℕ}
    {γ : Fin N → ℝ → X} (hγ : ∀ k, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (γ k))
    (hi : InjOn (fun x : Fin N × ℝ => γ x.1 x.2) (univ ×ˢ Icc 0 1))
    (hd : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ (chartCoeff S.du (γ k t))
      (extChartAt 𝓘(ℂ) (γ k t) (γ k t)) ∧ S.du (γ k t) ≠ 0)
    (hu : ∀ k, InjOn (fun s => ∫ t in (0 : ℝ)..s, formAlong S.du (γ k) t) (Icc 0 1))
    (hT : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℂ (thetaWithCharacteristic τ (fun k => m k / 2)
      fun k => n k / 2) 0 (fun j => η j (γ k t)) ≠ 0)
    {r : Fin N → ℝ → ℂ} (hr : ∀ k, ContinuousOn (r k) (Icc 0 1))
    (hrT : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, r k t ^ 2 * S.du (γ k t) = fderiv ℂ (thetaWithCharacteristic τ
      (fun k => m k / 2) fun k => n k / 2) 0 fun j => η j (γ k t))
    {E : Fin N → ℝ → Fin N → ℝ → ℂ}
    (hE : ∀ k s l t, E k s l t = thetaWithCharacteristic τ (fun k => m k / 2) (fun k => n k / 2)
      (abelLift η a (γ k) s - abelLift η a (γ l) t) / (r k s * r l t)) :
    primeFactor S γ = (∏ k, ∏ l ∈ Finset.Ioi k,
      E k 1 l 1 * E k 0 l 0 / (E k 1 l 0 * E k 0 l 1)) / ∏ k, E k 1 k 0 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hr0 : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, r k t ≠ 0 := fun k t ht h2 => hT k t ht (by
    rw [← hrT k t ht, h2, zero_pow two_ne_zero, zero_mul])
  have hik : ∀ k, InjOn (γ k) (Icc 0 1) := fun k s hs t ht hst =>
    congrArg Prod.snd (@hi (k, s) ⟨mem_univ _, hs⟩ (k, t) ⟨mem_univ _, ht⟩ hst)
  rw [div_eq_mul_inv, ← Finset.prod_inv_distrib]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun l hl => ?_)
    (Finset.prod_congr rfl fun k _ => ?_)
  · have hkl : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ k s ≠ γ l t := fun s hs t ht hst =>
      (Finset.mem_Ioi.1 hl).ne (congrArg Prod.fst
        (@hi (k, s) ⟨mem_univ _, hs⟩ (l, t) ⟨mem_univ _, ht⟩ hst))
    rw [iteratedIntegral_pair, ha.exp_integral_kernel h S.isNormalised
      (thetaWithCharacteristic_neg τ hmn) (hγ k) (hγ l) (hT k) (hT l) hkl]
    have h2 := hr0 k 0 h0
    have h3 := hr0 k 1 h1
    have h4 := hr0 l 0 h0
    have h5 := hr0 l 1 h1
    simp only [hE]
    field_simp
  · rw [hE, limUnder_inversePrimeForm_eq (hγ k) (hik k) (hd k) (hu k),
      inversePrimeForm_eq S h ha hmn (hγ k) (hik k) (hd k) (hu k) (hT k) (hr k) (hrT k), inv_div,
      mul_comm (r k 0)]

end TopologicalRecursion

end
