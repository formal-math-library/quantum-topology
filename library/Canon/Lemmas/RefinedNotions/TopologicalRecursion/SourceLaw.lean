/-
Special geometry fixes the factor in the recursion kernel.
-/
import Canon.Lemmas.RefinedNotions.TopologicalRecursion.ArctanFamily
import Canon.Lemmas.RefinedNotions.TopologicalRecursion.SourceForms

/-!
# Special geometry and the factor in the recursion kernel

Borot and Eynard, p. 22: if the form `v du` of a family of spectral curves changes by the integral
of the Bergman kernel over a chain, then each form `ω^h_n` changes, at fixed values of `u`, by the
integral of `ω^h_(n+1)` over this chain.  For the Bergman kernel `ω^0_2` this law holds if the
recursion kernel has the factor `1/2`, and with no other factor.

## Main definition

* `RefinedNotions.TopologicalRecursion.HasSpecialGeometry`: this law for all families of curves.

## Main results

* `RefinedNotions.TopologicalRecursion.IsRecursive.hasDerivAt_movedBergman`: the law for the forms of
  the recursion with the factor `1/2`.
* `RefinedNotions.TopologicalRecursion.IsRecursive.hasDerivAt_movedBergman_iff`: in a family in which
  the Bergman kernel changes it holds for no other factor.
* `RefinedNotions.TopologicalRecursion.exists_deriv_movedBergman_ne_zero`: there is such a family.
* `RefinedNotions.TopologicalRecursion.hasSpecialGeometry_iff`: so the law for all families fixes the
  factor.
-/

noncomputable section

open TopologicalRecursion EynardOrantin
open scoped Manifold

namespace RefinedNotions.TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {g d : ℕ} {x ℓ : X → ℂ} {A B : Fin g → ℝ → X} {S : SpectralCurve x ℓ A B d}
  {c : ℂ} {ω : (h n : ℕ) → (Fin n → X) → ℂ} {x' ℓ' : ℂ → X → ℂ} {n : ℕ} {γ : Fin n → ℝ → X}
  {p q : X} {φ ψ : ℂ × ℂ → ℂ}

/-- The integrals of the form `ω^0_3` of the recursion with the factor `c`. -/
theorem IsRecursive.sum_integralAlong_eq (hω : IsRecursive S c ω) (hS : IsDeformation S x' ℓ' γ)
    (hp : p ∉ S.ramification) (hq : q ∉ S.ramification) :
    ∑ k, integralAlong (fun r => ω 0 3 ![r, p, q]) (γ k) =
      -2 * c * ∑ k, integralAlong (fun r => S.form 0 3 ![r, p, q]) (γ k) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integralAlong, integralAlong, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  have h := hω.eq_pow_mul (h := 0) (n := 2) (by norm_num) (p := ![γ k t, p, q])
    (Fin.forall_fin_succ.2 ⟨hS.notMem k t ht, Fin.forall_fin_two.2 ⟨hp, hq⟩⟩)
  simp only [h]
  ring

/-- **Special geometry as on p. 22**, for the forms of the recursion with the factor `1/2`: at fixed
values of `u` the derivative of the Bergman kernel is the integral of `ω^0_3` over the chain. -/
theorem IsRecursive.hasDerivAt_movedBergman (hω : IsRecursive S (1 / 2) ω)
    (hS : IsDeformation S x' ℓ' γ) (hpq : p ≠ q) (hp : p ∉ S.ramification)
    (hq : q ∉ S.ramification) (hφ : IsFlow x' p φ) (hψ : IsFlow x' q ψ) :
    HasDerivAt (movedBergman S p q φ ψ)
      (∑ k, integralAlong (fun r => ω 0 3 ![r, p, q]) (γ k)) 0 := by
  refine (hS.hasDerivAt hpq hp hq hφ hψ).congr_deriv ?_
  rw [hω.sum_integralAlong_eq hS hp hq]
  ring

/-- **The law fixes the factor** in the recursion kernel: in a family in which the Bergman kernel
changes it holds for the factor `1/2` only. -/
theorem IsRecursive.hasDerivAt_movedBergman_iff (hω : IsRecursive S c ω)
    (hS : IsDeformation S x' ℓ' γ) (hpq : p ≠ q) (hp : p ∉ S.ramification)
    (hq : q ∉ S.ramification) (hφ : IsFlow x' p φ) (hψ : IsFlow x' q ψ)
    (h0 : deriv (movedBergman S p q φ ψ) 0 ≠ 0) :
    HasDerivAt (movedBergman S p q φ ψ)
      (∑ k, integralAlong (fun r => ω 0 3 ![r, p, q]) (γ k)) 0 ↔ c = 1 / 2 := by
  refine ⟨fun h => ?_, fun h => (h ▸ hω).hasDerivAt_movedBergman hS hpq hp hq hφ hψ⟩
  have h1 := hS.hasDerivAt hpq hp hq hφ hψ
  have h2 := h.unique h1
  rw [hω.sum_integralAlong_eq hS hp hq] at h2
  rw [h1.deriv, neg_ne_zero] at h0
  refine mul_right_cancel₀ h0 ?_
  linear_combination -1 / 2 * h2

/-- The recursion with the factor `c` in its kernel obeys special geometry for the Bergman kernel
`ω^0_2`, as the page states it: for all families of spectral curves the derivative of this kernel,
at fixed values of `u`, is the integral of `ω^0_3` over the chain whose integral of the Bergman
kernel is the change of `v du`.

See more: borot-eynard-all-order-asymptotics p.22
Convention: the law of the page is for all `ω^h_n`, this is the part for `h = 0`, `n = 2`. -/
def HasSpecialGeometry (c : ℂ) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
    [ConnectedSpace X] (g d n : ℕ) (A B : Fin g → ℝ → X) (x ℓ : X → ℂ) (S : SpectralCurve x ℓ A B d)
    (ω : (h n : ℕ) → (Fin n → X) → ℂ) (x' ℓ' : ℂ → X → ℂ) (γ : Fin n → ℝ → X) (p q : X)
    (φ ψ : ℂ × ℂ → ℂ), IsRecursive S c ω → IsDeformation S x' ℓ' γ → p ≠ q → p ∉ S.ramification →
      q ∉ S.ramification → IsFlow x' p φ → IsFlow x' q ψ → HasDerivAt (movedBergman S p q φ ψ)
        (∑ k, integralAlong (fun r => ω 0 3 ![r, p, q]) (γ k)) 0

/-- A family in which the Bergman kernel changes fixes the factor. -/
theorem HasSpecialGeometry.eq_half (h : HasSpecialGeometry c) {X : Type} [TopologicalSpace X]
    [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] {A B : Fin g → ℝ → X}
    {x ℓ : X → ℂ} {S : SpectralCurve x ℓ A B d} {x' ℓ' : ℂ → X → ℂ} {γ : Fin n → ℝ → X} {p q : X}
    (hS : IsDeformation S x' ℓ' γ) (hpq : p ≠ q) (hp : p ∉ S.ramification)
    (hq : q ∉ S.ramification) (hφ : IsFlow x' p φ) (hψ : IsFlow x' q ψ)
    (h0 : deriv (movedBergman S p q φ ψ) 0 ≠ 0) : c = 1 / 2 := by
  obtain ⟨ω, hω⟩ : ∃ ω, IsRecursive S c ω := ⟨_, isRecursive S c⟩
  exact (hω.hasDerivAt_movedBergman_iff hS hpq hp hq hφ hψ h0).1
    (h X g d n A B x ℓ S ω x' ℓ' γ p q φ ψ hω hS hpq hp hq hφ hψ)

section Example

open ArctanFamily FurtherTheory FurtherNotions.ArctanSegment Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- There is a family in which the Bergman kernel changes: on the curve with `u = i arctan s²` and
`v = -2i arctan s` a constant is added to `u`. -/
theorem exists_deriv_movedBergman_ne_zero {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) {s s' : ℂ}
    (hs : s ≠ 0) (hs' : s' ≠ 0) (h : s ≠ s') (h1 : (s * s') ^ 2 ≠ 1) :
    let k : ℂ := (a - a⁻¹ : ℝ) * Complex.I
    IsDeformation ArctanCurve.curve (turn k) (fun _ => ArctanCurve.ℓ) ![segment a a⁻¹] ∧
      IsFlow (turn k) (s : OnePoint ℂ) (flow k) ∧ IsFlow (turn k) (s' : OnePoint ℂ) (flow k) ∧
      deriv (movedBergman ArctanCurve.curve (s : OnePoint ℂ) (s' : OnePoint ℂ) (flow k) (flow k))
        0 ≠ 0 := by
  intro k
  have h2 := isDeformation_turn ha
  refine ⟨h2, isFlow_flow k hs, isFlow_flow k hs', ?_⟩
  rw [(h2.hasDerivAt (by simpa using h) (coe_notMem_ramification hs) (coe_notMem_ramification hs')
    (isFlow_flow k hs) (isFlow_flow k hs')).deriv, Fin.sum_univ_one, Matrix.cons_val_zero,
    integralAlong_form_zero_three ha hs hs']
  have h3 : ((a⁻¹ : ℝ) : ℂ) - a ≠ 0 := fun h => ha1 (by
    have h4 : a⁻¹ = a := by exact_mod_cast sub_eq_zero.1 h
    nlinarith [mul_inv_cancel₀ ha.ne'])
  have h4 : ((s * s') ^ 2)⁻¹ - 1 ≠ 0 := fun h => h1 (by simpa using sub_eq_zero.1 h)
  exact neg_ne_zero.2 (div_ne_zero (mul_ne_zero h3 h4) (by norm_num))

/-- **Special geometry holds for the factor `1/2` in the recursion kernel and for no other.** -/
theorem hasSpecialGeometry_iff : HasSpecialGeometry c ↔ c = 1 / 2 := by
  constructor
  · intro h
    obtain ⟨s, s', hs, hs', hne, h1⟩ : ∃ s s' : ℂ, s ≠ 0 ∧ s' ≠ 0 ∧ s ≠ s' ∧ (s * s') ^ 2 ≠ 1 :=
      ⟨1, 2, by norm_num⟩
    obtain ⟨h2, h3, h4, h5⟩ := exists_deriv_movedBergman_ne_zero two_pos (by norm_num) hs hs' hne h1
    exact h.eq_half h2 (by simpa using hne) (coe_notMem_ramification hs)
      (coe_notMem_ramification hs') h3 h4 h5
  · rintro rfl X _ _ _ _ _ g d n A B x ℓ S ω x' ℓ' γ p q φ ψ hω hS hpq hp hq hφ hψ
    exact hω.hasDerivAt_movedBergman hS hpq hp hq hφ hψ

end Example

end RefinedNotions.TopologicalRecursion

end
