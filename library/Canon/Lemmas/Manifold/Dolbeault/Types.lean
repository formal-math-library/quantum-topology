/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.Dolbeault.LeibnizAnyType

/-!
# The operator `∂̄` and the types of forms

A form on a complex manifold is of type `(p, q)` when multiplying all arguments by a complex number
`c` multiplies its value by `c ^ p` and by the `q`-th power of the conjugate of `c`.  The exterior
derivative of such a form is the sum of a form of type `(p + 1, q)` and one of type `(p, q + 1)`,
and `∂̄` gives the second one.

## Main results

* `Manifold.dolbeault_eq_iff`
-/

open scoped Manifold ContDiff ComplexConjugate
open Complex (I)

set_option maxSynthPendingDepth 3

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {p q r : ℕ}

/-- Antisymmetrising a linear family of forms of type `(p, q)` gives the sum of a form of type
`(p + 1, q)` and one of type `(p, q + 1)`. -/
theorem exists_alternatizeUncurryFin_eq_add {L : E →L[ℝ] E [⋀^Fin r]→L[ℝ] ℂ}
    (h : ∀ u (c : ℂ) v, L u (fun i => c • v i) = c ^ p * conj c ^ q * L u v) :
    ∃ a b : E [⋀^Fin (r + 1)]→L[ℝ] ℂ, ContinuousAlternatingMap.alternatizeUncurryFin L = a + b ∧
      (∀ (c : ℂ) v, a (fun i => c • v i) = c ^ (p + 1) * conj c ^ q * a v) ∧
      ∀ (c : ℂ) v, b (fun i => c • v i) = c ^ p * conj c ^ (q + 1) * b v := by
  let J : E →L[ℝ] E := (I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
  let A : E →L[ℝ] E [⋀^Fin r]→L[ℝ] ℂ := (2 : ℂ)⁻¹ • (L - I • L ∘L J)
  let B : E →L[ℝ] E [⋀^Fin r]→L[ℝ] ℂ := (2 : ℂ)⁻¹ • (L + I • L ∘L J)
  have hL (c : ℂ) (u : E) (w : Fin r → E) : L (c • u) w = c.re * L u w + c.im * L (I • u) w := by
    have e : c • u = c.re • u + c.im • I • u := by
      rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
    rw [e, map_add, map_smul, map_smul]
    simp
  have hA (u : E) (c : ℂ) (w : Fin r → E) :
      A (c • u) (fun i => c • w i) = c ^ (p + 1) * conj c ^ q * A u w := by
    change (2 : ℂ)⁻¹ * (L (c • u) (fun i => c • w i) - I * L (I • c • u) fun i => c • w i) =
      c ^ (p + 1) * conj c ^ q * ((2 : ℂ)⁻¹ * (L u w - I * L (I • u) w))
    rw [smul_smul, h, h, hL, hL (I * c), Complex.I_mul_re, Complex.I_mul_im]
    push_cast
    linear_combination (c ^ p * conj c ^ q * (2 : ℂ)⁻¹ * (L u w - I * L (I • u) w)) *
      Complex.re_add_im c + (c ^ p * conj c ^ q * (2 : ℂ)⁻¹ * c.im * L (I • u) w) * Complex.I_mul_I
  have hB (u : E) (c : ℂ) (w : Fin r → E) :
      B (c • u) (fun i => c • w i) = c ^ p * conj c ^ (q + 1) * B u w := by
    change (2 : ℂ)⁻¹ * (L (c • u) (fun i => c • w i) + I * L (I • c • u) fun i => c • w i) =
      c ^ p * conj c ^ (q + 1) * ((2 : ℂ)⁻¹ * (L u w + I * L (I • u) w))
    have hc : (c.re : ℂ) - c.im * I = conj c := Complex.ext (by simp) (by simp)
    rw [smul_smul, h, h, hL, hL (I * c), Complex.I_mul_re, Complex.I_mul_im]
    push_cast
    linear_combination (c ^ p * conj c ^ q * (2 : ℂ)⁻¹ * (L u w + I * L (I • u) w)) * hc +
      (c ^ p * conj c ^ q * (2 : ℂ)⁻¹ * c.im * L (I • u) w) * Complex.I_mul_I
  refine ⟨.alternatizeUncurryFin A, .alternatizeUncurryFin B, ?_, fun c v => ?_, fun c v => ?_⟩
  · rw [← ContinuousAlternatingMap.alternatizeUncurryFin_add]
    congr 1
    ext u w
    change L u w = (2 : ℂ)⁻¹ * (L u w - I * L (I • u) w) + (2 : ℂ)⁻¹ * (L u w + I * L (I • u) w)
    ring
  · simp only [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ =>
      (congrArg ((-1) ^ (i : ℕ) • ·) (hA (v i) c (i.removeNth v))).trans (mul_smul_comm _ _ _).symm
  · simp only [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ =>
      (congrArg ((-1) ^ (i : ℕ) • ·) (hB (v i) c (i.removeNth v))).trans (mul_smul_comm _ _ _).symm

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

/-- The exterior derivative of a form of type `(p, q)` is the sum of a form of type `(p + 1, q)` and
one of type `(p, q + 1)`. -/
theorem exists_extDeriv_eq_add_of_type {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin r]→L[ℝ] ℂ}
    (hη : IsSmoothForm 𝓘(ℝ, E) η)
    (h : ∀ (x : X) (c : ℂ) (v : Fin r → E), η x (fun i => c • v i) = c ^ p * conj c ^ q * η x v)
    (x : X) : ∃ a b : E [⋀^Fin (r + 1)]→L[ℝ] ℂ, extDeriv 𝓘(ℝ, E) η x = a + b ∧
      (∀ (c : ℂ) v, a (fun i => c • v i) = c ^ (p + 1) * conj c ^ q * a v) ∧
      ∀ (c : ℂ) v, b (fun i => c • v i) = c ^ p * conj c ^ (q + 1) * b v := by
  refine exists_alternatizeUncurryFin_eq_add fun u c v => ?_
  let R : (E [⋀^Fin r]→L[ℝ] ℂ) →L[ℝ] E [⋀^Fin r]→L[ℝ] ℂ :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM
      ((c • ContinuousLinearMap.id ℂ E).restrictScalars ℝ)
  have hr : rotateForm c η = (c ^ p * conj c ^ q) • η :=
    funext fun y => ContinuousAlternatingMap.ext (M := E) fun w => h y c w
  have hu : UniqueDiffWithinAt ℝ (Set.range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) x x) :=
    (𝓘(ℝ, E)).uniqueDiffOn _ (Set.mem_range_self _)
  have hF := (hη.differentiableWithinAt x).hasFDerivWithinAt
  have he : (c ^ p * conj c ^ q) • formInChartB 𝓘(ℝ, E) x η
      =ᶠ[nhdsWithin (extChartAt 𝓘(ℝ, E) x x) (Set.range 𝓘(ℝ, E))]
        R ∘ formInChartB 𝓘(ℝ, E) x η :=
    Filter.eventually_of_mem (extChartAt_target_mem_nhdsWithin x) fun y hy =>
      ((Supplements.Dolbeault.formInChartB_rotateForm c η x hy).symm.trans
        (congrArg (formInChartB 𝓘(ℝ, E) x · y) hr)).symm
  exact DFunLike.congr_fun (DFunLike.congr_fun (hu.eq
    (HasFDerivWithinAt.congr_of_eventuallyEq (R.hasFDerivAt.comp_hasFDerivWithinAt _ hF) he
      (he.eq_of_nhdsWithin (Set.mem_range_self _))) (hF.const_smul (c ^ p * conj c ^ q))) u) v

/-- **`∂̄` is the component of type `(p, q + 1)` of the exterior derivative**: for a smooth form `η`
of type `(p, q)`, at each point `∂̄η` is the only form of type `(p, q + 1)` that differs from `dη`
by a form of type `(p + 1, q)`. -/
theorem dolbeault_eq_iff {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin r]→L[ℝ] ℂ}
    (hη : IsSmoothForm 𝓘(ℝ, E) η)
    (h : ∀ (x : X) (c : ℂ) (v : Fin r → E), η x (fun i => c • v i) = c ^ p * conj c ^ q * η x v)
    (x : X) (b : E [⋀^Fin (r + 1)]→L[ℝ] ℂ) :
    dolbeault η x = b ↔
      (∀ (c : ℂ) v, b (fun i => c • v i) = c ^ p * conj c ^ (q + 1) * b v) ∧
        ∀ (c : ℂ) (v : Fin (r + 1) → E),
          extDeriv 𝓘(ℝ, E) η x (fun i => c • v i) - b (fun i => c • v i) =
            c ^ (p + 1) * conj c ^ q * (extDeriv 𝓘(ℝ, E) η x v - b v) := by
  obtain ⟨a, b', hab, ha, hb'⟩ := exists_extDeriv_eq_add_of_type hη h x
  have hr : rotateForm (-I) η = ((-I) ^ p * I ^ q) • η :=
    funext fun y => ContinuousAlternatingMap.ext (M := E) fun w =>
      (h y (-I) w).trans (by rw [map_neg, Complex.conj_I, neg_neg]; rfl)
  have hd : dolbeault η x = b' := by
    refine ContinuousAlternatingMap.ext (M := E) fun v => ?_
    change (2 : ℂ)⁻¹ * (extDeriv 𝓘(ℝ, E) η x v +
      I * extDeriv 𝓘(ℝ, E) (rotateForm (-I) η) x (fun l => I • v l)) = b' v
    rw [hr, extDeriv_complex_smul _ hη, hab]
    change (2 : ℂ)⁻¹ * ((a v + b' v) + I * ((-I) ^ p * I ^ q *
      (a (fun l => I • v l) + b' fun l => I • v l))) = b' v
    rw [ha, hb']
    have hp : (-I) ^ p * I ^ p = 1 := by rw [← mul_pow]; simp
    have hq : I ^ q * (-I) ^ q = 1 := by rw [← mul_pow]; simp
    simp only [Complex.conj_I]
    linear_combination (2⁻¹ * (a v - b' v) * (I * I) * (I ^ q * (-I) ^ q)) * hp +
      (2⁻¹ * (a v - b' v) * (I * I)) * hq + (2⁻¹ * (a v - b' v)) * Complex.I_mul_I
  have hs (v : Fin (r + 1) → E) : extDeriv 𝓘(ℝ, E) η x v = a v + b' v := DFunLike.congr_fun hab v
  simp only [hd, hs]
  refine ⟨?_, fun ⟨hb, hab'⟩ => ContinuousAlternatingMap.ext fun v => ?_⟩
  · rintro rfl
    exact ⟨hb', fun c v => by simp only [ha, add_sub_cancel_right]⟩
  · have h1 := hab' I v
    rw [ha, hb', hb, Complex.conj_I] at h1
    have h2 : (I ^ p * (-I) ^ q) * (2 * I) * (b' v - b v) = 0 := by
      linear_combination -h1
    simpa [sub_eq_zero] using h2

end Manifold
