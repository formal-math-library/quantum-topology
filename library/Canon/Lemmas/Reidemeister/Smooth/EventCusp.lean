/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Reidemeister.Smooth.LocalCusp
import Canon.Lemmas.Reidemeister.Smooth.MovingCurve

/-!
# The cusp of a moving curve in a plane with an area form

`Reidemeister.Smooth.exists_local_cusp_signed` describes a nondegenerate cusp of a moving curve
in the coordinate plane with its determinant.  Here the same description is obtained for a
moving curve in any real plane with an area form, by carrying the curve to the coordinate plane
along a linear isomorphism: two area forms on a plane are proportional, so all conditions and
conclusions translate.

## Main results

* `Reidemeister.Smooth.IsAreaForm.exists_apply_map_eq_mul`: along an injective linear map between
  two planes, the area form of the target is a nonzero multiple of the area form of the source.
* `Reidemeister.Smooth.exists_cusp`: the local form of a nondegenerate cusp of a moving curve in
  a plane with an area form.
-/

open scoped Topology ContDiff
open Set Filter Module
open Diagram (planeDet)

namespace Reidemeister.Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E →L[ℝ] E →L[ℝ] ℝ}

/-- Along an injective linear map `L` from a plane with area form `A` to a plane with area form
`B`, the form `B` is a nonzero constant multiple of `A`. -/
theorem IsAreaForm.exists_apply_map_eq_mul (hA : IsAreaForm A) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {B : F →L[ℝ] F →L[ℝ] ℝ} (hB : IsAreaForm B)
    (L : E →L[ℝ] F) (hL : Function.Injective L) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ x y, B (L x) (L y) = c * A x y := by
  obtain ⟨u₀, v₀, h₀⟩ := hA.exists_ne
  have hli : LinearIndependent ℝ ![L u₀, L v₀] := by
    have h1 := hA.linearIndependent h₀
    rw [LinearIndependent.pair_iff] at h1 ⊢
    intro a b hab
    refine h1 a b (hL ?_)
    rw [map_add, map_smul, map_smul, hab, map_zero]
  have hB₀ : B (L u₀) (L v₀) ≠ 0 := hB.apply_ne_zero_iff.2 hli
  refine ⟨B (L u₀) (L v₀) / A u₀ v₀, div_ne_zero hB₀ h₀, fun x y => ?_⟩
  have hx := hA.eq_smul_add_smul h₀ x
  have hy := hA.eq_smul_add_smul h₀ y
  generalize A x v₀ / A u₀ v₀ = a at hx
  generalize A u₀ x / A u₀ v₀ = b at hx
  generalize A y v₀ / A u₀ v₀ = c at hy
  generalize A u₀ y / A u₀ v₀ = d at hy
  have hAxy : A x y = (a * d - b * c) * A u₀ v₀ := by
    rw [hx, hy]
    simp only [map_add, map_smul, add_apply, smul_apply,
      hA.self, smul_eq_mul, mul_zero, add_zero, zero_add]
    rw [hA.swap v₀ u₀]
    ring
  have hBxy : B (L x) (L y) = (a * d - b * c) * B (L u₀) (L v₀) := by
    rw [hx, hy]
    simp only [map_add, map_smul, add_apply, smul_apply,
      hB.self, smul_eq_mul, mul_zero, add_zero, zero_add]
    rw [hB.swap (L v₀) (L u₀)]
    ring
  rw [hBxy, hAxy]
  field_simp

/-- A continuous linear map commutes with the derivative of a differentiable curve. -/
theorem deriv_clm_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {f : ℝ → E} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    deriv (fun τ => L (f τ)) t = L (deriv f t) :=
  (L.hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt).deriv

/-- A continuous linear map commutes with the iterated derivatives of a smooth curve. -/
theorem iteratedDeriv_clm_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (n : ℕ) {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    iteratedDeriv n (fun τ => L (f τ)) t = L (iteratedDeriv n f t) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
    have h1 : deriv (fun τ => L (f τ)) = fun τ => L (deriv f τ) :=
      funext fun τ => deriv_clm_comp L (hdiff τ)
    rw [iteratedDeriv_succ', iteratedDeriv_succ', h1]
    exact ih ((contDiff_infty_iff_deriv.1 hf).2)

/-- **The cusp in a plane with an area form.**  Let `γ` be a jointly smooth moving curve in a
plane with area form `A` such that the velocity of `γ s₀` vanishes at `t₀`, the derivative of the
velocity map is injective there, and the second and third derivatives of `γ s₀` at `t₀` span the
plane.  Then there is a nonzero `κ` such that in every small window round `t₀` and for all times
`s` close to `s₀`: the velocity of `γ s` vanishes in the window only for `s = s₀`, at `t₀`; the
curve `γ s` is injective on the window when `κ * (s - s₀) ≤ 0`; and when `0 < κ * (s - s₀)` it
has exactly one double point in the window, which is transversal. -/
theorem exists_cusp (hA : IsAreaForm A) {γ : ℝ → ℝ → E}
    (hγ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 p.2) {s₀ t₀ : ℝ}
    (h0 : deriv (γ s₀) t₀ = 0)
    (hnd : Function.Injective (fderiv ℝ (cuspMap γ) (s₀, t₀)))
    (h23 : A (iteratedDeriv 2 (γ s₀) t₀) (iteratedDeriv 3 (γ s₀) t₀) ≠ 0) :
    ∃ κ : ℝ, κ ≠ 0 ∧ ∀ δ₀ > 0, ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ ε > 0,
      (∀ s t, |s - s₀| < ε → |t - t₀| ≤ δ → deriv (γ s) t = 0 → s = s₀ ∧ t = t₀) ∧
      (∀ s, |s - s₀| < ε → κ * (s - s₀) ≤ 0 → InjOn (γ s) (Icc (t₀ - δ) (t₀ + δ))) ∧
      ∀ s, |s - s₀| < ε → 0 < κ * (s - s₀) →
        ∃ a b, t₀ - δ < a ∧ a < b ∧ b < t₀ + δ ∧ γ s a = γ s b ∧
          A (deriv (γ s) a) (deriv (γ s) b) ≠ 0 ∧
          ∀ x ∈ Icc (t₀ - δ) (t₀ + δ), ∀ y ∈ Icc (t₀ - δ) (t₀ + δ), x < y → γ s x = γ s y →
            x = a ∧ y = b := by
  have hfin := hA.finiteDimensional
  -- carry the curve to the coordinate plane along a linear isomorphism
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hA.finrank_eq, finrank_euclideanSpace_fin])
  obtain ⟨c₀, hc₀, hc⟩ := hA.exists_apply_map_eq_mul isAreaForm_planeDetL
    (L : E →L[ℝ] EuclideanSpace ℝ (Fin 2)) L.injective
  have hdet : ∀ x y, planeDet (L x) (L y) = c₀ * A x y := fun x y => by
    rw [← planeDetL_apply]
    exact hc x y
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ → ℝ → EuclideanSpace ℝ (Fin 2), c = fun u t => L (γ u t) :=
    ⟨_, rfl⟩
  have hcs : ContDiff ℝ ∞ (Function.uncurry c) := by
    have : Function.uncurry c = fun p : ℝ × ℝ => L (γ p.1 p.2) := by
      rw [hcdef]
      rfl
    rw [this]
    exact L.contDiff.comp hγ
  have hγs : ∀ u, ContDiff ℝ ∞ (γ u) := contDiff_moving_right hγ
  have hd : ∀ u t, deriv (c u) t = L (deriv (γ u) t) := by
    intro u t
    rw [hcdef]
    exact deriv_clm_comp (L : E →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (((hγs u).differentiable (by simp)) t)
  have hi : ∀ n u t, iteratedDeriv n (c u) t = L (iteratedDeriv n (γ u) t) := by
    intro n u t
    rw [hcdef]
    exact iteratedDeriv_clm_comp (L : E →L[ℝ] EuclideanSpace ℝ (Fin 2)) n (hγs u) t
  -- the velocity as a moving curve
  have hγ' : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (γ p.1) p.2 := contDiff_deriv_moving hγ
  have hvel : Differentiable ℝ fun u => deriv (γ u) t₀ :=
    (hγ'.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
  have hw : deriv (fun u => deriv (c u) t₀) s₀ = L (deriv (fun u => deriv (γ u) t₀) s₀) := by
    have : (fun u => deriv (c u) t₀) = fun u => L (deriv (γ u) t₀) := funext fun u => hd u t₀
    rw [this]
    exact deriv_clm_comp (L : E →L[ℝ] EuclideanSpace ℝ (Fin 2)) (hvel s₀)
  -- the two nondegeneracy conditions
  have hA1 : A (deriv (fun u => deriv (γ u) t₀) s₀) (iteratedDeriv 2 (γ s₀) t₀) ≠ 0 := by
    rw [hA.apply_ne_zero_iff, LinearIndependent.pair_iff]
    intro a b hab
    have h1 := fderiv_moving_apply' (γ := fun s t => deriv (γ s) t) hγ' s₀ t₀ a b
    have h2 : deriv (fun t => deriv (γ s₀) t) t₀ = iteratedDeriv 2 (γ s₀) t₀ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h3 : fderiv ℝ (cuspMap γ) (s₀, t₀) (a, b) = 0 := by
      have : cuspMap γ = fun p : ℝ × ℝ => deriv (γ p.1) p.2 := rfl
      rw [this, h1, h2]
      exact hab
    have h4 := hnd (h3.trans (map_zero _).symm)
    exact ⟨congrArg Prod.fst h4, congrArg Prod.snd h4⟩
  have h0' : deriv (c s₀) t₀ = 0 := by rw [hd, h0, map_zero]
  have hnd' : planeDet (deriv (fun u => deriv (c u) t₀) s₀) (iteratedDeriv 2 (c s₀) t₀) ≠ 0 := by
    rw [hw, hi, hdet]
    exact mul_ne_zero hc₀ hA1
  have hcusp' : planeDet (iteratedDeriv 2 (c s₀) t₀) (iteratedDeriv 3 (c s₀) t₀) ≠ 0 := by
    rw [hi, hi, hdet]
    exact mul_ne_zero hc₀ h23
  have hsigned := exists_local_cusp_signed hcs h0' hnd' hcusp'
  have hκ := mul_ne_zero hnd' hcusp'
  generalize planeDet (deriv (fun u => deriv (c u) t₀) s₀) (iteratedDeriv 2 (c s₀) t₀) *
    planeDet (iteratedDeriv 2 (c s₀) t₀) (iteratedDeriv 3 (c s₀) t₀) = κ at hsigned hκ
  refine ⟨κ, hκ, fun δ₀ hδ₀ => ?_⟩
  obtain ⟨ρ, hρ, hρ', δ, hδ, H1, H2, H3⟩ := hsigned δ₀ hδ₀
  have hcu : ∀ u t, c u t = L (γ u t) := fun u t => by rw [hcdef]
  refine ⟨ρ, hρ, hρ', δ, hδ, ?_, ?_, ?_⟩
  · intro s t hs ht hz
    refine H1 s t hs ?_ (by rw [hd, hz, map_zero])
    rw [abs_le] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro s hs hκs x hx y hy hxy
    exact H2 s hs hκs hx hy (by rw [hcu, hcu, hxy])
  · intro s hs hκs
    obtain ⟨a, b, h1, h2, h3, h4, h5, h6⟩ := H3 s hs hκs
    refine ⟨a, b, h1, h2, h3, L.injective (by rw [← hcu, ← hcu, h4]), ?_, ?_⟩
    · have h7 := left_ne_zero_of_mul (ne_of_lt h5)
      rw [hd, hd, hdet] at h7
      exact right_ne_zero_of_mul h7
    · intro x hx y hy hxy hγxy
      exact h6 x hx y hy hxy (by rw [hcu, hcu, hγxy])

end Reidemeister.Smooth
