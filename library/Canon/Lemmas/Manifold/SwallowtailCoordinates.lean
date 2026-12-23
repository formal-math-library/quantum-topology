/-
The swallowtail and the coordinates compatible with the projections of its target.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Swallowtails and the projections of the target

The swallowtail `(c x₀⁴ + x₁ x₀ + d x₂ x₀², x₁, x₂)` stays a swallowtail if its parameter `x₂` is
replaced by `x₂ + a x₁`. This changes its position with respect to the projections
`(y₀, y₁, y₂) ↦ (y₁, y₂) ↦ y₂` of the target, and coordinates of the target compatible with the
projections do not undo it.

## Main results

* `ComplementaryLemmas.eq_zero_of_swallowtail_normalForm`: they do only if `a = 0`.
-/

open Filter Asymptotics Set
open scoped Topology ContDiff

namespace ComplementaryLemmas

/-- Let `ψ` be coordinates of the target compatible with the projections that forget the first
coordinates one after the other, and `g` centred coordinates of the source. They bring the
swallowtail `(c x₀⁴ + x₁ x₀ + d (x₂ + a x₁) x₀², x₁, x₂)` to the form
`(c' x₀⁴ + x₁ x₀ + d' x₂ x₀², x₁, x₂)` only if `a = 0`. -/
theorem eq_zero_of_swallowtail_normalForm {a c d c' d' : ℝ} (hd : d ≠ 0) (hc' : c' ≠ 0)
    {ψ g : (Fin 3 → ℝ) → Fin 3 → ℝ} (hψ : ContDiffAt ℝ 2 ψ 0) (hg : ContDiffAt ℝ 1 g 0)
    (hg₀ : g 0 = 0) {V : Set (Fin 3 → ℝ)} (hV : V ∈ 𝓝 0) (hinj : InjOn g V)
    (hψ₁ : ∀ y y' : Fin 3 → ℝ, y 1 = y' 1 → y 2 = y' 2 → ψ y 1 = ψ y' 1)
    (hψ₂ : ∀ y y' : Fin 3 → ℝ, y 2 = y' 2 → ψ y 2 = ψ y' 2)
    (hψ₀ : fderiv ℝ ψ 0 (Pi.single 0 1) 0 ≠ 0)
    (h : ∀ᶠ x in 𝓝 (0 : Fin 3 → ℝ),
      ψ ![c * x 0 ^ 4 + x 1 * x 0 + d * (x 2 + a * x 1) * x 0 ^ 2, x 1, x 2] =
        ![c' * g x 0 ^ 4 + g x 1 * g x 0 + d' * g x 2 * g x 0 ^ 2, g x 1, g x 2]) : a = 0 := by
  have h₁ : ∀ᶠ x in 𝓝 (0 : Fin 3 → ℝ), g x 1 = ψ ![0, x 1, x 2] 1 := by
    filter_upwards [h] with x hx
    exact (congrFun hx 1).symm.trans (hψ₁ _ _ rfl rfl)
  have h₂ : ∀ᶠ x in 𝓝 (0 : Fin 3 → ℝ), g x 2 = ψ ![0, 0, x 2] 2 := by
    filter_upwards [h] with x hx
    exact (congrFun hx 2).symm.trans (hψ₂ _ _ rfl)
  have hz : (![0, 0, 0] : Fin 3 → ℝ) = 0 := by
    ext j
    fin_cases j <;> rfl
  have hψ₁' : ψ ![0, 0, 0] 1 = 0 := by simpa [hg₀] using h₁.self_of_nhds.symm
  have hψ₂' : ψ ![0, 0, 0] 2 = 0 := by simpa [hg₀] using h₂.self_of_nhds.symm
  have hX : Tendsto (fun x : ℝ => ![x, 0, 0]) (𝓝 0) (𝓝 (0 : Fin 3 → ℝ)) :=
    (by fun_prop : Continuous fun x : ℝ => (![x, 0, 0] : Fin 3 → ℝ)).tendsto' 0 0 hz
  have hX' : Tendsto (fun x : ℝ => ![-x, 0, 0]) (𝓝 0) (𝓝 (0 : Fin 3 → ℝ)) :=
    hX.comp (continuous_neg.tendsto' 0 0 neg_zero)
  -- near the first axis the equation has the form `ψ₀ = c' g₀⁴ + ψ₁ g₀`
  have hE : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ᶠ t in 𝓝 (0 : ℝ),
      ψ ![c * x ^ 4 + t * x + d * (a * t) * x ^ 2, t, 0] 0 =
        c' * g ![x, t, 0] 0 ^ 4 + ψ ![0, t, 0] 1 * g ![x, t, 0] 0 := by
    filter_upwards [hX.eventually (eventually_eventually_nhds.2 (h.and (h₁.and h₂)))] with x hx
    have ht : Tendsto (fun t : ℝ => ![x, t, 0]) (𝓝 0) (𝓝 ![x, 0, 0]) :=
      (by fun_prop : Continuous fun t : ℝ => (![x, t, 0] : Fin 3 → ℝ)).tendsto' _ _ rfl
    filter_upwards [ht.eventually hx] with t ⟨h₀, h₁, h₂⟩
    have h₀ := congrFun h₀ 0
    simp at h₀ h₁ h₂
    simp [h₀, h₁, h₂, hψ₂']
  -- the first coordinate of `g` is odd on the first axis
  have hodd : ∀ᶠ x in 𝓝 (0 : ℝ), g ![-x, 0, 0] 0 = - g ![x, 0, 0] 0 := by
    filter_upwards [hE, (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually hE,
      hX.eventually hV, hX'.eventually hV, hX.eventually h₁, hX'.eventually h₁, hX.eventually h₂,
      hX'.eventually h₂] with x e₀ e₀' hx hx' e₁ e₁' e₂ e₂'
    have e₀ := e₀.self_of_nhds
    have e₀' := e₀'.self_of_nhds
    simp [hψ₁', Even.neg_pow, show Even 4 by decide] at e₀ e₀'
    have h4 : g ![-x, 0, 0] 0 ^ 4 = g ![x, 0, 0] 0 ^ 4 :=
      (mul_left_cancel₀ hc' (e₀.symm.trans e₀')).symm
    rcases (pow_eq_pow_iff_cases.1 h4).resolve_left four_ne_zero with h | ⟨h, -⟩
    · have := congrFun (hinj hx' hx (by
        ext j
        fin_cases j
        exacts [h, e₁'.trans e₁.symm, e₂'.trans e₂.symm])) 0
      have hx : x = 0 := by
        have : -x = x := this
        linarith
      simp [hx, hz, hg₀]
    · exact h
  have hψd : ∀ᶠ x in 𝓝 (0 : ℝ), DifferentiableAt ℝ ψ ![c * x ^ 4, 0, 0] := by
    refine Tendsto.eventually (((by fun_prop : Continuous fun x : ℝ => (![c * x ^ 4, 0, 0] :
      Fin 3 → ℝ)).tendsto' 0 0 (by simp))) (p := fun y => DifferentiableAt ℝ ψ y) ?_
    filter_upwards [hψ.eventually (by simp)] with y hy
    exact hy.differentiableAt (by simp)
  have hgd : ∀ᶠ x in 𝓝 (0 : ℝ), DifferentiableAt ℝ g ![x, 0, 0] := by
    refine hX.eventually (p := fun y => DifferentiableAt ℝ g y) ?_
    filter_upwards [hg.eventually (by simp)] with y hy
    exact hy.differentiableAt (by simp)
  -- the derivative of the equation in the direction of the second axis
  have hD : ∀ᶠ x in 𝓝 (0 : ℝ),
      fderiv ℝ ψ ![c * x ^ 4, 0, 0] ![x + d * a * x ^ 2, 1, 0] 0 =
        4 * c' * g ![x, 0, 0] 0 ^ 3 * fderiv ℝ g ![x, 0, 0] (Pi.single 1 1) 0 +
          fderiv ℝ ψ 0 (Pi.single 1 1) 1 * g ![x, 0, 0] 0 := by
    filter_upwards [hE, hψd, hgd] with x hx hψx hgx
    have k₁ : HasDerivAt (fun t : ℝ => ![c * x ^ 4 + t * x + d * (a * t) * x ^ 2, t, 0])
        ![x + d * a * x ^ 2, 1, 0] 0 := by
      refine hasDerivAt_pi.2 fun j => ?_
      fin_cases j
      · exact ((((hasDerivAt_id (0 : ℝ)).mul_const x).const_add (c * x ^ 4)).add
          ((((hasDerivAt_id (0 : ℝ)).const_mul a).const_mul d).mul_const (x ^ 2))).congr_deriv
          (by simp)
      · exact hasDerivAt_id _
      · exact hasDerivAt_const _ _
    have k₂ (x : ℝ) : HasDerivAt (fun t : ℝ => ![x, t, 0]) (Pi.single 1 1) 0 := by
      refine hasDerivAt_pi.2 fun j => ?_
      fin_cases j
      · exact hasDerivAt_const _ _
      · exact hasDerivAt_id _
      · exact hasDerivAt_const _ _
    have l₁ := hasDerivAt_pi.1 (hψx.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) k₁ (by simp)) 0
    have l₂ := hasDerivAt_pi.1 (hgx.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (k₂ x) (by simp)) 0
    have l₃ := hasDerivAt_pi.1 ((hψ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) (k₂ 0) (by simp [hz])) 1
    have := l₁.unique ((((l₂.pow 4).const_mul c').add (l₃.mul l₂)).congr_of_eventuallyEq hx)
    rw [this]
    simp [hψ₁']
    ring
  have hv (r : ℝ) (L : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) :
      L ![r, 1, 0] 0 = r * L (Pi.single 0 1) 0 + L (Pi.single 1 1) 0 := by
    rw [show (![r, 1, 0] : Fin 3 → ℝ) = r • Pi.single 0 1 + Pi.single 1 1 by
      ext j; fin_cases j <;> simp]
    simp
  have hD₀ : fderiv ℝ ψ 0 (Pi.single 1 1) 0 = 0 := by
    simpa [hv, hz, hg₀] using hD.self_of_nhds
  have hsum : ∀ᶠ x in 𝓝 (0 : ℝ), d * a * fderiv ℝ ψ 0 (Pi.single 0 1) 0 * x ^ 2 =
      2 * c' * g ![x, 0, 0] 0 ^ 3 * (fderiv ℝ g ![x, 0, 0] (Pi.single 1 1) 0 -
        fderiv ℝ g ![-x, 0, 0] (Pi.single 1 1) 0) -
      (fderiv ℝ ψ ![c * x ^ 4, 0, 0] - fderiv ℝ ψ 0) (Pi.single 1 1) 0 -
      d * a * x ^ 2 * (fderiv ℝ ψ ![c * x ^ 4, 0, 0] - fderiv ℝ ψ 0) (Pi.single 0 1) 0 := by
    filter_upwards [hD, (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually hD, hodd] with
      x h₁ h₂ h₃
    rw [hv] at h₁ h₂
    rw [show (-x) ^ 4 = x ^ 4 by ring, h₃] at h₂
    simp [hD₀]
    linear_combination (h₁ + h₂) / 2
  have hp {f : ℝ → ℝ} : (fun x => (![f x, 0, 0] : Fin 3 → ℝ)) =O[𝓝 0] f := by
    refine isBigO_pi.2 fun j => ?_
    fin_cases j
    exacts [isBigO_refl _ _, isBigO_zero _ _, isBigO_zero _ _]
  have hgO : (fun x : ℝ => g ![x, 0, 0] 0) =O[𝓝 0] fun x => x := by
    have h := (hg.differentiableAt (by simp)).isBigO_sub.comp_tendsto hX
    simp only [Function.comp_def, hg₀, sub_zero] at h
    exact isBigO_pi.1 (h.trans hp) 0
  have hψO : (fun x : ℝ => fderiv ℝ ψ ![c * x ^ 4, 0, 0] - fderiv ℝ ψ 0) =O[𝓝 0]
      fun x => x ^ 4 := by
    have h := ((hψ.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).isBigO_sub.comp_tendsto
      ((by fun_prop : Continuous fun x : ℝ => (![c * x ^ 4, 0, 0] : Fin 3 → ℝ)).tendsto' 0 0
        (by simp))
    simp only [Function.comp_def, sub_zero] at h
    exact (h.trans hp).trans ((isBigO_refl _ _).const_mul_left c)
  have hev (v : Fin 3 → ℝ) : (fun x : ℝ => (fderiv ℝ ψ ![c * x ^ 4, 0, 0] - fderiv ℝ ψ 0) v 0)
      =O[𝓝 0] fun x => x ^ 4 :=
    isBigO_pi.1 (((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) v).isBigO_comp _ _).trans hψO) 0
  have hgD : Tendsto (fun x => fderiv ℝ g x (Pi.single 1 1) 0) (𝓝 0)
      (𝓝 (fderiv ℝ g 0 (Pi.single 1 1) 0)) :=
    tendsto_pi_nhds.1 (((hg.fderiv_right (m := 0) le_rfl).continuousAt.clm_apply
      continuousAt_const).tendsto) 0
  have hO : (fun x => d * a * fderiv ℝ ψ 0 (Pi.single 0 1) 0 * x ^ 2) =O[𝓝 0] fun x => x ^ 3 := by
    refine .congr' ?_ (hsum.mono fun x hx => hx.symm) .rfl
    have h34 : (fun x : ℝ => x ^ 4) =O[𝓝 0] fun x => x ^ 3 :=
      (isLittleO_pow_pow (by decide : 3 < 4)).isBigO
    have hb : Tendsto (fun x : ℝ => d * a * x ^ 2) (𝓝 0) (𝓝 0) :=
      (by fun_prop : Continuous fun x : ℝ => d * a * x ^ 2).tendsto' 0 0 (by simp)
    refine (IsBigO.sub ?_ ((hev _).trans h34)).sub ?_
    · simpa using ((hgO.pow 3).const_mul_left (2 * c')).mul
        (((hgD.comp hX).sub (hgD.comp hX')).isBigO_one ℝ)
    · simpa using (hb.isBigO_one ℝ).mul ((hev (Pi.single 0 1)).trans h34)
  by_contra ha
  have := (hO.trans_isLittleO (isLittleO_pow_pow (𝕜 := ℝ) (by decide : 2 < 3)))
  rw [isLittleO_const_mul_left_iff (mul_ne_zero (mul_ne_zero hd ha) hψ₀)] at this
  have hf : ∀ᶠ x in 𝓝[≠] (0 : ℝ), x ^ 2 ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with x hx using pow_ne_zero 2 hx
  exact isLittleO_irrefl (hf.frequently.filter_mono nhdsWithin_le_nhds) this

end ComplementaryLemmas
