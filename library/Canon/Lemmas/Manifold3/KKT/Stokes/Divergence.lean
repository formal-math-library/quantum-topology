/-
Stokes' formula for a family of products of closed two-forms against a test function.
-/
import Canon.Lemmas.Manifold3.KKT.Stokes.EdgeFormClosed
import Canon.Lemmas.Manifold3.KKT.Anomaly.ScreenDensity
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The variation of an integral of a product of closed two-forms

The configurations of `m` points of space have as basis the motions of the slots.  For a family of
closed forms the integral of a compactly supported weight times the product on this basis varies
in the parameter by minus the integral of the flux form of the differential of the weight.

## Main definitions

* `Manifold3.KKT.slotBasis`: the motions of the slots as a basis.
* `Manifold3.KKT.sliceDensity`: the product of the forms on the configurations at one parameter.
* `Manifold3.KKT.fluxDensity`: the flux form of a differential on that basis.

## Main results

* `Manifold3.KKT.integral_mul_sliceDensity_sub`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set
open scoped ContDiff Interval

noncomputable section

namespace Manifold3.KKT

variable {m : ℕ} {p : Fin m × Fin 3 → Fin m × Fin 3} {T : Finset (Fin m × Fin 3)}
  (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)

/-- The motions of the slots, as a basis of the configurations. -/
def slotBasis (m : ℕ) : Module.Basis (Fin m × Fin 3) ℝ (Fin m → R3) :=
  (Pi.basis fun _ => (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).reindex
    (Equiv.sigmaEquivProd (Fin m) (Fin 3))

theorem coe_slotBasis : ⇑(slotBasis m) = screenVector := by
  funext c
  rw [slotBasis, Module.Basis.reindex_apply, Pi.basis_apply]
  simp [screenVector]

/-- The product of the forms on the motions of the slots at one value of the parameter. -/
def sliceDensity (β : Fin m × Fin 3 → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ) (q : ℝ × (Fin m → R3)) : ℝ :=
  edgeForm hp hT (formsAt β q) fun c => ((0 : ℝ), screenVector c)

/-- The flux form of a differential on the motions of the slots. -/
def fluxDensity (β : Fin m × Fin 3 → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ) (q : ℝ × (Fin m → R3))
    (ℓ : (Fin m → R3) →L[ℝ] ℝ) : ℝ :=
  fluxForm hp hT (formsAt β q) (ℓ : (Fin m → R3) →ₗ[ℝ] ℝ) screenVector

variable {β : Fin m × Fin 3 → ℝ × (Fin m → R3) →
  (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}

/-- The product on fixed vectors is continuously differentiable with the forms. -/
theorem contDiffAt_edgeForm {n : ℕ∞ω} {q : ℝ × (Fin m → R3)}
    (hβ : ∀ h ∈ T, ContDiffAt ℝ n (β h) q) (w : Fin m × Fin 3 → ℝ × (Fin m → R3)) :
    ContDiffAt ℝ n (fun y => edgeForm hp hT (formsAt β y) w) q := by
  simp only [edgeForm_apply, formsAt_apply]
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun h hh => ?_)
  exact ((hβ h hh).clm_apply contDiffAt_const).clm_apply contDiffAt_const

omit hp hT in
/-- A product with a weight is differentiable of one order everywhere if the factor is so on the
support of the weight. -/
theorem contDiff_weight_mul {φ : (Fin m → R3) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {g : ℝ × (Fin m → R3) → ℝ} (hg : ∀ t, ∀ x ∈ tsupport φ, ContDiffAt ℝ 1 g (t, x)) :
    ContDiff ℝ 1 fun q : ℝ × (Fin m → R3) => φ q.2 * g q := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨t, x⟩
  by_cases hx : x ∈ tsupport φ
  · exact (hφ.comp contDiff_snd).contDiffAt.mul (hg t x hx)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have h : ∀ᶠ q : ℝ × (Fin m → R3) in nhds (t, x), φ q.2 = 0 :=
      (continuous_snd.tendsto (t, x)).eventually (notMem_tsupport_iff_eventuallyEq.1 hx)
    filter_upwards [h] with q hq
    simp [hq]

omit hp hT in
/-- The derivative along a configuration vector of a compactly supported function has integral
zero. -/
theorem integral_fderiv_eq_zero {G : (Fin m → R3) → ℝ} (hG : ContDiff ℝ 1 G)
    (hc : HasCompactSupport G) (v : Fin m → R3) : ∫ x, fderiv ℝ G x v = 0 := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := G)
    (g := fun _ => (1 : ℝ)) (v := v) ?_ ?_ ?_
    (fun x _ => hG.differentiable one_ne_zero x) fun x _ => differentiableAt_const _
  · simpa using h
  · simp only [mul_one]
    exact ((hG.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply (𝕜 := ℝ) v)
  · simp
  · simpa using hG.continuous.integrable_of_hasCompactSupport hc

/-- **Stokes' formula.** The variation of the integral of a weight times the product of closed
forms is minus the integral of the flux of the differential of the weight. -/
theorem integral_mul_sliceDensity_sub {φ : (Fin m → R3) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ)
    (hβ : ∀ h ∈ T, ∀ t, ∀ x ∈ tsupport φ, ContDiffAt ℝ 1 (β h) (t, x))
    (hcl : ∀ h ∈ T, ∀ t, ∀ x ∈ tsupport φ, ∀ a u v,
      fderiv ℝ (β h) (t, x) a u v + fderiv ℝ (β h) (t, x) u v a +
        fderiv ℝ (β h) (t, x) v a u = 0) (a b : ℝ) :
    (∫ x, φ x * sliceDensity hp hT β (b, x)) - (∫ x, φ x * sliceDensity hp hT β (a, x)) =
      -∫ t in a..b, ∫ x, fluxDensity hp hT β (t, x) (fderiv ℝ φ x) := by
  classical
  -- the coefficients of the flux, weighted
  set g : Fin m × Fin 3 → ℝ × (Fin m → R3) → ℝ := fun j q => edgeForm hp hT (formsAt β q)
    (Function.update (fun c => ((0 : ℝ), screenVector c)) j ((1 : ℝ), 0)) with hg
  have hgd : ∀ j t, ∀ x ∈ tsupport φ, ContDiffAt ℝ 1 (g j) (t, x) := fun j t x hx =>
    contDiffAt_edgeForm hp hT (fun h hh => hβ h hh t x hx) _
  set G : Fin m × Fin 3 → ℝ × (Fin m → R3) → ℝ := fun j q => φ q.2 * g j q
  set F : ℝ × (Fin m → R3) → ℝ := fun q => φ q.2 * sliceDensity hp hT β q
  have hG : ∀ j, ContDiff ℝ 1 (G j) := fun j => contDiff_weight_mul hφ (hgd j)
  have hF : ContDiff ℝ 1 F := contDiff_weight_mul hφ fun t x hx =>
    contDiffAt_edgeForm hp hT (fun h hh => hβ h hh t x hx) _
  have hsupp : ∀ (f : ℝ × (Fin m → R3) → ℝ) (t : ℝ),
      HasCompactSupport fun x => φ x * f (t, x) := fun f t => hc.mul_right
  -- the divergence formula
  have hdiv : ∀ t x, fderiv ℝ F (t, x) (1, 0) =
      (∑ j, fderiv ℝ (G j) (t, x) (0, screenVector j)) -
        fluxDensity hp hT β (t, x) (fderiv ℝ φ x) := by
    intro t x
    have hflux : fluxDensity hp hT β (t, x) (fderiv ℝ φ x) =
        ∑ j, fderiv ℝ φ x (screenVector j) * g j (t, x) := by
      rw [fluxDensity, fluxForm_apply]
      rfl
    by_cases hx : x ∈ tsupport φ
    · have hφd : HasFDerivAt (fun q : ℝ × (Fin m → R3) => φ q.2)
          ((fderiv ℝ φ x).comp (ContinuousLinearMap.snd ℝ ℝ (Fin m → R3))) (t, x) :=
        (hφ.differentiable one_ne_zero x).hasFDerivAt.comp (t, x) hasFDerivAt_snd
      have hF' : fderiv ℝ F (t, x) (1, 0) =
          φ x * fderiv ℝ (sliceDensity hp hT β) (t, x) (1, 0) := by
        have hsd : ContDiffAt ℝ 1 (sliceDensity hp hT β) (t, x) :=
          contDiffAt_edgeForm hp hT (fun h hh => hβ h hh t x hx) _
        rw [show F = fun q => φ q.2 * sliceDensity hp hT β q from rfl,
          (hφd.fun_mul (hsd.differentiableAt one_ne_zero).hasFDerivAt).fderiv]
        simp
      have hG' : ∀ j, fderiv ℝ (G j) (t, x) (0, screenVector j) =
          φ x * fderiv ℝ (g j) (t, x) (0, screenVector j) +
            g j (t, x) * fderiv ℝ φ x (screenVector j) := fun j => by
        rw [show G j = fun q => φ q.2 * g j q from rfl,
          (hφd.fun_mul ((hgd j t x hx).differentiableAt one_ne_zero).hasFDerivAt).fderiv]
        simp
      have hcl' : fderiv ℝ (sliceDensity hp hT β) (t, x) (1, 0) =
          ∑ j, fderiv ℝ (g j) (t, x) (0, screenVector j) :=
        fderiv_edgeForm_parameter hp hT
          (fun h hh => (hβ h hh t x hx).differentiableAt one_ne_zero)
          (fun h hh => hcl h hh t x hx) screenVector
      rw [hF', hflux, hcl', Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hG']
      ring
    · have hz : ∀ f : ℝ × (Fin m → R3) → ℝ, fderiv ℝ (fun q => φ q.2 * f q) (t, x) = 0 := by
        intro f
        rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => (0 : ℝ))]
        · simp
        · filter_upwards [(continuous_snd.tendsto (t, x)).eventually
            (notMem_tsupport_iff_eventuallyEq.1 hx)] with q hq
          simp [hq]
      have hz' : fderiv ℝ φ x = 0 := by
        rw [(notMem_tsupport_iff_eventuallyEq.1 hx).fderiv_eq]
        exact fderiv_const_apply (0 : ℝ)
      rw [hflux]
      simp only [F, G, hz, hz']
      simp
  -- the divergences integrate to zero
  have hzero : ∀ t j, ∫ x, fderiv ℝ (G j) (t, x) (0, screenVector j) = 0 := by
    intro t j
    have hGt : ContDiff ℝ 1 fun x => G j (t, x) := (hG j).comp (contDiff_const.prodMk contDiff_id)
    refine (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)).trans
      (integral_fderiv_eq_zero hGt (hsupp (g j) t) (screenVector j))
    rw [show (fun x => G j (t, x)) = G j ∘ fun x => (t, x) from rfl, (((hG j).differentiable one_ne_zero (t, x)).hasFDerivAt.comp x
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))).fderiv]
    simp
  -- integrability
  set K : Set (Fin m → R3) := tsupport φ
  have hint : ∀ (f : ℝ × (Fin m → R3) → ℝ), Continuous f → (∀ t x, x ∉ K → f (t, x) = 0) →
      ∀ t, Integrable fun x => f (t, x) := fun f hf h0 t =>
    (hf.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hc fun x hx => by_contra fun h => hx (h0 t x h))
  have hd0 : ∀ f : ℝ × (Fin m → R3) → ℝ, ∀ t x, x ∉ K →
      fderiv ℝ (fun q => φ q.2 * f q) (t, x) = 0 := fun f t x hx => by
    rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => (0 : ℝ))]
    · simp
    · filter_upwards [(continuous_snd.tendsto (t, x)).eventually
        (notMem_tsupport_iff_eventuallyEq.1 hx)] with q hq
      simp [hq]
  have hGi : ∀ t j, Integrable fun x => fderiv ℝ (G j) (t, x) (0, screenVector j) :=
    fun t j => hint (fun q => fderiv ℝ (G j) q (0, screenVector j))
      (((hG j).continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (fun t x hx => by simp [G, hd0 _ t x hx]) t
  have hFc : Continuous fun q => fderiv ℝ F q (1, 0) :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hF0 : ∀ t x, x ∉ K → fderiv ℝ F (t, x) (1, 0) = 0 := fun t x hx => by
    simp [F, hd0 _ t x hx]
  have hflux : ∀ t, ∫ x, fderiv ℝ F (t, x) (1, 0) =
      -∫ x, fluxDensity hp hT β (t, x) (fderiv ℝ φ x) := by
    intro t
    have hsum : ∀ x, fluxDensity hp hT β (t, x) (fderiv ℝ φ x) =
        (∑ j, fderiv ℝ (G j) (t, x) (0, screenVector j)) - fderiv ℝ F (t, x) (1, 0) := fun x => by
      rw [hdiv]; ring
    simp only [hsum]
    rw [integral_sub (integrable_finsetSum _ fun j _ => hGi t j)
        (hint (fun q => fderiv ℝ F q (1, 0)) hFc hF0 t),
      integral_finsetSum _ fun j _ => hGi t j]
    simp [hzero]
  -- Fubini and the fundamental theorem
  have hprod : Integrable (Function.uncurry fun t x => fderiv ℝ F (t, x) (1, 0))
      ((volume.restrict (Ι a b)).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ, ← IntegrableOn]
    refine IntegrableOn.of_forall_sdiff_eq_zero (s := uIcc a b ×ˢ K) ?_ ?_ ?_
    · exact hFc.continuousOn.integrableOn_compact (isCompact_uIcc.prod hc)
    · exact measurableSet_uIoc.prod MeasurableSet.univ
    · rintro ⟨t, x⟩ ⟨⟨ht, -⟩, hout⟩
      exact hF0 t x fun hx => hout ⟨uIoc_subset_uIcc ht, hx⟩
  have hft : ∀ x, ∫ t in a..b, fderiv ℝ F (t, x) (1, 0) = F (b, x) - F (a, x) := by
    intro x
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => F (t, x)) (fun t _ => ?_)
      ((hFc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b)
    exact ((hF.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)))
  have hFi : ∀ t, Integrable fun x => F (t, x) :=
    hint F hF.continuous fun t x hx => by simp [F, image_eq_zero_of_notMem_tsupport hx]
  rw [← intervalIntegral.integral_neg]
  simp only [← hflux]
  rw [intervalIntegral_integral_swap hprod]
  simp only [hft]
  rw [integral_sub (hFi b) (hFi a)]

end Manifold3.KKT

end
