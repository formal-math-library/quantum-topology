/-
Functionals on Euclidean space applied to smooth families of arrays.
-/
import Canon.Lemmas.Analysis.SmoothFamilyFunctional
import Canon.Lemmas.FieldTheory.BV.Euclidean.Smooth
import Canon.Lemmas.FieldTheory.BV.Localisation

/-!
# Functionals applied to smooth families of arrays

A functional with compact support on the fields of a bundle over `ℝⁿ` takes a smooth family of
arrays to a smooth function of the parameters, and its derivative is the value on the derivative
of the family.

## Main results

* `BVTheory.IsDistribution.contDiff_apply`: smoothness in parameters of a normed space.
* `BVTheory.IsDistribution.hasDerivAt_apply`: the derivative.
-/

open Set Filter MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace BVTheory

variable {n k : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {F : Functional E k}

/-- A functional with compact support takes a smooth family of arrays to a smooth function. -/
theorem IsDistribution.contDiff_apply (hF : IsDistribution F) (hFc : IsCompact (distSupport F))
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {σ : Q → Kernel E k}
    (hσ : ContDiff ℝ ∞ fun z : Q × (Fin k → EuclideanSpace ℝ (Fin n)) => σ z.1 z.2) :
    ContDiff ℝ ∞ fun q => F (σ q) := by
  let e : Q ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ Q)) := toEuclidean
  have h := (hF.contDiff_family _ (fun t => σ (e.symm t)) (contMDiff_family_iff_contDiff.2
    (hσ.comp ((e.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd)))
    fun t₀ => ⟨univ, univ_mem, _, hFc, fun _ _ => inter_subset_right⟩).comp e.contDiff
  simpa [Function.comp_def] using h

/-- **Derivatives pass a functional with compact support.** -/
theorem IsDistribution.hasDerivAt_apply (hF : IsDistribution F) (hFc : IsCompact (distSupport F))
    {σ : ℝ → Kernel E k}
    (hσ : ContDiff ℝ ∞ fun z : ℝ × (Fin k → EuclideanSpace ℝ (Fin n)) => σ z.1 z.2) (t : ℝ) :
    HasDerivAt (fun t => F (σ t)) (F fun y α => deriv (fun t => σ t y α) t) t := by
  have hσα : ∀ α, ContDiff ℝ ∞ fun z : ℝ × (Fin k → EuclideanSpace ℝ (Fin n)) =>
      σ z.1 z.2 α := fun α => contDiff_pi.1 hσ α
  have hline : ∀ y α, ContDiff ℝ ∞ fun t => σ t y α := fun y α =>
    (hσα α).comp (contDiff_id.prodMk contDiff_const)
  -- the derivative is a smooth family
  have hD : ∀ α, ContDiff ℝ ∞ fun z : ℝ × (Fin k → EuclideanSpace ℝ (Fin n)) =>
      deriv (fun t => σ t z.2 α) z.1 := fun α => by
    have h : ∀ z : ℝ × (Fin k → EuclideanSpace ℝ (Fin n)), deriv (fun t => σ t z.2 α) z.1 =
        fderiv ℝ (fun z : ℝ × (Fin k → EuclideanSpace ℝ (Fin n)) => σ z.1 z.2 α) z (1, 0) :=
      fun z => by
        have h1 : HasDerivAt (fun t => (t, z.2)) ((1 : ℝ), 0) z.1 :=
          (hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)
        exact (HasFDerivAt.comp_hasDerivAt (f := fun t => (t, z.2)) z.1
          ((hσα α).differentiable (by simp) z).hasFDerivAt h1).deriv
    simp only [h]
    exact ((hσα α).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  -- the difference quotients are a smooth family, also where the increment is zero
  let Δ : ℝ → Kernel E k := fun h y α => ∫ u in (0 : ℝ)..1, deriv (fun t => σ t y α) (t + h * u)
  have hΔ : ContDiff ℝ ∞ fun z : ℝ × (Fin k → EuclideanSpace ℝ (Fin n)) => Δ z.1 z.2 :=
    contDiff_pi.2 fun α => SmoothFamily.contDiff_intervalIntegral
      (g := fun q : ℝ × ℝ × (Fin k → EuclideanSpace ℝ (Fin n)) =>
        deriv (fun t => σ t q.2.2 α) (t + q.2.1 * q.1))
      ((hD α).comp ((contDiff_const.add ((contDiff_fst.comp contDiff_snd).mul contDiff_fst)).prodMk
        (contDiff_snd.comp contDiff_snd))) 0 1
  have hsm : ∀ {τ : ℝ → Kernel E k}, (ContDiff ℝ ∞ fun z : ℝ × (Fin k → EuclideanSpace ℝ (Fin n)) =>
      τ z.1 z.2) → ∀ t, IsSmoothKernel (τ t) := fun hτ t =>
    isSmoothKernel_iff_contDiff.2 (hτ.comp (contDiff_const.prodMk contDiff_id))
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have ht := ((hF.contDiff_apply hFc hΔ).continuous.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))
  have h0 : Δ 0 = fun y α => deriv (fun t => σ t y α) t := funext fun y => funext fun α => by
    simp [Δ]
  rw [h0] at ht
  refine ht.congr' (eventually_nhdsWithin_of_forall fun h (hh : h ≠ 0) => ?_)
  have e : σ (t + h) = σ t + h • Δ h := funext fun y => funext fun α => by
    simp only [Pi.add_apply, Pi.smul_apply, Δ]
    rw [intervalIntegral.smul_integral_comp_add_mul (fun u => deriv (fun t => σ t y α) u), mul_zero,
      add_zero, mul_one, intervalIntegral.integral_deriv_eq_sub
        (fun u _ => (hline y α).differentiable (by simp) u)
        (((hline y α).continuous_deriv (by simp)).intervalIntegrable _ _), add_sub_cancel]
  have hadm : ∀ {s : Kernel E k}, IsSmoothKernel s → IsAdmissible F s := (isAdmissible_iff hFc).2
  show F (Δ h) = h⁻¹ • (F (σ (t + h)) - F (σ t))
  rw [e, hF.map_add _ _ (hadm (hsm hσ t)) (hadm ((hsm hΔ h).const_smul h)),
    hF.map_smul h _ (hadm (hsm hΔ h)), add_sub_cancel_left, smul_eq_mul, inv_mul_cancel_left₀ hh]

end BVTheory
