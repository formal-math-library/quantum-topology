/-
Open annuli about curves inside open sets.
-/
import Canon.Lemmas.Surface.BandAnnulus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Open annuli about curves

A simple closed curve of an oriented surface has, inside each open set containing it, an embedded
open annulus of which it is the core: a smooth map of the plane of period one in the first
variable, injective modulo the period, with bijective differentials, whose first axis is the
curve.  It is a band squeezed by `t ↦ (2 / π) arctan t`.

## Main results

* `Surface.exists_openBand_subset`.
-/

open Set Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- **Annular neighbourhood.** A simple closed curve in an open set `U` of an oriented surface is
the core of an embedded open annulus inside `U`, parametrised by the plane modulo the period. -/
theorem exists_openBand_subset (hE : finrank ℝ E = 2) (o : Manifold.Orientation I S)
    {U : Set S} (hU : IsOpen U) {γ : ℝ → S} (hγ : Skein.KCF.IsLoop I γ) (hγU : range γ ⊆ U) :
    ∃ e : ℝ × ℝ → S, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ e ∧ (∀ s t, e (s + 1, t) = e (s, t)) ∧
      (∀ p q, e p = e q → p.2 = q.2 ∧ ∃ k : ℤ, q.1 = p.1 + k) ∧
      (∀ p, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) I e p)) ∧ (∀ p, I.IsInteriorPoint (e p)) ∧
      (∀ s, e (s, 0) = γ s) ∧ range e ⊆ U := by
  obtain ⟨τ, hτ, hcore, hτU⟩ := AnnulusExtension.exists_band_of_isLoop hE o hγ
    hU.isClosed_compl (fun t h => h (hγU (mem_range_self t)))
  set σ : ℝ → ℝ := fun t => Real.arctan t / (Real.pi / 2) with hσdef
  have hpi : 0 < Real.pi / 2 := by positivity
  have hσ : ∀ t, |σ t| ≤ 1 := fun t => by
    rw [hσdef, abs_div, abs_of_pos hpi, div_le_one hpi, abs_le]
    exact ⟨(Real.neg_pi_div_two_lt_arctan t).le, (Real.arctan_lt_pi_div_two t).le⟩
  have hσd : ∀ t, HasDerivAt σ (1 / (1 + t ^ 2) / (Real.pi / 2)) t := fun t =>
    (Real.hasDerivAt_arctan t).div_const _
  have hσs : ContDiff ℝ ∞ σ := Real.contDiff_arctan.div_const _
  set ψ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, σ p.2)
  have hψ : ContDiff ℝ ∞ ψ := contDiff_fst.prodMk (hσs.comp contDiff_snd)
  refine ⟨τ ∘ ψ, (hτ.1 0).comp hψ.contMDiff, fun s t => hτ.2.1 0 s (σ t), fun p q h => ?_,
    fun p => ?_, fun p => hτ.2.2.2.2 0 p.1 _ (hσ p.2), fun s => ?_, ?_⟩
  · obtain ⟨-, h2, hk⟩ := hτ.2.2.2.1 0 0 p.1 (σ p.2) q.1 (σ q.2) (hσ _) (hσ _) h
    refine ⟨Real.arctan_injective ?_, hk⟩
    rwa [hσdef, div_left_inj' hpi.ne'] at h2
  · have hinjτ := hτ.2.2.1 0 p.1 (σ p.2) (hσ p.2)
    set c := 1 / (1 + p.2 ^ 2) / (Real.pi / 2)
    have hc : c ≠ 0 := (by positivity : (0 : ℝ) < c).ne'
    have hψd : HasFDerivAt ψ ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (c • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      hasFDerivAt_fst.prodMk ((hσd p.2).comp_hasFDerivAt p hasFDerivAt_snd)
    rw [mfderiv_comp p ((hτ.1 0 _).mdifferentiableAt (by simp))
      hψd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hψd.fderiv]
    have hi : Injective ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (c • ContinuousLinearMap.snd ℝ ℝ ℝ)) := fun v w h => by
      simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq] at h
      exact Prod.ext h.1 (mul_left_cancel₀ hc (by simpa using h.2))
    have hinj := hinjτ.comp hi
    have hd : finrank ℝ (ℝ × ℝ) = finrank ℝ E := by
      rw [hE, finrank_prod, finrank_self]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 hinj⟩
  · show τ (s, σ 0) = γ s
    simp [hσdef, hcore]
  · rintro _ ⟨p, rfl⟩
    exact not_notMem.1 (hτU p.1 _ (hσ p.2))

end Surface
