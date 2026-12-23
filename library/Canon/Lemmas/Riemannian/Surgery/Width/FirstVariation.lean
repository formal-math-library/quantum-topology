/-
Smooth maps of the sphere, smooth sweep-outs, and the first variation of the perturbed energy.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.Perturbed

/-!
# Maps of the sphere and the first variation of their perturbed energy

A map of the sphere is a map `u` of the plane with a second half `v` such that `u z = v z⁻¹`; a
sweep-out is a smooth one-parameter family of them that is constant outside the unit interval.

## Main definitions

* `Riemannian.Width.IsSphereMap`, `Riemannian.Width.IsSweepOut`.
* `Riemannian.Width.meanVariation`, `Riemannian.Width.perturbedVariation`.

## Main results

* `Riemannian.Width.hasDerivAt_meanDensity`, `Riemannian.Width.hasDerivAt_perturb`.
* `Riemannian.Width.IsSphereMap.exists_bound`: the energy density against the round area is
  bounded, so the perturbed energy is finite.
-/

open Complex MeasureTheory Set
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth map of the sphere, read on the plane. -/
def IsSphereMap (u : ℂ → E) : Prop :=
  ContDiff ℝ ∞ u ∧ ∃ v : ℂ → E, ContDiff ℝ ∞ v ∧ ∀ z ≠ 0, u z = v z⁻¹

/-- A smooth family of maps of the sphere into `K` that is a constant map at each time outside
the open unit interval. -/
def IsSweepOut (K : Set E) (u : ℝ → ℂ → E) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry u) ∧
    (∃ v : ℝ → ℂ → E, ContDiff ℝ ∞ (Function.uncurry v) ∧ ∀ s, ∀ z ≠ 0, u s z = v s z⁻¹) ∧
    (∀ s z, u s z ∈ K) ∧ (∀ s ≤ 0, ∀ z, u s z = u 0 0) ∧ ∀ s, 1 ≤ s → ∀ z, u s z = u 1 0

/-- Each member of a sweep-out is a map of the sphere. -/
theorem IsSweepOut.isSphereMap {K : Set E} {u : ℝ → ℂ → E} (h : IsSweepOut K u) (s : ℝ) :
    IsSphereMap (u s) := by
  obtain ⟨hu, ⟨v, hv, huv⟩, -⟩ := h
  exact ⟨hu.comp (contDiff_prodMk_right s), v s, hv.comp (contDiff_prodMk_right s), huv s⟩

variable (G : E → E →L[ℝ] E →L[ℝ] ℝ)

/-- The derivative of the energy density along a variation `ξ`. -/
def meanVariation (u ξ : ℂ → E) (z : ℂ) : ℝ :=
  (fderiv ℝ G (u z) (ξ z) (fderiv ℝ u z 1) (fderiv ℝ u z 1) +
      fderiv ℝ G (u z) (ξ z) (fderiv ℝ u z I) (fderiv ℝ u z I) +
    (G (u z) (fderiv ℝ u z 1) (fderiv ℝ ξ z 1) + G (u z) (fderiv ℝ ξ z 1) (fderiv ℝ u z 1)) +
    (G (u z) (fderiv ℝ u z I) (fderiv ℝ ξ z I) + G (u z) (fderiv ℝ ξ z I) (fderiv ℝ u z I))) / 2

/-- The first variation of the perturbed energy. -/
def perturbedVariation (a : ℝ) (u ξ : ℂ → E) : ℝ :=
  ∫ z, (1 + 2 * roundEnergyDensity G u z) ^ (a - 1) * meanVariation G u ξ z

variable {G}

/-- The energy density along `u + h ξ`. -/
theorem hasDerivAt_meanDensity {u ξ : ℂ → E} {z : ℂ} (hG : DifferentiableAt ℝ G (u z))
    (hu : DifferentiableAt ℝ u z) (hξ : DifferentiableAt ℝ ξ z) :
    HasDerivAt (fun h : ℝ => meanDensity G (fun w => u w + h • ξ w) z) (meanVariation G u ξ z) 0 := by
  have hd : ∀ h : ℝ, fderiv ℝ (fun w => u w + h • ξ w) z = fderiv ℝ u z + h • fderiv ℝ ξ z :=
    fun h => (hu.hasFDerivAt.add (hξ.hasFDerivAt.const_smul h)).fderiv
  have hx : HasDerivAt (fun h : ℝ => u z + h • ξ z) (ξ z) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ξ z)).const_add (u z)
  have hv : ∀ e : ℂ, HasDerivAt (fun h : ℝ => fderiv ℝ u z e + h • fderiv ℝ ξ z e)
      (fderiv ℝ ξ z e) 0 := fun e => by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (fderiv ℝ ξ z e)).const_add (fderiv ℝ u z e)
  have hG' : HasFDerivAt G (fderiv ℝ G (u z)) (u z + (0 : ℝ) • ξ z) := by
    rw [zero_smul, add_zero]
    exact hG.hasFDerivAt
  have hc : HasDerivAt (fun h : ℝ => G (u z + h • ξ z)) (fderiv ℝ G (u z) (ξ z)) 0 :=
    hG'.comp_hasDerivAt (0 : ℝ) hx
  have hq : ∀ e : ℂ, HasDerivAt
      (fun h : ℝ => G (u z + h • ξ z) (fderiv ℝ u z e + h • fderiv ℝ ξ z e)
        (fderiv ℝ u z e + h • fderiv ℝ ξ z e))
      (fderiv ℝ G (u z) (ξ z) (fderiv ℝ u z e) (fderiv ℝ u z e) +
        G (u z) (fderiv ℝ ξ z e) (fderiv ℝ u z e) + G (u z) (fderiv ℝ u z e) (fderiv ℝ ξ z e)) 0 := by
    intro e
    refine ((hc.clm_apply (hv e)).clm_apply (hv e)).congr_deriv ?_
    simp only [zero_smul, add_zero, add_apply]
  refine (((hq 1).add (hq I)).div_const 2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun h => ?_) |>.congr_deriv ?_
  · simp [meanDensity, hd]
  · rw [meanVariation]
    ring

/-- The derivative of the perturbation in the density. -/
theorem hasDerivAt_perturb {a e : ℝ} (ha : a ≠ 0) (he : 0 ≤ e) :
    HasDerivAt (perturb a) ((1 + 2 * e) ^ (a - 1)) e := by
  have h := ((((hasDerivAt_id e).const_mul 2).const_add 1).rpow_const (p := a)
    (Or.inl (by simp only [id]; linarith))).sub_const 1 |>.div_const (2 * a)
  refine h.congr_deriv ?_
  simp only [id]
  field_simp

/-- The energy density of a map of the sphere against the round area is bounded. -/
theorem IsSphereMap.exists_bound (hs : ∀ x v w, G x v w = G x w v) (hG : Continuous G)
    {u : ℂ → E} (hu : IsSphereMap u) :
    ∃ B, ∀ z, roundEnergyDensity G u z ≤ B := by
  obtain ⟨hu, v, hv, huv⟩ := hu
  have hc : ∀ f : ℂ → E, ContDiff ℝ ∞ f → Continuous fun z => roundEnergyDensity G f z := by
    intro f hf
    have hf' := hf.continuous_fderiv (by simp)
    refine Continuous.div (Continuous.div_const ?_ 2) continuous_roundDensity
      fun z => (roundDensity_pos z).ne'
    exact ((((hG.comp hf.continuous).clm_apply (hf'.clm_apply continuous_const)).clm_apply
      (hf'.clm_apply continuous_const))).add ((((hG.comp hf.continuous).clm_apply
      (hf'.clm_apply continuous_const)).clm_apply (hf'.clm_apply continuous_const)))
  obtain ⟨B₁, hB₁⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hc u hu).continuousOn
  obtain ⟨B₂, hB₂⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hc v hv).continuousOn
  refine ⟨max B₁ B₂, fun z => ?_⟩
  rcases le_or_gt ‖z‖ 1 with hz | hz
  · exact ((Real.le_norm_self _).trans (hB₁ z (mem_closedBall_zero_iff.2 hz))).trans
      (le_max_left _ _)
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz; linarith
  have he : u =ᶠ[nhds z] fun w => v w⁻¹ :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hz0) fun w hw => huv w hw
  have hmem : z⁻¹ ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_inv]
    exact inv_le_one_of_one_le₀ hz.le
  have heq : roundEnergyDensity G u z = roundEnergyDensity G v z⁻¹ := by
    rw [← roundEnergyDensity_inv hs hz0 ((hv.differentiable (by simp)) _)]
    simp only [roundEnergyDensity, meanDensity, he.fderiv_eq, huv z hz0]
  exact heq ▸ ((Real.le_norm_self _).trans (hB₂ _ hmem)).trans (le_max_right _ _)

end Riemannian.Width
