import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FundamentalDomain
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.FrameLift
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.SignedPreimage

/-!
# The integral of the Jacobian over a fundamental domain

An equivariant map pulls a fundamental domain of the target group back to one of the source group.
So, when its lift to the cone of forms has a degree and bounded Jacobian, the integral of the
Jacobian over a fundamental domain is the degree times the covolume of the target.

## Main results

* `Canon.UpperHalfSpace3.setIntegral_liftJacobian`
-/

noncomputable section

open MeasureTheory Matrix Set Topology Filter
open scoped MatrixGroups ContDiff ENNReal

namespace Canon.UpperHalfSpace3

/-- The Jacobian of the lift of a map at the form of a point. -/
def liftJacobian (f : UpperHalfSpace3 → UpperHalfSpace3) (p : UpperHalfSpace3) : ℝ :=
  (fderiv ℝ (coneLift f) (lorentzPoint p)).det

/-- The Jacobian is constant on the rays. -/
theorem det_fderiv_coneLift {f : UpperHalfSpace3 → UpperHalfSpace3}
    (hf : ContDiffOn ℝ 1 (coneLift f) timelike) {x : (Fin 4 → ℝ)} (hx : x ∈ timelike) :
    (fderiv ℝ (coneLift f) x).det = liftJacobian f (rayPoint x) := by
  set p := rayPoint x
  set c := √(formInner x x)
  have hc : 0 < c := Real.sqrt_pos.2 (formInner_self_pos hx)
  have hp := lorentzPoint_timelike p
  have hd : HasFDerivAt (coneLift f) (fderiv ℝ (coneLift f) (lorentzPoint p)) (lorentzPoint p) :=
    ((hf.differentiableOn (by simp)).differentiableAt (isOpen_timelike.mem_nhds hp)).hasFDerivAt
  have hx' : c⁻¹ • x = lorentzPoint p := by
    conv_lhs => arg 2; rw [eq_smul_lorentzPoint hx]
    rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  have h : HasFDerivAt (coneLift f) (fderiv ℝ (coneLift f) (lorentzPoint p)) x := by
    have h1 : HasFDerivAt (fun y : (Fin 4 → ℝ) => c⁻¹ • y) (c⁻¹ • ContinuousLinearMap.id ℝ (Fin 4 →
        ℝ)) x :=
      (hasFDerivAt_id x).const_smul c⁻¹
    rw [← hx'] at hd
    have h2 := (hd.comp x h1).const_smul c
    refine (h2.congr_of_eventuallyEq ?_).congr_fderiv ?_
    · filter_upwards [isOpen_timelike.mem_nhds hx] with y hy
      simp [coneLift_smul f hy (inv_pos.2 hc), smul_smul, mul_inv_cancel₀ hc.ne']
    · ext v : 1
      simp [hx', smul_smul, mul_inv_cancel₀ hc.ne']
  rw [h.fderiv, liftJacobian]

/-- The Jacobian of a map read in frames, at the form of `(0, 1)`. -/
theorem liftJacobian_smul_default {f : UpperHalfSpace3 → UpperHalfSpace3}
    (hf : ContDiffOn ℝ ∞ (coneLift f) timelike) (g h : SL(2, ℂ)) :
    liftJacobian f (g • default) =
      (fderiv ℝ (coneLift (inFrames f g h)) (lorentzPoint default)).det := by
  rw [det_fderiv_coneLift_inFrames hf g h (lorentzPoint_timelike _), congrCLM_apply,
    ← lorentzPoint_smul]
  rfl

/-- The Jacobian of a continuously differentiable lift is continuous. -/
theorem continuous_liftJacobian {f : UpperHalfSpace3 → UpperHalfSpace3}
    (hf : ContDiffOn ℝ 1 (coneLift f) timelike) : Continuous (liftJacobian f) :=
  ContinuousLinearMap.continuous_det.comp ((hf.continuousOn_fderiv_of_isOpen isOpen_timelike
    (by simp)).comp_continuous continuous_lorentzPoint lorentzPoint_timelike)

/-- The forms whose points lie in a set. -/
def coneSet (A : Set UpperHalfSpace3) : Set (Fin 4 → ℝ) := timelike ∩ rayPoint ⁻¹' A

/-- A point is in the region of the forms of a set when it is in the set. -/
theorem coneRegion_coneSet (A : Set UpperHalfSpace3) : coneRegion (coneSet A) = A := by
  ext p
  have h : rayPoint (lorentzPoint p) = p := by
    simpa using rayPoint_smul_lorentzPoint one_pos p
  change lorentzPoint p ∈ coneSet A ↔ p ∈ A
  simp [coneSet, h, lorentzPoint_timelike p]

/-- The forms of a measurable set form a measurable set. -/
theorem measurableSet_coneSet {A : Set UpperHalfSpace3} (hA : MeasurableSet A) :
    MeasurableSet (coneSet A) := by
  classical
  have hm : Measurable (timelike.piecewise rayPoint fun _ => default) :=
    continuousOn_rayPoint.measurable_piecewise continuousOn_const isOpen_timelike.measurableSet
  have : coneSet A = timelike ∩ timelike.piecewise rayPoint (fun _ => default) ⁻¹' A := by
    ext x
    simp +contextual [coneSet]
  rw [this]
  exact isOpen_timelike.measurableSet.inter (hm hA)

/-- The hyperbolic measure of a set is twice the volume of its forms below the shell. -/
theorem hyperbolicMeasure_eq_volume_coneSet {A : Set UpperHalfSpace3} (hA : MeasurableSet A) :
    hyperbolicMeasure A = 2 * volume (coneSet A ∩ belowShell) := by
  conv_lhs => rw [← coneRegion_coneSet A]
  refine hyperbolicMeasure_coneRegion (measurableSet_coneSet hA) fun x hx c hc => ⟨?_, ?_⟩
  · exact smul_mem_timelike hx.1 hc
  · have h : rayPoint (c • x) = rayPoint x := by
      conv_lhs => rw [eq_smul_lorentzPoint hx.1, smul_smul]
      exact rayPoint_smul_lorentzPoint
        (mul_pos hc (Real.sqrt_pos.2 (formInner_self_pos hx.1))) _
    rw [mem_preimage, h]
    exact hx.2

/-- The hyperbolic measure is twice the volume below the shell, pushed to the points. -/
theorem hyperbolicMeasure_eq_map [DecidablePred (· ∈ timelike)] :
    hyperbolicMeasure = ((2 : ℝ≥0∞) • volume.restrict belowShell).map
      (timelike.piecewise rayPoint fun _ => default) := by
  have hm : Measurable (timelike.piecewise rayPoint fun _ => default) :=
    continuousOn_rayPoint.measurable_piecewise continuousOn_const isOpen_timelike.measurableSet
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply hm hB, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (hm hB), hyperbolicMeasure_eq_volume_coneSet hB]
  congr 2
  ext x
  simp +contextual [coneSet, belowShell]

/-- Integrals over sets of points as integrals below the shell. -/
theorem setIntegral_eq_volume_coneSet {A : Set UpperHalfSpace3} (hA : MeasurableSet A)
    {φ : UpperHalfSpace3 → ℝ} (hφ : Measurable φ) :
    ∫ p in A, φ p ∂hyperbolicMeasure = 2 * ∫ x in coneSet A ∩ belowShell, φ (rayPoint x) := by
  classical
  set r : (Fin 4 → ℝ) → UpperHalfSpace3 := timelike.piecewise rayPoint fun _ => default
  have hm : Measurable r :=
    continuousOn_rayPoint.measurable_piecewise continuousOn_const isOpen_timelike.measurableSet
  rw [hyperbolicMeasure_eq_map, setIntegral_map hA hφ.aestronglyMeasurable hm.aemeasurable,
    Measure.restrict_smul,
    integral_smul_measure, Measure.restrict_restrict (hm hA), smul_eq_mul]
  congr 1
  have hset : r ⁻¹' A ∩ belowShell = coneSet A ∩ belowShell := by
    ext x
    simp +contextual [coneSet, r, belowShell]
  rw [hset]
  exact setIntegral_congr_fun ((measurableSet_coneSet hA).inter measurableSet_belowShell)
    fun x hx => by simp [r, hx.1.1]

variable {Γ Γ' : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

/-- The Jacobian of an equivariant map is invariant. -/
theorem liftJacobian_smul (hlift : ∀ γ : Γ, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1)
    (hlift' : ∀ γ : Γ', ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1) (θ : Γ ≃* Γ')
    {f : UpperHalfSpace3 → UpperHalfSpace3} (hf : ContDiffOn ℝ ∞ (coneLift f) timelike)
    (heq : ∀ (γ : Γ) p, f (γ • p) = θ γ • f p) (γ : Γ) (p : UpperHalfSpace3) :
    liftJacobian f (γ • p) = liftJacobian f p := by
  obtain ⟨a, ha⟩ := hlift γ
  obtain ⟨a', ha'⟩ := hlift' (θ γ)
  have e : ∀ q, γ • q = a • q := fun q => by rw [← toIsometryEquiv_apply, ha]; rfl
  have e' : ∀ q, θ γ • q = a' • q := fun q => by rw [← toIsometryEquiv_apply, ha']; rfl
  obtain ⟨s, hs⟩ := exists_smul_eq_default p
  have hp : p = s⁻¹ • default := eq_inv_smul_iff.2 hs
  rw [hp, e, ← mul_smul, liftJacobian_smul_default hf _ a', liftJacobian_smul_default hf _ 1]
  congr 3
  funext q
  simp only [inFrames, mul_smul, inv_one, one_smul, ← e, heq, e', inv_smul_smul]

/-- The integral of the Jacobian over a fundamental domain is the degree times the covolume of the
target. -/
theorem setIntegral_liftJacobian {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']
    (hΓ : IsUniformizingGroup Γ X) (hΓ' : IsUniformizingGroup Γ' X')
    (hlift : ∀ γ : Γ, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1)
    (hlift' : ∀ γ : Γ', ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1) (θ : Γ ≃* Γ')
    {f : UpperHalfSpace3 → UpperHalfSpace3} (hf : ContDiffOn ℝ ∞ (coneLift f) timelike)
    (hfc : Continuous f) (heq : ∀ (γ : Γ) p, f (γ • p) = θ γ • f p) {B : ℝ}
    (hB : ∀ p, |liftJacobian f p| ≤ B) (hH : IsProperConeMap timelike (coneLift f)) {k : ℝ}
    (hk : ∀ η : (Fin 4 → ℝ) → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ timelike →
      pullbackIntegral timelike (coneLift f) η = k * ∫ y, η y)
    {D D' : Set UpperHalfSpace3} (hD : IsFundamentalDomain Γ D hyperbolicMeasure)
    (hD' : IsFundamentalDomain Γ' D' hyperbolicMeasure) (hDf : hyperbolicMeasure D ≠ ⊤)
    (hD'f : hyperbolicMeasure D' ≠ ⊤) :
    ∫ p in D, liftJacobian f p ∂hyperbolicMeasure = k * (hyperbolicMeasure D').toReal := by
  have := hΓ.countable
  have := hΓ'.countable
  obtain ⟨s', hs'm, hs'⟩ := hΓ'.exists_measurableSet_existsUnique
  have hs'D : IsFundamentalDomain Γ' s' hyperbolicMeasure := .mk' hs'm.nullMeasurableSet hs'
  set A := f ⁻¹' s'
  have hAm : MeasurableSet A := hs'm.preimage hfc.measurable
  have hA : IsFundamentalDomain Γ A hyperbolicMeasure :=
    .mk' hAm.nullMeasurableSet fun p => by
      simp only [A, mem_preimage, heq]
      exact (θ.toEquiv.existsUnique_congr_left).2 (by simpa using hs' (f p))
  rw [hD.setIntegral_eq hA (liftJacobian_smul hlift hlift' θ hf heq),
    setIntegral_eq_volume_coneSet hAm (continuous_liftJacobian (hf.of_le (by simp))).measurable,
      hD'.measure_eq hs'D]
  set N := coneSet s' ∩ belowShell
  have hN : MeasurableSet N := (measurableSet_coneSet hs'm).inter measurableSet_belowShell
  have hset : timelike ∩ coneLift f ⁻¹' N = coneSet A ∩ belowShell := by
    ext x
    simp only [N, coneSet, belowShell, mem_inter_iff, mem_preimage, mem_ofPred_eq, A]
    constructor
    · rintro ⟨hx, ⟨-, h1⟩, -, h2⟩
      rw [rayPoint_coneLift f hx] at h1
      rw [formInner_coneLift f hx] at h2
      exact ⟨⟨hx, h1⟩, hx, h2⟩
    · rintro ⟨⟨hx, h1⟩, -, h2⟩
      rw [← rayPoint_coneLift f hx] at h1
      rw [← formInner_coneLift f hx] at h2
      exact ⟨hx, ⟨coneLift_mem f hx, h1⟩, coneLift_mem f hx, h2⟩
  have hvN := hyperbolicMeasure_eq_volume_coneSet hs'm
  have hvA := hyperbolicMeasure_eq_volume_coneSet hAm
  have hNv : volume N ≠ ⊤ := fun h => by
    rw [show volume (coneSet s' ∩ belowShell) = ⊤ from h, ENNReal.mul_top two_ne_zero] at hvN
    exact hD'f ((hD'.measure_eq hs'D).trans hvN)
  have hAv : volume (coneSet A ∩ belowShell) ≠ ⊤ := fun h => by
    rw [h, ENNReal.mul_top two_ne_zero] at hvA
    exact hDf ((hD.measure_eq hA).trans hvA)
  have hdet : ∀ x ∈ coneSet A ∩ belowShell,
      (fderiv ℝ (coneLift f) x).det = liftJacobian f (rayPoint x) :=
    fun x hx => det_fderiv_coneLift (hf.of_le (by simp)) hx.1.1
  have hint : IntegrableOn (fun x => (fderiv ℝ (coneLift f) x).det) (timelike ∩ coneLift f ⁻¹' N) :=
      by
    rw [hset]
    refine IntegrableOn.of_bound hAv.lt_top (((hH.continuousOn_det isOpenCone_timelike).mono
      fun x hx => hx.1.1).aestronglyMeasurable
        ((measurableSet_coneSet hAm).inter measurableSet_belowShell)) B ?_
    filter_upwards [ae_restrict_mem ((measurableSet_coneSet hAm).inter measurableSet_belowShell)]
      with x hx
    rw [hdet x hx, Real.norm_eq_abs]
    exact hB _
  have h := hH.setIntegral_det_preimage isOpenCone_timelike hk hN (fun x hx => hx.1.1) hNv hint
  rw [hset, setIntegral_congr_fun ((measurableSet_coneSet hAm).inter measurableSet_belowShell)
    hdet] at h
  rw [h, hvN, ENNReal.toReal_mul]
  simp
  ring

end Canon.UpperHalfSpace3

end
