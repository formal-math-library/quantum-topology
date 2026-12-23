import Canon.Other.Proofs.Lemmas.Knot.SatelliteClosure.LinearFrame
import Canon.Other.Proofs.Lemmas.Knot.KnotCurve
import Canon.Other.Proofs.Lemmas.Knot.Tube.FrameMap
import Canon.Other.Proofs.Lemmas.Manifold.LocalDegree

/-!
# The frame map of an orientation-preserving tube

A smooth orientation-preserving tube, cut off away from its core and read in space, is a frame map:
its disc does not have to be reflected.

## Main results

* `Canon.exists_isFrameMap_tubeFrame_of_orientation`
* `Canon.IsFrameMap.exists_axisKnot`: the axis of a frame map is a knot.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff Real ComplexConjugate
open Canon.GaussIntegral Canon.SphereThree

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

private abbrev cylinder : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1) × ℂ)
    (ModelProd (EuclideanSpace ℝ (Fin 1)) ℂ) :=
  (𝓡 1).prod 𝓘(ℝ, ℂ)

/-- The axis of a frame map is a knot. -/
theorem IsFrameMap.exists_axisKnot {G : ℝ → ℂ → E} (hG : IsFrameMap G) :
    ∃ K : Knot, K.curve = fun x => G x 0 :=
  ⟨Knot.ofCurve (fun x => G x 0) hG.contDiff_axis hG.periodic_axis hG.deriv_axis_ne_zero
    fun s t e => by
      obtain ⟨k, rfl⟩ := hG.injective_axis s t e
      simp, rfl⟩

/-- The coordinates of the cylinder in terms of `(exp (i t), x + i y)`. -/
private def cylinderCoord : E →L[ℝ] ℝ × ℂ :=
  ((2 * π)⁻¹ • EuclideanSpace.proj (0 : Fin 3)).prod
    (((EuclideanSpace.proj (1 : Fin 3)).smulRight (1 : ℂ)) +
      (EuclideanSpace.proj (2 : Fin 3)).smulRight Complex.I)

private lemma circle_cylinderCoord (u : E) :
    (Circle.exp (2 * π * (cylinderCoord u).1), (cylinderCoord u).2) = circlePlane u := by
  rw [circlePlane_apply]
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · show Circle.exp (2 * π * ((2 * π)⁻¹ * u 0)) = _
    rw [mul_inv_cancel_left₀ Real.two_pi_pos.ne']
  all_goals simp [cylinderCoord]

variable {τ : SolidTorus → SphereThree}

/-- An orientation-preserving smooth tube whose core avoids the north pole gives, read in space
with its disc cut off, a frame map. -/
theorem exists_isFrameMap_tubeFrame_of_orientation (hs : IsSmoothTube τ)
    (ho : IsOrientationPreservingTube τ) (hN : northPole ∉ tubeCore τ) :
    ∃ (f : Circle × ℂ → SphereThree) (ρ : ℝ), IsOpenEmbedding f ∧
      ContMDiff cylinder (𝓡 3) ∞ f ∧ (∀ p, Injective (mfderiv cylinder (𝓡 3) f p)) ∧
      (∀ p : SolidTorus, τ p = f (p.1, p.2)) ∧ 0 < ρ ∧
      (∀ z : Circle, ∀ ζ : ℂ, ‖ζ‖ < ρ → f (z, ζ) ≠ northPole) ∧ IsFrameMap (tubeFrame f ρ) := by
  obtain ⟨f, hf, hfs, hfi, hfτ⟩ := hs
  obtain ⟨g, hg, hgτ, hgo⟩ := ho
  have hcore : ∀ z, f (z, 0) ≠ northPole := fun z e =>
    hN ⟨z, by rw [comp_apply, hfτ]; exact e⟩
  obtain ⟨ρ, hρ, hρf⟩ := exists_radius_ne_northPole hf.continuous hcore
  have hcases := exists_isFrameMap_tubeFrame hfs hρ hρf hf.injective hfi
  refine ⟨f, ρ, hf, hfs, hfi, hfτ, hρ, hρf, contDiff_tubeFrame hfs hρ hρf,
    fun x ζ => hcases.elim (·.periodic x ζ) fun h => by simpa using h.periodic x (conj ζ),
    fun x x' e => hcases.elim (·.injective_axis x x' e) fun h =>
      h.injective_axis x x' (by simpa using e), fun x => ?_⟩
  rw [(tubeFrame_eventuallyEq hρ x).fderiv_eq]
  set D' := fderiv ℝ (spaceLift f) (x, 0)
  have hD' : HasFDerivAt (spaceLift f) D' (x, 0) :=
    ((contDiffAt_spaceLift hfs (p := (x, 0)) (hcore _)).differentiableAt (by simp)).hasFDerivAt
  have hinj : Injective D' := injective_fderiv_spaceLift hfs hfi (hcore _)
  set u : E := (2 * π * x) • EuclideanSpace.single 0 1 with hu
  have hu' : cylinderCoord u = (x, 0) := by
    simp [hu, cylinderCoord]
    field_simp
  set F : E → E := fun v => ofSphereThree (f (circlePlane v)) with hF
  have hFe : F = spaceLift f ∘ cylinderCoord := funext fun v => by
    rw [hF, comp_apply, spaceLift, circle_cylinderCoord]
  set D := D'.comp cylinderCoord
  have hd : HasFDerivAt F D u := by
    rw [hFe]
    exact (hu'.symm ▸ hD').comp u cylinderCoord.hasFDerivAt
  have hne : f (circlePlane u) ≠ northPole := by
    rw [← circle_cylinderCoord, hu']
    exact hcore _
  -- the two extensions of the tube agree near the core
  have hdisc : ∀ᶠ v in 𝓝 u, g (circlePlane v) = f (circlePlane v) := by
    have hc : ∀ᶠ v in 𝓝 u, ‖(circlePlane v).2‖ < 1 :=
      ((continuous_norm.comp (continuous_snd.comp circlePlane.continuous)).continuousAt
        (x := u)).eventually_lt_const (by simp [← circle_cylinderCoord, hu'])
    filter_upwards [hc] with v hv
    have h := (hgτ ((circlePlane v).1, ⟨(circlePlane v).2, mem_closedBall_zero_iff.2 hv.le⟩))
    rw [hfτ] at h
    exact h.symm
  have hdet : 0 < D.det := by
    have hne' : LinearMap.det (D : E →ₗ[ℝ] E) ≠ 0 := fun h0 => by
      obtain ⟨v, hv0, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
      have e : cylinderCoord v = cylinderCoord 0 :=
        hinj ((LinearMap.mem_ker.1 hv0).trans (by simp))
      have h1 := congrArg Prod.fst e
      have h2 := congrArg Prod.snd e
      simp [cylinderCoord, Complex.ext_iff, Real.pi_ne_zero] at h1 h2
      exact hv (by ext i; fin_cases i <;> simp [h1, h2.1, h2.2])
    have hd' : HasFDerivAt (fun v => ofSphereThree (g (circlePlane v)))
        ((D.toContinuousLinearEquivOfDetNeZero hne' : E →L[ℝ] E)) u :=
      (hd.congr_of_eventuallyEq
        (hdisc.mono fun v hv => congrArg ofSphereThree hv)).congr_fderiv
          (ContinuousLinearMap.ext fun _ => rfl)
    refine (isOrientationPreservingAt_iff_det_pos hd' ?_).1 (hgo u ?_)
    · filter_upwards [hdisc.eventually_nhds, (hfs.comp contMDiff_circlePlane).continuous
        |>.continuousAt.eventually_ne hne] with v hv hv'
      have hc : ContinuousAt F v := by
        rw [hFe]
        refine (contDiffAt_spaceLift hfs ?_).continuousAt.comp cylinderCoord.continuous.continuousAt
        simpa [circle_cylinderCoord] using hv'
      exact hc.congr (hv.mono fun w hw => (congrArg ofSphereThree hw).symm)
    · show g (circlePlane u) ≠ northPole
      rwa [hdisc.self_of_nhds]
  have e : ∀ a b c : ℝ, D' (a, ⟨b, c⟩) =
      D (((2 * π) * a) • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 +
        c • EuclideanSpace.single 2 1) := fun a b c => by
    refine congrArg D' (Prod.ext ?_ (Complex.ext ?_ ?_)) <;> simp [cylinderCoord]
    field_simp
  rw [show ((1 : ℝ), (0 : ℂ)) = (1, ⟨0, 0⟩) from rfl, show ((0 : ℝ), (1 : ℂ)) = (0, ⟨1, 0⟩) from rfl,
    show ((0 : ℝ), Complex.I) = (0, ⟨0, 1⟩) from rfl, e, e, e, triple_map]
  refine mul_pos hdet ?_
  simp [triple_def, Real.pi_pos]

end Canon
