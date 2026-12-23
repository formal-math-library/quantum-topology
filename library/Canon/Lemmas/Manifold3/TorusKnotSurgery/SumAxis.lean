/-
Extending a map of the 3-sphere over the axis of a rotation by the parametrization of a new solid
torus.
-/
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold3.OrientedSurgeryUnique
import Canon.Lemmas.Manifold3.TorusKnotSurgery.SumCoord

/-!
# Extension over the axis

The axis of the 3-sphere is its circle of points `(a, 0)`, with the standard tube
`(t, w) ↦ (e^{it}, w) / √(1 + ‖w‖²)`.  Let `F` be defined off the axis and let `h` parametrize a
solid torus of a manifold `M`, such that `F (tube (t, w)) = h (R (t, w))` for small `w ≠ 0`, where
`R` fixes the core and preserves orientation along it.  Then `F` extends by `h` to the axis as a
local diffeomorphism, which preserves orientation on every preconnected set off the axis that
reaches the axis.

## Main results

* `Manifold3.TorusKnotSum.extendAxis`: the extension.
* `Manifold3.TorusKnotSum.isLocalDiffeomorphAt_extendAxis`,
  `Manifold3.TorusKnotSum.contMDiffAt_extendAxis_axis`, `Manifold3.TorusKnotSum.injOn_extendAxis`.
-/

open Set Filter Topology
open scoped Manifold ContDiff
open Metric Manifold3.WeightedAction

noncomputable section

namespace Manifold3.TorusKnotSum

/-- The first coordinate of the tube map around the axis. -/
theorem fstCoord_tubeMap (t : ℝ) (w : ℂ) :
    fstCoord (Knot.SphereTube.tubeMap 0 (t, w)) =
      ((Knot.SphereTube.rho (t, w))⁻¹ : ℝ) * Complex.exp (t * Complex.I) :=
  Knot.SphereTube.zCoord_tubeFun 0 (t, w)

/-- The second coordinate of the tube map around the axis. -/
theorem sndCoord_tubeMap (t : ℝ) (w : ℂ) :
    sndCoord (Knot.SphereTube.tubeMap 0 (t, w)) = ((Knot.SphereTube.rho (t, w))⁻¹ : ℝ) * w := by
  have h : Knot.SphereTube.twist 0 (t, w) = w := by simp [Knot.SphereTube.twist]
  exact (Knot.SphereTube.wCoord_tubeFun 0 (t, w)).trans (by rw [h])

/-- The tube map meets the axis only at `w = 0`. -/
theorem sndCoord_tubeMap_eq_zero_iff (t : ℝ) (w : ℂ) :
    sndCoord (Knot.SphereTube.tubeMap 0 (t, w)) = 0 ↔ w = 0 := by
  simp [sndCoord_tubeMap, (Knot.SphereTube.rho_pos (t, w)).ne']

/-- A point of the axis is the point of the tube with its angle. -/
theorem tubeMap_arg_fstCoord {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : sndCoord x = 0) :
    Knot.SphereTube.tubeMap 0 (Complex.arg (fstCoord x), 0) = x := by
  have h1 : ‖fstCoord x‖ = 1 := by
    have := norm_sq_add_norm_sq x
    rw [hx, norm_zero] at this
    nlinarith [norm_nonneg (fstCoord x)]
  refine ext_coord ?_ (by rw [sndCoord_tubeMap, mul_zero, hx])
  have hρ : Knot.SphereTube.rho (Complex.arg (fstCoord x), (0 : ℂ)) = 1 := by
    simp [Knot.SphereTube.rho]
  rw [fstCoord_tubeMap, hρ, inv_one, Complex.ofReal_one, one_mul]
  conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (fstCoord x), h1, Complex.ofReal_one, one_mul]

variable {M : Type*}

/-- The map `F` off the axis, extended to the axis by the core of `h`. -/
def extendAxis (F : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (h : ℝ × ℂ → M) (x : sphere (0
    : EuclideanSpace ℝ (Fin 4)) 1) : M :=
  if sndCoord x = 0 then h (Complex.arg (fstCoord x), 0) else F x

/-- Off the axis the extension is the given map. -/
theorem extendAxis_of_ne {F : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {h : ℝ × ℂ → M} {x :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : sndCoord x ≠ 0) :
    extendAxis F h x = F x :=
  if_neg hx

/-- Near a point off the axis the extension is the given map. -/
theorem extendAxis_eventuallyEq {F : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {h : ℝ × ℂ → M}
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : sndCoord x ≠ 0) :
    extendAxis F h =ᶠ[𝓝 x] F := by
  filter_upwards [(isOpen_ne_fun continuous_sndCoord continuous_const).mem_nhds hx] with y hy
    using if_neg hy

variable [TopologicalSpace M] [T2Space M] {F : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {h : ℝ
    × ℂ → M} {R : ℝ × ℂ → ℝ × ℂ} {δ : ℝ}

/-- The core of `h` has period `2π`, and the extension reads `h ∘ R` near it. -/
theorem extendAxis_tubeMap (hh : Continuous h) (hδ : 0 < δ)
    (heq : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ < δ → F (Knot.SphereTube.tubeMap 0 (t, w)) = h (R (t, w)))
    (hR : ∀ t, ContinuousAt R (t, 0)) (hR0 : ∀ t, R (t, 0) = (t, 0)) {t : ℝ} {w : ℂ}
    (hw : ‖w‖ < δ) :
    extendAxis F h (Knot.SphereTube.tubeMap 0 (t, w)) = h (R (t, w)) := by
  by_cases hw0 : w = 0
  · subst hw0
    rw [extendAxis, if_pos ((sndCoord_tubeMap_eq_zero_iff t 0).2 rfl), hR0]
    set t' := Complex.arg (fstCoord (Knot.SphereTube.tubeMap 0 (t, 0)))
    have hx : Knot.SphereTube.tubeMap 0 (t', 0) = Knot.SphereTube.tubeMap 0 (t, 0) :=
      tubeMap_arg_fstCoord ((sndCoord_tubeMap_eq_zero_iff t 0).2 rfl)
    obtain ⟨-, k, hk⟩ := Knot.SphereTube.tubeMap_injective 0 hx
    -- approach the core from the two parameters
    have lim : ∀ τ, Tendsto (fun z => h (R (τ, z))) (𝓝[≠] (0 : ℂ)) (𝓝 (h (τ, 0))) := fun τ => by
      have h2 : ContinuousAt (fun z => h (R (τ, z))) 0 :=
        hh.continuousAt.comp ((hR τ).comp (continuous_const.prodMk continuous_id).continuousAt)
      have h3 := h2.tendsto
      rw [hR0] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique ((lim t').congr' ?_) (lim t)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hδ),
      self_mem_nhdsWithin] with z hz hz0
    rw [mem_ball_zero_iff] at hz
    rw [← heq t' z hz0 hz, ← heq t z hz0 hz, show t' = t + k * (2 * Real.pi) by linarith]
    refine congrArg F ?_
    have hp := fun τ => Knot.SphereTube.tubeMap_add_two_pi 0 τ z
    exact (Function.Periodic.int_mul (f := fun τ => Knot.SphereTube.tubeMap 0 (τ, z)) hp k) t
  · rw [extendAxis_of_ne (mt (sndCoord_tubeMap_eq_zero_iff t w).1 hw0), heq t w hw0 hw]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- In the tube around the axis the extension reads `h ∘ R` near the core. -/
theorem eventually_extendAxis_tubeMap (hhs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ h) (hδ : 0 < δ)
    (heq : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ < δ → F (Knot.SphereTube.tubeMap 0 (t, w)) = h (R (t, w)))
    (hR : ∀ t, ContDiffAt ℝ ∞ R (t, 0)) (hR0 : ∀ t, R (t, 0) = (t, 0)) (t : ℝ) :
    (fun z => extendAxis F h (Knot.SphereTube.tubeMap 0 z)) =ᶠ[𝓝 (t, (0 : ℂ))] h ∘ R := by
  filter_upwards [(isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds
    (show ‖(t, (0 : ℂ)).2‖ < δ by simpa using hδ)] with z hz
  exact extendAxis_tubeMap hhs.continuous hδ heq (fun τ => (hR τ).continuousAt) hR0
    (t := z.1) (w := z.2) hz

/-- The extension is smooth and preserves orientation at the points of the axis. -/
theorem contMDiffAt_extendAxis_axis (hhs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ h)
    (hho : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves oM h)
    (hδ : 0 < δ)
    (heq : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ < δ → F (Knot.SphereTube.tubeMap 0 (t, w)) = h (R (t, w)))
    (hR : ∀ t, ContDiffAt ℝ ∞ R (t, 0)) (hR0 : ∀ t, R (t, 0) = (t, 0))
    (hRo : ∀ t, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex) R (t, 0))
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : sndCoord x = 0) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (extendAxis F h) x ∧
      (Manifold.sphereOrientation 3).PreservesAt oM (extendAxis F h) x := by
  obtain ⟨t, rfl⟩ : ∃ t, Knot.SphereTube.tubeMap 0 (t, 0) = x := ⟨_, tubeMap_arg_fstCoord hx⟩
  have hT := Knot.SphereTube.preservesOrientation_tube 0 0 (t, 0)
  have hTs := (Knot.SphereTube.tube 0).contMDiff_self 0 (t, 0)
  have hev := eventually_extendAxis_tubeMap hhs hδ heq hR hR0 t
  have hcomp : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (h ∘ R) (t, 0) :=
    (hhs _).comp _ (hR t).contMDiffAt
  have hsm : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (extendAxis F h) (Knot.SphereTube.tubeMap 0 (t, 0)) :=
    Manifold.contMDiffAt_of_comp_eventuallyEq (f := (Knot.SphereTube.tube 0) 0) (by simp) hTs
      (SurgeryData.bijective_mfderiv_of_preservesAt hT) hcomp hev
  refine ⟨hsm, Manifold.Orientation.PreservesAt.of_comp_right
    (j := (Knot.SphereTube.tube 0) 0) hT ?_ (hsm.mdifferentiableAt (by simp))
    (hTs.mdifferentiableAt (by simp))⟩
  exact (Manifold.Orientation.PreservesAt.comp (hho _) (hRo t)
    ((hhs _).mdifferentiableAt (by simp))
    ((hR t).differentiableAt (by simp)).mdifferentiableAt).congr_of_eventuallyEq hev.symm

/-- The points of a set off the axis, together with the axis, when the axis lies in the open set
that they make up, form a preconnected set as soon as the points off the axis do. -/
theorem isPreconnected_of_axis {Ω : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hΩ : IsOpen Ω)
    (hax : ∀ x, sndCoord x = 0 → x ∈ Ω)
    (hconn : IsPreconnected {x ∈ Ω | sndCoord x ≠ 0}) : IsPreconnected Ω := by
  refine hconn.subset_closure (fun x hx => hx.1) fun x hxΩ => ?_
  by_cases hx : sndCoord x = 0
  · have hc : Continuous fun z : ℂ =>
        Knot.SphereTube.tubeMap 0 (Complex.arg (fstCoord x), z) :=
      (Knot.SphereTube.contMDiff_tubeMap 0).continuous.comp (continuous_const.prodMk continuous_id)
    have h1 : Tendsto (fun z : ℂ => Knot.SphereTube.tubeMap 0 (Complex.arg (fstCoord x), z))
        (𝓝[≠] 0) (𝓝 x) := by
      have := hc.tendsto 0
      rw [tubeMap_arg_fstCoord hx] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h1 ?_
    filter_upwards [h1.eventually (hΩ.mem_nhds (hax x hx)), self_mem_nhdsWithin] with z hz hz0
    exact ⟨hz, mt (sndCoord_tubeMap_eq_zero_iff _ z).1 hz0⟩
  · exact subset_closure ⟨hxΩ, hx⟩

variable {Ω : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- **The extension is an orientation-preserving local diffeomorphism.** -/
theorem isLocalDiffeomorphAt_extendAxis (hΩ : IsOpen Ω) (hax : ∀ x, sndCoord x = 0 → x ∈ Ω)
    (hconn : IsPreconnected {x ∈ Ω | sndCoord x ≠ 0})
    (hF : ∀ x ∈ Ω, sndCoord x ≠ 0 → ContMDiffAt (𝓡 3) (𝓡 3) ∞ F x ∧
      Function.Bijective (mfderiv (𝓡 3) (𝓡 3) F x))
    (hhs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ h)
    (hho : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves oM h)
    (hδ : 0 < δ)
    (heq : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ < δ → F (Knot.SphereTube.tubeMap 0 (t, w)) = h (R (t, w)))
    (hR : ∀ t, ContDiffAt ℝ ∞ R (t, 0)) (hR0 : ∀ t, R (t, 0) = (t, 0))
    (hRo : ∀ t, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex) R (t, 0))
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ Ω) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (extendAxis F h) x ∧
      (Manifold.sphereOrientation 3).PreservesAt oM (extendAxis F h) x := by
  have key : ∀ y ∈ Ω, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (extendAxis F h) y ∧
      Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (extendAxis F h) y) := by
    intro y hy
    by_cases hy0 : sndCoord y = 0
    · obtain ⟨h1, h2⟩ := contMDiffAt_extendAxis_axis (F := F) hhs hho hδ heq hR hR0 hRo hy0
      exact ⟨h1, SurgeryData.bijective_mfderiv_of_preservesAt h2⟩
    · refine ⟨(hF y hy hy0).1.congr_of_eventuallyEq (extendAxis_eventuallyEq hy0), ?_⟩
      rw [(extendAxis_eventuallyEq hy0).mfderiv_eq]
      exact (hF y hy hy0).2
  refine ⟨Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (by filter_upwards [hΩ.mem_nhds hx] with y hy using (key y hy).1) (key x hx).2, ?_⟩
  let x₀ := Knot.SphereTube.tubeMap 0 ((0 : ℝ), (0 : ℂ))
  have hx₀ : sndCoord x₀ = 0 := (sndCoord_tubeMap_eq_zero_iff 0 0).2 rfl
  exact Manifold.Orientation.PreservesAt.of_isPreconnected (isPreconnected_of_axis hΩ hax hconn)
    (fun y hy => (key y hy).1.of_le (by simp)) (fun y hy => (key y hy).2) (hax x₀ hx₀)
    (contMDiffAt_extendAxis_axis (F := F) hhs hho hδ heq hR hR0 hRo hx₀).2 hx

omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- The extension is injective if `F` is, and the core of `h` is embedded and avoids its image. -/
theorem injOn_extendAxis (hinj : InjOn F {x ∈ Ω | sndCoord x ≠ 0})
    (hcore : ∀ t t' : ℝ, h (t, 0) = h (t', 0) → ∃ k : ℤ, t - t' = k * (2 * Real.pi))
    (havoid : ∀ x ∈ Ω, sndCoord x ≠ 0 → ∀ t, F x ≠ h (t, 0)) :
    InjOn (extendAxis F h) Ω := by
  intro x hx y hy hxy
  by_cases hx0 : sndCoord x = 0 <;> by_cases hy0 : sndCoord y = 0
  · rw [extendAxis, if_pos hx0, extendAxis, if_pos hy0] at hxy
    obtain ⟨k, hk⟩ := hcore _ _ hxy
    rw [← tubeMap_arg_fstCoord hx0, ← tubeMap_arg_fstCoord hy0,
      show Complex.arg (fstCoord x) = Complex.arg (fstCoord y) + k * (2 * Real.pi) by linarith]
    exact (Function.Periodic.int_mul (f := fun τ => Knot.SphereTube.tubeMap 0 (τ, (0 : ℂ)))
      (fun τ => Knot.SphereTube.tubeMap_add_two_pi 0 τ 0) k) _
  · rw [extendAxis, if_pos hx0, extendAxis_of_ne hy0] at hxy
    exact absurd hxy.symm (havoid y hy hy0 _)
  · rw [extendAxis_of_ne hx0, extendAxis, if_pos hy0] at hxy
    exact absurd hxy (havoid x hx hx0 _)
  · rw [extendAxis_of_ne hx0, extendAxis_of_ne hy0] at hxy
    exact hinj ⟨hx, hx0⟩ ⟨hy, hy0⟩ hxy

end Manifold3.TorusKnotSum
