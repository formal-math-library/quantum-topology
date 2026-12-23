/-
Small energy on a strip bounds the velocity of a solution on the strip.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.EpsRegularity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.MeanValue
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.VelocityBochner

/-!
# The velocity of a solution under small energy

The Bochner inequality of the velocity has the form of the mean value inequality on the cylinder,
with a flux and an error bounded by the supremum over the slices.  So the selection argument
bounds the squared norm of the velocity linearly by a small energy, with constants which depend
on the perturbation alone.  The equation is needed only near the strip.

## Main results

* `FarTopology.InstantonClosed.exists_mean_value_velocity`: the mean value inequality of the
  velocity.
* `FarTopology.InstantonClosed.exists_velocityDensity_le_of_integral_le`: small energy on a strip
  bounds the velocity on the half strip.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed Manifold

section Path

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The inner product of two smooth families is a smooth family. -/
theorem isSmoothFamily_inner {F G : ℝ → M → ℍ[ℝ]} (hF : IsSmoothFamily F)
    (hG : IsSmoothFamily G) : IsSmoothFamily fun t x => ⟪F t x, G t x⟫ :=
  contMDiff_bilin (innerSL ℝ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℝ) hF hG

/-- The squared norm of a smooth path of forms is a smooth family. -/
theorem isSmoothFamily_velocityDensity {v : ℝ → Form M} (hv : IsSmoothPath v) :
    IsSmoothFamily fun t x => velocityDensity (v t) x := by
  simp only [velocityDensity, ← real_inner_self_eq_norm_sq, Fin.sum_univ_three]
  exact ((isSmoothFamily_inner (hv 0) (hv 0)).add (isSmoothFamily_inner (hv 1) (hv 1))).add
    (isSmoothFamily_inner (hv 2) (hv 2))

/-- The time component of the flux of two smooth paths is a smooth family. -/
theorem isSmoothFamily_fluxTime {v w : ℝ → Form M} (hv : IsSmoothPath v) (hw : IsSmoothPath w) :
    IsSmoothFamily fun t x => fluxTime (v t) (w t) x := by
  simp only [fluxTime, Fin.sum_univ_three]
  exact ((isSmoothFamily_inner (hv 0) (hw 0)).add (isSmoothFamily_inner (hv 1) (hw 1))).add
    (isSmoothFamily_inner (hv 2) (hw 2))

/-- The components along the frame of the flux of two smooth paths are smooth families. -/
theorem isSmoothFamily_fluxSpace {v w : ℝ → Form M} (hv : IsSmoothPath v) (hw : IsSmoothPath w)
    (b : Fin 3) : IsSmoothFamily fun t x => fluxSpace (v t) (w t) b x :=
  (isSmoothFamily_inner (hv (b + 2)) (hw (b + 1))).sub
    (isSmoothFamily_inner (hv (b + 1)) (hw (b + 2)))

end Path

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  (P : PerturbationFamily e) (π : P.Element)

/-- **The mean value inequality of the velocity of a solution near a slab.** -/
theorem exists_mean_value_velocity : ∃ C r₀ : ℝ, 0 < C ∧ 0 < r₀ ∧
    ∀ {A : ℝ → Form M}, IsSmoothPath A → (∀ t, IsConnection (A t)) →
      ∀ t ρ B, 0 < ρ → ρ ≤ r₀ →
      (∀ s, |s - t| ≤ ρ → ∀ᶠ q in 𝓝 s, formVelocity A q = vectorField P π (A q)) →
      (∀ s y, |s - t| ≤ ρ → velocityDensity (formVelocity A s) y ≤ B) → ∀ x,
        velocityDensity (formVelocity A t) x ≤ C * ((ρ ^ 4)⁻¹ *
          (∫ s in (t - ρ)..(t + ρ),
            ∫ y, velocityDensity (formVelocity A s) y ∂frameVolume e.toFun) +
          ρ * B + ρ ^ 2 * (1 + √B) * B) := by
  obtain ⟨C, r₀, hC, hr₀, hmv⟩ := exists_mean_value e
  obtain ⟨C', hC', hbo⟩ := exists_bochner_velocity_le P π
  refine ⟨C * (1 + 2 * C'), r₀, by positivity, hr₀, fun {A} hA hA' t ρ B hρ hρ₀ hflow hub x => ?_⟩
  have hv := isSmoothPath_formVelocity hA
  have hw := isSmoothPath_velocityResidual (e := e) hA
  replace hbo := hbo hA hA'
  set v := formVelocity A
  set w := velocityResidual e A
  have hu0 : ∀ s y, 0 ≤ velocityDensity (v s) y := fun s y =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := (hu0 t x).trans (hub t x (by simpa using hρ.le))
  have hp := isSmoothFamily_fluxTime hv hw
  have hq := isSmoothFamily_fluxSpace hv hw
  have hineq : ∀ s ∈ Icc (t - ρ) (t + ρ), ∀ y, |2 * fluxTime (v s) (w s) y| ≤ 2 * C' * B ∧
      (∀ b, |2 * fluxSpace (v s) (w s) b y| ≤ 2 * C' * B) ∧
      deriv (fun r => 2 * fluxTime (v r) (w r) y) s +
          frameDiv e (fun b z => 2 * fluxSpace (v s) (w s) b z) y -
            2 * C' * ((1 + √B) * B) - 0 * velocityDensity (v s) y ≤
        deriv (deriv fun r => velocityDensity (v r) y) s +
          frameLaplacian e (velocityDensity (v s)) y := fun s hs y => by
    have hst : |s - t| ≤ ρ := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨h1, h2, h3⟩ := hbo s (hflow s hst) B hB (fun z => hub s z hst) y
    refine ⟨?_, fun b => ?_, ?_⟩
    · rw [abs_mul, abs_two]
      linarith
    · rw [abs_mul, abs_two]
      linarith [h2 b]
    have hdiv : frameDiv e (fun b z => 2 * fluxSpace (v s) (w s) b z) y =
        2 * frameDiv e (fluxSpace (v s) (w s)) y := by
      rw [frameDiv, frameDiv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [show frameDeriv e.toFun b (fun z => 2 * fluxSpace (v s) (w s) b z) y =
          2 * frameDeriv e.toFun b (fluxSpace (v s) (w s) b) y from
        frameDeriv_clm_apply e.toFun b (ContinuousLinearMap.mul ℝ ℝ 2)
          ((contMDiff_slice (hq b) s).mdifferentiableAt (by simp))]
      ring
    rw [deriv_const_mul _ ((contDiff_time hp y).differentiable (by simp) s), hdiv,
      zero_mul, sub_zero]
    linarith
  refine (hmv _ _ _ (isSmoothFamily_velocityDensity hv)
    (contMDiff_const.mul hp) (fun b => contMDiff_const.mul (hq b)) hu0 t (2 * C' * B)
    (2 * C' * ((1 + √B) * B)) 0 ρ (by positivity) (by positivity) le_rfl hρ hρ₀ hineq x).trans ?_
  have hU : 0 ≤ (ρ ^ 4)⁻¹ *
      ∫ s in (t - ρ)..(t + ρ), ∫ y, velocityDensity (v s) y ∂frameVolume e.toFun :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith) fun s _ =>
      integral_nonneg (hu0 s))
  rw [mul_assoc C]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have h1 : 0 ≤ ρ * B + ρ ^ 2 * ((1 + √B) * B) := by positivity
  nlinarith [mul_nonneg hC' hU]

/-- **Small energy on a strip bounds the velocity on the half strip** of a solution near the
strip. -/
theorem exists_velocityDensity_le_of_integral_le : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ {A : ℝ → Form M}, IsSmoothPath A → (∀ t, IsConnection (A t)) → ∀ t₀ r : ℝ, 0 < r →
      (∀ s, |s - t₀| ≤ r → ∀ᶠ q in 𝓝 s, formVelocity A q = vectorField P π (A q)) →
      (∫ s in (t₀ - r)..(t₀ + r),
          ∫ y, velocityDensity (formVelocity A s) y ∂frameVolume e.toFun) ≤ ε →
      ∀ t x, |t - t₀| ≤ r / 2 → velocityDensity (formVelocity A t) x ≤
        C * (∫ s in (t₀ - r)..(t₀ + r),
          ∫ y, velocityDensity (formVelocity A s) y ∂frameVolume e.toFun) *
            ((r ^ 4)⁻¹ + 1) := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := CompactSpace.isFiniteMeasure
  obtain ⟨C₁, ρ₀, hC₁, hρ₀, hmv⟩ := exists_mean_value_velocity P π
  obtain ⟨ε, C, hε, hC, hsel⟩ :=
    exists_forall_le_of_integral_le (frameVolume e.toFun) hC₁ hρ₀
  refine ⟨ε, C, hε, hC, fun {A} hA hA' t₀ r hr hflow => ?_⟩
  exact hsel (fun s y => velocityDensity (formVelocity A s) y)
    (isSmoothFamily_velocityDensity (isSmoothPath_formVelocity hA)).continuous
    (fun s y => Finset.sum_nonneg fun _ _ => sq_nonneg _) t₀ r hr
    fun t ρ B hρ hρ' hin hB => hmv hA hA' t ρ B hρ hρ'
      (fun s hs => hflow s ((abs_sub_le s t t₀).trans (by linarith))) hB

end FarTopology.InstantonClosed

end
