/-
The currents of trajectories.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Current
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TrajectoryTime

/-!
# The currents of trajectories

The integral of one-forms along a trajectory that runs from a zero of the field to a zero, or along
a closed orbit, is carried along by the flow.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.isInvariant_integral`: lines from zero to zero.
* `SeibergWitten.HeegaardPlug.ExactField.isInvariant_intervalIntegral`: closed orbits.
-/

open Filter Manifold MeasureTheory Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug.ExactField

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {G : ExactField o} {f : M → ℝ}
  {γ : ℝ → M}

theorem contMDiff_gradient (G : ExactField o) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (G.gradient f) :=
  contMDiff_pi_space.2 fun k =>
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn G.isFrame k) hf

/-- The differential of a function that is constant near each zero of the field. -/
theorem isTestForm_gradient (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (h : ∀ x, G.field x = 0 → ∀ᶠ w in 𝓝 x, f w = f x) : G.IsTestForm (G.gradient f) where
  contMDiff := G.contMDiff_gradient hf
  eventuallyEq x hx := by
    filter_upwards [eventually_eventually_nhds.2 (h x hx)] with w hw
    funext k
    have h1 : f =ᶠ[𝓝 w] fun _ => f x := hw
    simp only [gradient, frameDeriv, h1.mfderiv_eq, mfderiv_const]
    rfl

/-- The differential of a function along a trajectory. -/
theorem IsTrajectory.hasDerivAt_gradient (hγ : G.IsTrajectory γ)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (t : ℝ) :
    HasDerivAt (fun t => f (γ t)) (G.gradient f (γ t) ⬝ᵥ G.field (γ t)) t := by
  refine (hγ.hasDerivAt (hf.mdifferentiableAt (by simp))).congr_deriv ?_
  simp only [vector, map_sum, map_smul, dotProduct, gradient, frameDeriv]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem IsTrajectory.continuous_dotProduct (hγ : G.IsTrajectory γ) {η : M → Fin 3 → ℝ}
    (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η) : Continuous fun t => η (γ t) ⬝ᵥ G.field (γ t) :=
  (hη.continuous.comp hγ.continuous).dotProduct (G.contMDiff.continuous.comp hγ.continuous)

/-- The integral along a line from zero to zero exists. -/
theorem IsTestForm.integrable {η : M → Fin 3 → ℝ} (hη : G.IsTestForm η) (hγ : G.IsTrajectory γ)
    {y z : M} (hy : Tendsto γ atBot (𝓝 y)) (hz : Tendsto γ atTop (𝓝 z)) (hy0 : G.field y = 0)
    (hz0 : G.field z = 0) : Integrable fun t => η (γ t) ⬝ᵥ G.field (γ t) := by
  obtain ⟨a, ha⟩ := eventually_atBot.1 (hy.eventually (hη.eventuallyEq y hy0))
  obtain ⟨b, hb⟩ := eventually_atTop.1 (hz.eventually (hη.eventuallyEq z hz0))
  refine (hγ.continuous_dotProduct hη.contMDiff).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := a) (b := b)) fun t ht => ?_)
  have h1 : η (γ t) = 0 := by
    by_contra h1
    exact ht ⟨le_of_not_ge fun h => h1 (ha t h), le_of_not_ge fun h => h1 (hb t h)⟩
  rw [h1, zero_dotProduct]

/-- **The current of a line** from zero to zero. -/
theorem isInvariant_integral (hγ : G.IsTrajectory γ) {y z : M} (hy : Tendsto γ atBot (𝓝 y))
    (hz : Tendsto γ atTop (𝓝 z)) (hy0 : G.field y = 0) (hz0 : G.field z = 0) :
    G.IsInvariant (fun η => ∫ t, η (γ t) ⬝ᵥ G.field (γ t)) ∧
      ∀ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
        (∀ x, G.field x = 0 → ∀ᶠ w in 𝓝 x, f w = f x) →
          ∫ t, G.gradient f (γ t) ⬝ᵥ G.field (γ t) = f z - f y := by
  have h1 {η} (hη : G.IsTestForm η) := hη.integrable hγ hy hz hy0 hz0
  have h2 (f : M → ℝ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
      (h : ∀ x, G.field x = 0 → ∀ᶠ w in 𝓝 x, f w = f x) :
      ∫ t, G.gradient f (γ t) ⬝ᵥ G.field (γ t) = f z - f y :=
    integral_of_hasDerivAt_of_tendsto (hγ.hasDerivAt_gradient hf)
      (h1 (isTestForm_gradient hf h)) ((hf.continuous.tendsto y).comp hy)
      ((hf.continuous.tendsto z).comp hz)
  refine ⟨⟨fun hη hζ => ?_, fun _ h => by simp [h], fun hf h => ?_⟩, h2⟩
  · simp only [Pi.add_apply, add_dotProduct]
    exact integral_add (h1 hη) (h1 hζ)
  · rw [h2 _ hf fun x hx => (h x hx).mono fun w hw => hw.trans (h x hx).self_of_nhds.symm,
      (h y hy0).self_of_nhds, (h z hz0).self_of_nhds]
    exact sub_self 0

/-- **The current of a closed orbit.** -/
theorem isInvariant_intervalIntegral (hγ : G.IsTrajectory γ) {T : ℝ} (hT : γ T = γ 0) :
    G.IsInvariant (fun η => ∫ t in 0..T, η (γ t) ⬝ᵥ G.field (γ t)) ∧
      ∀ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
        ∫ t in 0..T, G.gradient f (γ t) ⬝ᵥ G.field (γ t) = 0 := by
  have h1 {η} (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η) :=
    (hγ.continuous_dotProduct hη).intervalIntegrable (μ := volume) 0 T
  have h2 (f : M → ℝ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      ∫ t in 0..T, G.gradient f (γ t) ⬝ᵥ G.field (γ t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hγ.hasDerivAt_gradient hf t)
      (h1 (G.contMDiff_gradient hf)), hT, sub_self]
  refine ⟨⟨fun hη hζ => ?_, fun _ h => by simp [h], fun hf _ => h2 _ hf⟩, h2⟩
  simp only [Pi.add_apply, add_dotProduct]
  exact intervalIntegral.integral_add (h1 hη.contMDiff) (h1 hζ.contMDiff)

end SeibergWitten.HeegaardPlug.ExactField
