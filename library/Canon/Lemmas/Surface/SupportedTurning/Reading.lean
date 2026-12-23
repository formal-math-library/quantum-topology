/-
The derivative of a map of a surface read in a trivialisation.
-/
import Canon.Lemmas.Surface.SupportedTurning.FrameReading
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Readings of derivatives in a trivialisation

A trivialisation `τ` of the tangent bundle of a surface that is continuous on the bundle reads
the derivative of a map that is smooth on an open set as a family of linear maps of the plane that
is continuous there.

## Main results

* `Surface.exists_continuous_reading`: the family.
-/

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Surface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℝ, ℂ) ∞ X]
  {τ : ∀ x : X, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℂ}

/-- **The reading of a derivative.**  A trivialisation reads the derivative of a map that is
smooth on an open set as a family of linear maps of the plane, continuous on this set. -/
theorem exists_continuous_reading
    (hτc : Continuous fun v : TangentBundle 𝓘(ℝ, ℂ) X => τ v.1 v.2) (hτ : ∀ x, Injective (τ x))
    {ψ : X → X} {W : Set X} (hW : IsOpen W) (hψ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 ψ W) :
    ∃ M : X → ℂ →L[ℝ] ℂ, ContinuousOn M W ∧
      ∀ x v, M x (τ x v) = τ (ψ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ x v) := by
  let A : X → ℂ →L[ℝ] ℂ := fun x => τ x
  let B : X → ℂ →L[ℝ] ℂ := fun x => (τ (ψ x)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ x)
  have hA : ∀ x, (A x).IsInvertible := fun x =>
    ⟨(LinearEquiv.ofBijective (A x : ℂ →ₗ[ℝ] ℂ)
      ⟨hτ x, LinearMap.injective_iff_surjective.1 (hτ x)⟩).toContinuousLinearEquiv, by ext; rfl⟩
  refine ⟨fun x => (B x).comp (A x).inverse, ?_, fun x v => ?_⟩
  swap
  · show B x ((A x).inverse (A x v)) = _
    exact congrArg (B x) ((hA x).inverse_apply_self (show ℂ from v))
  refine fun x₀ hx₀W => ContinuousAt.continuousWithinAt ?_
  -- near each point read both in a parametrised chart
  set c := chartAt ℂ x₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (c.isOpen_inter_preimage_symm hW) _
    ⟨c.map_source (mem_chart_source ℂ x₀),
      show c.symm (c x₀) ∈ W by rwa [c.left_inv (mem_chart_source ℂ x₀)]⟩
  set u := OpenPartialHomeomorph.univBall (c x₀) r
  have hus : u.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hut : u.target = Metric.ball (c x₀) r := OpenPartialHomeomorph.univBall_target _ hr
  have hu : ∀ z, u z ∈ c.target :=
    fun z => (hball (hut ▸ u.map_source (hus ▸ mem_univ z))).1
  set f : ℂ → X := c.symm ∘ u
  set e : X → ℂ := u.symm ∘ c
  have hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f :=
    ((contMDiffOn_chart_symm (n := ∞)).of_le (by simp)).comp_contMDiff
      (OpenPartialHomeomorph.contDiff_univBall.contMDiff) hu
  set U := c.source ∩ c ⁻¹' Metric.ball (c x₀) r
  have hU : IsOpen U := c.isOpen_inter_preimage Metric.isOpen_ball
  have he : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 e U :=
    (OpenPartialHomeomorph.contDiffOn_univBall_symm (c := c x₀) (r := r) (n := 1)).contMDiffOn.comp
      (((contMDiffOn_chart (n := ∞)).of_le (by simp)).mono inter_subset_left) fun x hx => hx.2
  have hef : ∀ z, e (f z) = z := fun z => by
    show u.symm (c (c.symm (u z))) = z
    rw [c.right_inv (hu z), u.left_inv (hus ▸ mem_univ z)]
  have hfU : ∀ z, f z ∈ U := fun z => ⟨c.map_target (hu z), by
    show c (c.symm (u z)) ∈ Metric.ball (c x₀) r
    rw [c.right_inv (hu z)]
    exact hut ▸ u.map_source (hus ▸ mem_univ z)⟩
  have hfe : ∀ x ∈ U, f (e x) = x := fun x hx => by
    show c.symm (u (u.symm (c x))) = x
    rw [u.right_inv (hut.symm ▸ hx.2), c.left_inv hx.1]
  have hfW : ∀ z, f z ∈ W := fun z => (hball (hut ▸ u.map_source (hus ▸ mem_univ z))).2
  have hψf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (ψ ∘ f) := hψ.comp_contMDiff hf hfW
  set R := fun z => (frameReading τ (ψ ∘ f) z).comp (frameReading τ f z).inverse
  have hRz : ∀ z, (frameReading τ f z).IsInvertible := fun z => by
    have hi := injective_frameReading hτ hf hU he hfU hef z
    exact ⟨(LinearEquiv.ofBijective (frameReading τ f z : ℂ →ₗ[ℝ] ℂ)
      ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩).toContinuousLinearEquiv, by ext; rfl⟩
  have hR : Continuous R := by
    refine (continuous_frameReading hτc hψf).clm_comp (continuous_iff_continuousAt.2 fun z => ?_)
    obtain ⟨E, hE⟩ := hRz z
    refine ContinuousAt.comp (g := ContinuousLinearMap.inverse) ?_
      (continuous_frameReading hτc hf).continuousAt
    rw [← hE]
    exact (contDiffAt_map_inverse (n := 1) E).continuousAt
  have hx₀ : x₀ ∈ U := ⟨mem_chart_source ℂ x₀, Metric.mem_ball_self hr⟩
  refine ContinuousAt.congr (hR.continuousAt.comp (he.continuousOn.continuousAt (hU.mem_nhds hx₀)))
    (eventually_of_mem (hU.mem_nhds hx₀) fun x hx => ?_)
  have key : ∀ z, R z = (B (f z)).comp (A (f z)).inverse := fun z =>
      ContinuousLinearMap.ext fun w => by
    obtain ⟨v, rfl⟩ : ∃ v, frameReading τ f z v = w :=
      LinearMap.injective_iff_surjective.1 (injective_frameReading hτ hf hU he hfU hef z) w
    show frameReading τ (ψ ∘ f) z ((frameReading τ f z).inverse (frameReading τ f z v)) =
      B (f z) ((A (f z)).inverse (A (f z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z v)))
    refine Eq.trans (congrArg _ ((hRz z).inverse_apply_self v))
      (Eq.trans ?_ (congrArg (B (f z)) ((hA _).inverse_apply_self _)).symm)
    rw [frameReading, mfderiv_comp z
      ((hψ.contMDiffAt (hW.mem_nhds (hfW z))).mdifferentiableAt one_ne_zero)
      (hf.mdifferentiableAt one_ne_zero)]
    rfl
  show R (e x) = _
  rw [key, hfe x hx]

end Surface
