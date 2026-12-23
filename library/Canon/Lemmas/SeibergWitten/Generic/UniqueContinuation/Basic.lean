/-
Functions constant along a frame.
-/
import Canon.Lemmas.Manifold.Divergence.ChartDensity
import Canon.Lemmas.Manifold.MFDerivZero

/-!
# Functions constant along a frame

* `Manifold.eventually_eq_of_frameDeriv_eq_zero`: a function with zero derivatives along a frame is
  locally constant.
* `Manifold.eq_of_frameDeriv_eq_zero`: a function with zero derivatives along a frame of a connected
  manifold is constant.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A function whose derivatives along a frame vanish near a point is constant near the point. -/
theorem eventually_eq_of_frameDeriv_eq_zero (he : IsLocalFrameOn I E ∞ e univ) {f : M → V}
    {x₀ : M} (hf : ∀ᶠ x in 𝓝 x₀, MDifferentiableAt I 𝓘(ℝ, V) f x)
    (hd : ∀ᶠ x in 𝓝 x₀, ∀ i, frameDeriv e i f x = 0) : ∀ᶠ x in 𝓝 x₀, f x = f x₀ := by
  obtain ⟨U, hUs, hU, hx₀⟩ := eventually_nhds_iff.1 (hf.and hd)
  refine eventually_eq_of_mfderiv_eq_zero hU (fun y hy => (hUs y hy).1) (fun y hy => ?_) hx₀
  refine ContinuousLinearMap.coe_injective ((he.toBasisAt (mem_univ y)).ext fun i => ?_)
  rw [he.toBasisAt_coe]
  exact (hUs y hy).2 i

/-- On a connected manifold a function whose derivatives along a frame vanish is constant. -/
theorem eq_of_frameDeriv_eq_zero [PreconnectedSpace M] (he : IsLocalFrameOn I E ∞ e univ)
    {f : M → V} (hf : MDifferentiable I 𝓘(ℝ, V) f) (hd : ∀ i x, frameDeriv e i f x = 0)
    (x y : M) : f x = f y :=
  ((IsLocallyConstant.iff_eventually_eq f).2 fun _ => eventually_eq_of_frameDeriv_eq_zero he
    (.of_forall fun z => hf z) (.of_forall fun z i => hd i z)).apply_eq_of_preconnectedSpace x y

end Manifold
