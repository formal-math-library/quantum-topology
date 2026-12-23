/-
The derivative of an injective holomorphic function.
-/
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# The derivative of an injective holomorphic function

A holomorphic function injective on an open set of the plane has nowhere vanishing derivative:
its inverse is continuous and holomorphic off the isolated critical values, hence everywhere.

## Main statements

* `StableMappingClass.Moduli.deriv_ne_zero_of_injOn`: the derivative does not vanish.
-/

open Complex Filter Function Set Topology

namespace StableMappingClass.Moduli

/-- The derivative of an injective holomorphic function on an open set does not vanish. -/
theorem deriv_ne_zero_of_injOn {f : ℂ → ℂ} {U : Set ℂ} {c : ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) (hc : c ∈ U) : deriv f c ≠ 0 := by
  intro hzero
  have han : ∀ z ∈ U, AnalyticAt ℂ f z := fun z hz => hf.analyticAt (hU.mem_nhds hz)
  have hnc : ∀ z ∈ U, ¬∀ᶠ w in 𝓝 z, f w = f z := fun z hz hev => by
    obtain ⟨w, hwz, hwU, hne⟩ := ((hev.and (hU.mem_nhds hz)).filter_mono
      nhdsWithin_le_nhds |>.and (eventually_mem_nhdsWithin (s := {z}ᶜ))).exists.imp
      fun w h => (⟨h.1.1, h.1.2, h.2⟩ : f w = f z ∧ w ∈ U ∧ w ≠ z)
    exact hne (hinj hwU hz hwz)
  have hmap : ∀ z ∈ U, 𝓝 (f z) ≤ Filter.map f (𝓝 z) := fun z hz =>
    (han z hz).eventually_constant_or_nhds_le_map_nhds.resolve_left (hnc z hz)
  set g := invFunOn f U
  have hgf : ∀ z ∈ U, g (f z) = z := fun z hz => hinj.leftInvOn_invFunOn hz
  have hgc : ∀ z ∈ U, ContinuousAt g (f z) := fun z hz s hs => by
    rw [hgf z hz] at hs
    rw [Filter.mem_map]
    refine hmap z hz ?_
    rw [Filter.mem_map]
    filter_upwards [hU.mem_nhds hz, hs] with w hw hws
    simpa only [mem_preimage, hgf w hw] using hws
  have hiso : ∀ᶠ z in 𝓝[≠] c, deriv f z ≠ 0 := by
    rcases (han c hc).deriv.eventually_eq_zero_or_eventually_ne_zero with h | h
    · refine absurd ?_ (hnc c hc)
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem h (hU.mem_nhds hc))
      filter_upwards [Metric.ball_mem_nhds c hr] with w hw
      exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected
        (hf.mono fun z hz => (hsub hz).2) (fun z hz => (hsub hz).1) hw (Metric.mem_ball_self hr)
    · exact h
  have hgd : ∀ᶠ w in 𝓝[≠] f c, DifferentiableAt ℂ g w := by
    rw [eventually_nhdsWithin_iff] at hiso ⊢
    have h1 : f '' ({z | z ≠ c → deriv f z ≠ 0} ∩ U) ∈ 𝓝 (f c) :=
      hmap c hc (image_mem_map (inter_mem hiso (hU.mem_nhds hc)))
    filter_upwards [h1] with w hw hwc
    obtain ⟨z, ⟨hz, hzU⟩, rfl⟩ := hw
    have hd : HasDerivAt f (deriv f z) (g (f z)) := by
      rw [hgf z hzU]
      exact (hf.differentiableAt (hU.mem_nhds hzU)).hasDerivAt
    refine (HasDerivAt.of_local_left_inverse (hgc z hzU) hd
      (hz fun h => hwc (by rw [h]; rfl)) ?_).differentiableAt
    filter_upwards [hmap z hzU (image_mem_map (hU.mem_nhds hzU))] with y hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hgf x hx]
  have hgan : AnalyticAt ℂ g (f c) :=
    Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hgd (hgc c hc)
  have hcomp : HasDerivAt (g ∘ f) (deriv g (f c) * deriv f c) c :=
    hgan.differentiableAt.hasDerivAt.comp c (hf.differentiableAt (hU.mem_nhds hc)).hasDerivAt
  have hid : HasDerivAt (g ∘ f) 1 c := (hasDerivAt_id c).congr_of_eventuallyEq (by
    filter_upwards [hU.mem_nhds hc] with z hz
    exact hgf z hz)
  have := hid.unique hcomp
  rw [hzero, mul_zero] at this
  exact one_ne_zero this

end StableMappingClass.Moduli
