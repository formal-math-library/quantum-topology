/-
Motions of translated paths of pointed curves.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Speed

/-!
# Motions of translated paths

Translating the parameter of a path carries its motions to motions.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.IsMotion.of_shift`: translation of time.
-/

noncomputable section

open BordismB CFT Filter Set
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks.PointedCurve

variable {S : MarkedSurface} {m : ℕ}

/-- A motion of a translated path is one of the path. -/
theorem IsMotion.of_shift {c : ℝ → PointedCurve S m} {a t : ℝ}
    {V : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y}
    {ℓ : PointIndex S m → LaurentSeries ℂ} (h : IsMotion (fun τ => c (τ + a)) t V ℓ) :
    IsMotion c (t + a) V ℓ := by
  refine ⟨fun x hx => ?_, fun i => (h.2 i).of_eventuallyEq (Eventually.of_forall fun s => ?_)⟩
  · obtain ⟨z, ⟨U, hU, hs, hh, hb⟩, W, hW, hhol⟩ := h.1 x hx
    have hmap : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
        (fun w : ℝ × S.surface.carrier => (w.1 - a, w.2)) :=
      ((contDiff_id.sub contDiff_const).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    refine ⟨fun τ => z (τ - a), ⟨(fun w : ℝ × S.surface.carrier => (w.1 - a, w.2)) ⁻¹' U,
      hmap.continuous.continuousAt.preimage_mem_nhds (by
        show U ∈ 𝓝 (t + a - a, x)
        rwa [add_sub_cancel_right]),
      hs.comp hmap.contMDiffOn fun w hw => hw, fun τ => ?_, ?_⟩, W, hW, ?_⟩
    · have h' : (c (τ - a + a)).complexStructure.IsHolomorphicOn (z (τ - a))
          {y | (τ - a, y) ∈ U} := hh (τ - a)
      rwa [sub_add_cancel] at h'
    · show Function.Bijective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (z (t + a - a)) x)
      rwa [add_sub_cancel_right]
    · have he : flowSpeed (fun τ => z (τ - a)) (t + a) V = flowSpeed z t V := funext fun y => by
        simp only [flowSpeed]
        rw [deriv_comp_sub_const (f := fun τ => z τ y), add_sub_cancel_right]
        rfl
      rw [he]
      exact hhol
  · simp only [flowSpeed]
    rw [deriv_comp_add_const (f := fun τ => (c τ).coord i ((c (t + a)).coordInv i s))]

end FarTopology.ConformalBlocks.PointedCurve

end
