/-
Embedded convex bodies of the plane as marked discs.
-/
import Canon.Lemmas.Surface.CrossedBands
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Embedded convex bodies are marked discs

The image of a compact convex set of the plane with an interior point under a continuous
injective map into a Hausdorff space is a marked disc, and any closed chain of arcs in the image
of its frontier may be taken for its chain.  This file contains one lemma.

* `Surface.isMarked_range_of_convex`: the embedded convex body.

The convex body is the image of the closed unit disc under a homeomorphism of the plane which
carries the unit circle onto its frontier, so `Surface.isMarked_range_closedBall` applies; the
points of the image of the frontier are the points at which the image is not planar, and these
are the points of the chain of any marking (`Surface.IsMarked.not_isPlanarAt_iff_of_disc`).
-/

open Set Function Metric Topology

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- **An embedded convex body is a marked disc.**  Let `D` be a compact convex set of the plane
with an interior point and let `φ` be a continuous injective map of `D` into a Hausdorff space.
Then the image of `φ` is a marked disc, with any closed chain of arcs in the image of the
frontier of `D` as its chain. -/
theorem isMarked_range_of_convex [T2Space X] {D : Set ℂ} (hc : Convex ℝ D) (hD : IsCompact D)
    (hne : (interior D).Nonempty) (φ : D → X) (hφ : Continuous φ) (hinj : Injective φ)
    {l : List C(unitInterval, X)} (hl : IsClosedChain l)
    (hsub : ∀ c ∈ l, range c ⊆ φ '' {w | (w : ℂ) ∈ frontier D}) :
    IsMarked (range φ) l 0 0 := by
  obtain ⟨h, -, hcl, hfr⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hne hD.isBounded
  rw [hD.isClosed.closure_eq] at hcl
  -- the closed unit disc is carried onto `D`
  have hmem : ∀ z : closedBall (0 : ℂ) 1, h.symm z ∈ D := by
    intro z
    have hz : (z : ℂ) ∈ h '' D := by
      rw [hcl]
      exact z.2
    obtain ⟨w, hw, hwz⟩ := hz
    rw [← hwz, h.symm_apply_apply]
    exact hw
  let e : C(closedBall (0 : ℂ) 1, X) :=
    ⟨fun z => φ ⟨h.symm z, hmem z⟩,
      hφ.comp ((h.symm.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  have he : Injective e := by
    intro z z' hzz'
    have h1 : h.symm (z : ℂ) = h.symm (z' : ℂ) := congrArg Subtype.val (hinj hzz')
    exact Subtype.ext (h.symm.injective h1)
  have hre : range e = range φ := by
    apply Subset.antisymm
    · rintro _ ⟨z, rfl⟩
      exact ⟨_, rfl⟩
    · rintro _ ⟨w, rfl⟩
      have hw : h (w : ℂ) ∈ closedBall (0 : ℂ) 1 := by
        rw [← hcl]
        exact mem_image_of_mem h w.2
      refine ⟨⟨h w, hw⟩, ?_⟩
      change φ ⟨h.symm (h (w : ℂ)), _⟩ = φ w
      congr 1
      exact Subtype.ext (h.symm_apply_apply _)
  have hm := isMarked_range_closedBall e he (r := 2) le_rfl (fun a => a * Real.pi)
    (fun a _ => by
      have := Real.pi_pos
      push_cast
      nlinarith)
    (by push_cast; ring)
  have hm' : IsMarked (range e) l 0 0 := by
    refine hm.of_subset hl fun p hp => ?_
    obtain ⟨c, hc', hpc⟩ := mem_iUnion₂.1 hp
    obtain ⟨w, hw, rfl⟩ := hsub c hc' hpc
    -- the point comes from a point of the unit circle
    have hw' : h (w : ℂ) ∈ sphere (0 : ℂ) 1 := by
      rw [← hfr]
      exact mem_image_of_mem h hw
    let z : closedBall (0 : ℂ) 1 := ⟨h w, sphere_subset_closedBall hw'⟩
    have hz : e z = φ w := by
      change φ ⟨h.symm (h (w : ℂ)), _⟩ = φ w
      congr 1
      exact Subtype.ext (h.symm_apply_apply _)
    have hnp : ¬ IsPlanarAt (closedBallHomeomorphRange e he z) := by
      rw [isPlanarAt_homeomorph_iff, not_isPlanarAt_closedBall_iff]
      exact mem_sphere_zero_iff_norm.1 hw'
    have h2 := (hm.not_isPlanarAt_iff_of_disc (closedBallHomeomorphRange e he z)).1 hnp
    have h3 : ((closedBallHomeomorphRange e he z : range e) : X) = φ w := hz
    rwa [h3] at h2
  exact hre ▸ hm'

end Surface
