/-
The standard handlebody is the closure of its interior.
-/
import Canon.Lemmas.Manifold3.HandlebodySurface

/-!
# The standard handlebody is the closure of its interior

Every point of the disc with `g` holes is a limit of interior points: a point of the outer
circle is approached along its radius, and a point of the circle about a hole is approached
along the ray from the centre of the hole.  Hence the disc with holes and the standard
handlebody are the closures of their interiors.

## Main statements

* `Manifold3.closure_interior_discWithHoles`, `Manifold3.closure_interior_handlebody`.
-/

open Set Metric Topology Filter

namespace Manifold3

/-- A point of the outer circle of the disc with holes is a limit of interior points. -/
theorem mem_closure_interior_discWithHoles_of_norm_eq {g : ℕ} {z : ℂ} (hz : ‖z‖ = g + 1) :
    z ∈ closure (interior (discWithHoles g)) := by
  have hg : (0 : ℝ) < g + 1 := by positivity
  have ht : Tendsto (fun t : ℝ => (1 - t) • z) (𝓝[>] 0) (𝓝 z) := by
    have h : Tendsto (fun t : ℝ => (1 - t) • z) (𝓝 0) (𝓝 ((1 - (0 : ℝ)) • z)) :=
      ((continuous_const.sub continuous_id).smul continuous_const).tendsto 0
    rw [sub_zero, one_smul] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (g + 1) by positivity)] with t ht'
  have h1 : t * (g + 1) < 1 := (lt_div_iff₀ hg).1 ht'.2
  have h2 : 0 ≤ 1 - t := by nlinarith [ht'.1]
  have hn : ‖(1 - t) • z‖ = (1 - t) * (g + 1) := by
    rw [norm_smul, Real.norm_of_nonneg h2, hz]
  rw [interior_discWithHoles]
  refine ⟨by rw [hn]; nlinarith [ht'.1], fun k hk => ?_⟩
  have h3 : ‖(1 - t) • z‖ - ‖(k : ℂ)‖ ≤ ‖(1 - t) • z - k‖ := norm_sub_norm_le _ _
  have h4 : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
  rw [hn, Complex.norm_natCast] at h3
  nlinarith

/-- A point of the circle about a hole of the disc with holes is a limit of interior points. -/
theorem mem_closure_interior_discWithHoles_of_norm_sub_eq {g k : ℕ} (hk : k < g) {z : ℂ}
    (hz : ‖z - k‖ = 1 / 4) : z ∈ closure (interior (discWithHoles g)) := by
  have ht : Tendsto (fun t : ℝ => z + t • (z - k)) (𝓝[>] 0) (𝓝 z) := by
    have h : Tendsto (fun t : ℝ => z + t • (z - k)) (𝓝 0) (𝓝 (z + (0 : ℝ) • (z - k))) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
    rw [zero_smul, add_zero] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht'
  have e : z + t • (z - k) - k = (1 + t) • (z - k) := by
    rw [add_smul, one_smul]
    ring
  have hn : ‖z + t • (z - k) - k‖ = (1 + t) / 4 := by
    rw [e, norm_smul, Real.norm_of_nonneg (by linarith [ht'.1]), hz]
    ring
  have h4 : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
  rw [interior_discWithHoles]
  refine ⟨?_, fun j hj => ?_⟩
  · have h1 : ‖z + t • (z - k)‖ ≤ ‖z + t • (z - k) - k‖ + ‖(k : ℂ)‖ := by
      have := norm_add_le (z + t • (z - k) - k) (k : ℂ)
      rwa [sub_add_cancel] at this
    rw [hn, Complex.norm_natCast] at h1
    linarith [ht'.2]
  · by_cases hjk : j = k
    · rw [hjk, hn]
      linarith [ht'.1]
    · have h1 : ‖(k : ℂ) - j‖ ≤ ‖z + t • (z - k) - j‖ + ‖z + t • (z - k) - k‖ := by
        have := norm_sub_le (z + t • (z - k) - j) (z + t • (z - k) - k)
        rwa [sub_sub_sub_cancel_left] at this
      have h2 := HandlebodyBoundary.one_le_norm_natCast_sub (Ne.symm hjk)
      rw [hn] at h1
      linarith [ht'.2]

/-- The disc with `g` holes is the closure of its interior. -/
theorem closure_interior_discWithHoles (g : ℕ) :
    closure (interior (discWithHoles g)) = discWithHoles g := by
  refine (closure_minimal interior_subset (isClosed_discWithHoles g)).antisymm fun z hz => ?_
  by_cases hi : z ∈ interior (discWithHoles g)
  · exact subset_closure hi
  · have hf : z ∈ frontier (discWithHoles g) := by
      rw [(isClosed_discWithHoles g).frontier_eq]
      exact ⟨hz, hi⟩
    rw [frontier_discWithHoles] at hf
    rcases hf.2 with h | ⟨k, hk, h⟩
    · exact mem_closure_interior_discWithHoles_of_norm_eq h
    · exact mem_closure_interior_discWithHoles_of_norm_sub_eq hk h

/-- The standard handlebody is the closure of its interior. -/
theorem closure_interior_handlebody (g : ℕ) :
    closure (interior (handlebody g)) = handlebody g := by
  rw [interior_handlebody, closure_prod_eq, closure_interior_discWithHoles,
    closure_Ioo (zero_ne_one' ℝ), handlebody]

end Manifold3
