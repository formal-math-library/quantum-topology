/-
Compact cone manifolds have finite volume.
-/
import Canon.Hyperbolic.ConeVolume
import Canon.Lemmas.Hyperbolic.Branched.AxisChart
import Canon.Lemmas.Hyperbolic.HausdorffVolume

/-!
# The volume of a compact cone manifold

A ball of a cone manifold is covered by finitely many sectors, which are isometric to bounded sets
of hyperbolic space.  So a compact cone manifold has finite volume.

## Main result

* `RefinedNotions.metricVolume_lt_top`
-/

noncomputable section

open Set Metric MeasureTheory Topology Hyperbolic Hyperbolic.ConeModel Hyperbolic.InfiniteCone

namespace RefinedNotions

/-- A set with the distances of a bounded set of hyperbolic space has finite volume. -/
theorem measure_image_lt_top {T Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : T → Y} {g : T → UpperHalfSpace} {s : Set T}
    (h : ∀ p ∈ s, ∀ q ∈ s, dist (f p) (f q) = dist (g p) (g q)) {x : UpperHalfSpace} {r : ℝ}
    (hg : MapsTo g s (ball x r)) : (μHE[3] : Measure Y) (f '' s) < ⊤ := by
  choose t hts htg using fun u : g '' s => u.2
  have hj : Isometry fun u => f (t u) := Isometry.of_dist_eq fun u v => by
    rw [h _ (hts u) _ (hts v), htg, htg]
    rfl
  have himg : f '' s = (fun u => f (t u)) '' univ := by
    rw [image_univ]
    refine Subset.antisymm (image_subset_iff.2 fun p hp => ⟨⟨g p, mem_image_of_mem g hp⟩, ?_⟩)
      (range_subset_iff.2 fun u => mem_image_of_mem f (hts u))
    rw [← dist_eq_zero, h _ (hts _) _ hp, htg, dist_self]
  rw [himg, hj.euclideanHausdorffMeasure_image,
    ← isometry_subtype_coe.euclideanHausdorffMeasure_image, image_univ, Subtype.range_coe]
  refine (measure_mono hg.image_subset).trans_lt ?_
  rw [← UpperHalfSpace.volume_eq_euclideanHausdorffMeasure]
  exact measure_ball_lt_top

/-- **A compact cone manifold has finite volume.** -/
theorem metricVolume_lt_top {N : Type*} [MetricSpace N] [CompactSpace N] {K : Set N} {α : N → ℝ}
    (hN : IsConeManifold N K α) : deformedVolume.metricVolume N < ⊤ := by
  let _ : MeasurableSpace N := borel N
  have : BorelSpace N := ⟨rfl⟩
  refine isCompact_univ.measure_lt_top_of_nhdsWithin fun y _ => ?_
  rw [nhdsWithin_univ]
  by_cases hy : y ∈ K
  · obtain ⟨C, -⟩ := Branched.exists_axisChart (hN.2 y hy).1 hy (hN.2 y hy).2
    have hδ : 0 < min (C.angle / 2) Real.pi := lt_min (half_pos C.angle_pos) Real.pi_pos
    set δ := min (C.angle / 2) Real.pi
    let s : ℤ → Set InfiniteCone := fun k =>
      {p ∈ ball (axisPt 0) C.radius | |p.ang - k * δ| ≤ δ / 2}
    obtain ⟨M, hM⟩ := exists_nat_gt (C.angle / 2 / δ + 1)
    refine ⟨ball y C.radius, ball_mem_nhds y C.radius_pos, (measure_mono (fun x hx => ?_)).trans_lt
      (measure_biUnion_lt_top (Set.finite_Icc (-(M : ℤ)) M) (f := fun k => C.fold '' s k)
        fun k _ => measure_image_lt_top (g := toHalfSpace) (x := toHalfSpace (axisPt 0))
          (r := C.radius) (fun p hp q hq => ?_) fun p hp => ?_)⟩
    · obtain ⟨p, hp, rfl, h⟩ := C.exists_fold hx 0
      have h1 : |p.ang| ≤ C.angle / 2 := by
        rcases h with h | h
        · rw [p.ang_eq_zero h, abs_zero]
          exact (half_pos C.angle_pos).le
        · rwa [sub_zero] at h
      obtain ⟨k, hk⟩ := exists_int_abs_sub_le hδ 0 p.ang
      rw [zero_add, abs_sub_comm] at hk
      have h2 : |(k : ℝ)| ≤ M := by
        have h3 := abs_sub_abs_le_abs_sub (k * δ) p.ang
        rw [abs_mul, abs_of_pos hδ, abs_sub_comm (k * δ)] at h3
        have h4 : |(k : ℝ)| ≤ C.angle / 2 / δ + 1 := by
          rw [div_add_one hδ.ne', le_div_iff₀ hδ]
          linarith
        exact h4.trans hM.le
      have h3 : -(M : ℤ) ≤ k ∧ k ≤ M := by exact_mod_cast abs_le.1 h2
      exact mem_biUnion h3 ⟨p, ⟨hp, hk⟩, rfl⟩
    · have h1 : |p.ang - q.ang| ≤ δ := by
        have := abs_sub_le p.ang (k * δ) q.ang
        rw [abs_sub_comm (k * δ) q.ang] at this
        linarith [hp.2, hq.2]
      rw [C.dist_fold hp.1 hq.1 (Or.inr (Or.inr (h1.trans (min_le_left _ _)))),
        dist_toHalfSpace_of_abs_le (h1.trans (min_le_right _ _))]
    · exact (dist_toHalfSpace_le p (axisPt 0)).trans_lt hp.1
  · obtain ⟨ε, hε, f, hf, himg⟩ := hN.1 y hy
    refine ⟨ball y ε, ball_mem_nhds y hε, ?_⟩
    rw [← image_id (ball y ε)]
    exact measure_image_lt_top (f := id) (g := f) (fun p hp q hq => (hf p hp q hq).symm)
      (mapsTo_iff_image_subset.2 himg.subset)
end RefinedNotions
