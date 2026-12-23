/-
On the circle times the sphere no flat connection is marked by a circle over a pole.
-/
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Canon.Lemmas.TopologicalTheories.Excision.FlatMarking
import Canon.Lemmas.TopologicalTheories.Excision.SphereCircle

/-!
# No flat marked connection on the circle times the sphere

The chart at the north pole misses the curve, and the chart at the south pole meets it in an axis.
Off the axis the two overlap in a connected set.

## Main results

* `FarTopology.Excision.SphereCircle.not_mem_criticalSet`: without a perturbation no marked
  connection is critical.
-/

noncomputable section

namespace FarTopology.Excision.SphereCircle

open scoped Manifold ContDiff Topology
open Set
open InstantonWeb InstantonWeb.FlatModel

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'

/-- The center of the chart that misses the curve. -/
def upper : Y := point (1, north)

/-- The center of the chart that meets the curve. -/
def lower : Y := point (1, -north)

/-- The north pole is not the south pole. -/
theorem north_ne_neg : north ≠ -north := fun h => by
  have := congrArg (fun p : Sphere => (p : EuclideanSpace ℝ (Fin 3)) 0) h
  simp [north] at this
  linarith

/-- The image of a chart is the domain of its inverse. -/
theorem range_chart (c : Y) : range (sphereAtlas.chart c) = (stdChart c).source :=
  Subset.antisymm (range_subset_iff.2 (chart_mem c)) fun y hy => ⟨coord c y, chart_coord hy⟩

/-- The overlap of the two charts, in the coordinates of the upper one, is space off an axis. -/
theorem preimage_range (x : Coord 3) :
    sphereAtlas.chart upper x ∈ range (sphereAtlas.chart lower) ↔ ¬ (x 1 = 0 ∧ x 2 = 0) := by
  have hs := (mem_stdChart_source upper (chart upper x)).1 (chart_mem upper x)
  have hu : (parts upper).2 = north := by rw [upper, parts_point]
  have hsrc : (parts (chart upper x)).2 ∈
      (chartAt (EuclideanSpace ℝ (Fin 2)) (parts upper).2).source := by
    show (parts (chart upper x)).2 ∈ (stereographic' 2 (-(parts upper).2)).source
    rw [stereographic'_source]
    exact hs.2
  have hx : stdChart upper (chart upper x) = turnOver upper x := (stdChart_rawChart _ _).2
  have e1 : chartAt (EuclideanSpace ℝ (Fin 2)) (parts upper).2 (parts (chart upper x)).2 0 =
      x 1 := by
    rw [← stdChart_succ upper _ 0, hx]
    simp [turnOver_apply]
  have e2 : chartAt (EuclideanSpace ℝ (Fin 2)) (parts upper).2 (parts (chart upper x)).2 1 =
      x 2 := by
    rw [← stdChart_succ upper _ 1, hx]
    simp [turnOver_apply]
  rw [range_chart, mem_stdChart_source, show (parts lower).2 = -north by rw [lower, parts_point],
    neg_neg, ← e1, ← e2]
  refine ⟨fun h h' => h.2 ?_, fun h => ⟨?_, fun h' => h ?_⟩⟩
  · rw [← hu, ← chartAt_sphere_eq_zero_iff hsrc]
    exact coord_ext fun k => by fin_cases k <;> simp [h'.1, h'.2]
  · rw [show (parts lower).1 = (parts upper).1 by rw [lower, upper, parts_point, parts_point]]
    exact hs.1
  · rw [← hu, ← chartAt_sphere_eq_zero_iff hsrc] at h'
    simp [h']

/-- Space off an axis is connected. -/
theorem isPreconnected_offAxis : IsPreconnected {x : Coord 3 | ¬ (x 1 = 0 ∧ x 2 = 0)} := by
  have hc : IsConnected ({0}ᶜ : Set ℂ) := isConnected_compl_singleton_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num) 0
  have hf : Continuous fun p : ℝ × ℂ => pt p.1 p.2.re p.2.im :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by fin_cases k <;> fun_prop)
  have e : {x : Coord 3 | ¬ (x 1 = 0 ∧ x 2 = 0)} =
      (fun p : ℝ × ℂ => pt p.1 p.2.re p.2.im) '' (univ ×ˢ {0}ᶜ) := by
    ext x
    refine ⟨fun h => ⟨(x 0, ⟨x 1, x 2⟩), ⟨mem_univ _, fun h0 => h ?_⟩,
      coord_ext fun k => by fin_cases k <;> simp⟩, ?_⟩
    · exact ⟨congrArg Complex.re h0, congrArg Complex.im h0⟩
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩ ⟨h1, h2⟩
      exact hp (Complex.ext (by simpa using h1) (by simpa using h2))
  rw [e]
  exact (isPreconnected_univ.prod hc.isPreconnected).image _ hf.continuousOn

/-- **No marked connection is critical without a perturbation.** -/
theorem not_mem_criticalSet (c : MarkedConnection sphereAtlas (univ : Set Y) curve) :
    c.form ∉ criticalForms sphereMetric ([] : Perturbation sphereAtlas univ curve) c.spin := by
  intro hc
  have hflat : ∀ i x μ ν, curvature c.form i x μ ν = 0 := fun i x μ ν =>
    ParallelFrame.curvature_eq_zero sphereMetric c.spin hc (mem_univ x) μ ν
  have hinj : ∀ i, Function.Injective (sphereAtlas.chart i) := fun i x y h => by
    rw [← coord_chart i x, ← coord_chart i y]
    exact congrArg (coord i) h
  refine FlatMarking.not_isMarking c.spin (fun _ => rfl) hinj c.isConnection hflat
    (plus := upper) (minus := lower) (m := lower) ?_ ?_ ?_ ?_ ?_ c.isMarking
  · rw [range_chart]
    intro y hy
    refine ⟨mem_univ y, ?_⟩
    rintro (h | h)
    · exact h
    · refine ((mem_stdChart_source upper y).1 hy).2 ?_
      rw [show (parts upper).2 = north by rw [upper, parts_point]]
      exact h
  · rw [range_chart, range_chart]
    rintro y ⟨hy, hw⟩
    rw [mem_stdChart_source] at hy ⊢
    refine ⟨?_, ?_⟩
    · rw [show (parts upper).1 = (parts lower).1 by rw [lower, upper, parts_point, parts_point]]
      exact hy.1
    · rw [show (parts upper).2 = north by rw [upper, parts_point]]
      exact hw
  · rw [show sphereAtlas.chart upper ⁻¹' range (sphereAtlas.chart lower) =
      {x : Coord 3 | ¬ (x 1 = 0 ∧ x 2 = 0)} from Set.ext preimage_range]
    exact isPreconnected_offAxis
  · show (parts lower).2 = -north
    rw [lower, parts_point]
  · rw [range_chart]
    exact mem_chart_source _ lower

end FarTopology.Excision.SphereCircle

end
