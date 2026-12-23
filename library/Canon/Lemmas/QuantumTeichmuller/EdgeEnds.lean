import Canon.QuantumTeichmuller.Representation
import Mathlib.Analysis.Convex.StdSimplex

/-!
# The ends of an edge of an ideal triangulation

An edge of an ideal triangulation of a punctured surface is an open arc, and each of its two ends
converges to a puncture. The weights of the edges at a puncture are the numbers of their ends that
converge to it.

## Main definitions

* `Surface.PuncturedIdealTriangulation.edgeArc T f k`: the side `k` of the triangle `f`, as an arc in
  the closed surface.

## Main results

* `Surface.PuncturedIdealTriangulation.endCount_eq_ncard`: the weights count the ends.
-/

open Filter Set Topology

namespace Surface.PuncturedIdealTriangulation

variable {Sbar : Type*} [TopologicalSpace Sbar] {P : Set Sbar} {F E : Type*}

/-- The point at time `t` on the way from the corner `k` of a triangle to the corner `k + 1`. -/
noncomputable def sidePoint (k : Fin 3) (t : ℝ) : stdSimplex ℝ (Fin 3) :=
  ⟨(1 - max 0 (min t 1)) • (triangleCorner k : Fin 3 → ℝ) +
      max 0 (min t 1) • (triangleCorner (k + 1) : Fin 3 → ℝ),
    convex_stdSimplex ℝ (Fin 3) (triangleCorner k).2 (triangleCorner (k + 1)).2
      (sub_nonneg.2 (max_le zero_le_one (min_le_right t 1))) (le_max_left 0 _) (sub_add_cancel _ _)⟩

/-- The edge on the side `k` of the triangle `f`, as an arc in the closed surface: at the times
between `0` and `1` it runs through the edge, and its ends are punctures. -/
noncomputable def edgeArc (T : PuncturedIdealTriangulation Sbar P F E) (f : F) (k : Fin 3) (t : ℝ) :
    Sbar :=
  T.toHomeomorph (ClosedRealization.mk T.side f (sidePoint k t))

theorem continuous_edgeArc (T : PuncturedIdealTriangulation Sbar P F E) (f : F) (k : Fin 3) :
    Continuous (T.edgeArc f k) := by
  refine T.toHomeomorph.continuous.comp (continuous_quot_mk.comp (continuous_sigmaMk.comp ?_))
  exact Continuous.subtype_mk (by fun_prop) _

theorem edgeArc_zero (T : PuncturedIdealTriangulation Sbar P F E) (f : F) (k : Fin 3) :
    T.edgeArc f k 0 = T.cornerPoint f k := by
  have h : sidePoint k 0 = triangleCorner k := Subtype.ext (by simp [sidePoint]; rfl)
  rw [edgeArc, h, cornerPoint]

theorem edgeArc_one (T : PuncturedIdealTriangulation Sbar P F E) (f : F) (k : Fin 3) :
    T.edgeArc f k 1 = T.cornerPoint f (k + 1) := by
  have h : sidePoint k 1 = triangleCorner (k + 1) := Subtype.ext (by simp [sidePoint]; rfl)
  rw [edgeArc, h, cornerPoint]

theorem tendsto_edgeArc_iff [T2Space Sbar] (T : PuncturedIdealTriangulation Sbar P F E) (f : F)
    (k : Fin 3) (v : Sbar) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Tendsto (T.edgeArc f k) (𝓝[Ioo 0 1] s) (𝓝 v) ↔ T.edgeArc f k s = v := by
  have h : (𝓝[Ioo 0 1] s).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
    exact hs
  have h' := ((T.continuous_edgeArc f k).tendsto s).mono_left (nhdsWithin_le_nhds (s := Ioo 0 1))
  exact ⟨tendsto_nhds_unique h', fun e => e ▸ h'⟩

/-- **The weight of an edge at a puncture is the number of its ends that converge to the
puncture.** -/
theorem endCount_eq_ncard [T2Space Sbar] (T : PuncturedIdealTriangulation Sbar P F E) (v : Sbar)
    (f : F) (k : Fin 3) : T.endCount v (T.side f k) =
      {s ∈ ({0, 1} : Set ℝ) | Tendsto (T.edgeArc f k) (𝓝[Ioo 0 1] s) (𝓝 v)}.ncard := by
  classical
  have h : {s ∈ ({0, 1} : Set ℝ) | Tendsto (T.edgeArc f k) (𝓝[Ioo 0 1] s) (𝓝 v)} =
      Finset.filter (fun s => T.edgeArc f k s = v) {0, 1} := by
    ext s
    simp only [Finset.coe_filter, Finset.mem_insert, Finset.mem_singleton]
    refine and_congr_right fun hs => T.tendsto_edgeArc_iff f k v ?_
    obtain rfl | rfl := hs <;> simp
  rw [h, ncard_coe_finset, T.endCount_eq v rfl, Finset.filter_insert, Finset.filter_singleton,
    edgeArc_zero, edgeArc_one]
  split_ifs <;> simp

end Surface.PuncturedIdealTriangulation
