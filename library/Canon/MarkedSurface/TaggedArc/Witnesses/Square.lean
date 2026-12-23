/-
The closed disc with four marked points on its boundary circle, with its two diameters.
-/
import Canon.MarkedSurface.TaggedArc.Witnesses.SquareGeometry
import Canon.Surface.IdealTriangulation.Witnesses.DiscSquare
import Canon.MarkedSurface.TaggedArc.Witnesses.DiscArcs
import Mathlib.Tactic

/-!
# The disc with four marked points

The closed disc with the points `(0, -1)`, `(1, 0)`, `(0, 1)`, `(-1, 0)` marked is the unpunctured
square.  Its two diameters represent arcs.
-/

open Set Metric Manifold Module
open scoped Manifold Topology ContDiff

noncomputable section

namespace MarkedSurface.SquareModel

/-- The marked points as a set: the marks of `Surface.MarkedSquare`. -/
theorem coe_marked : (marked : Set Disc) = Surface.MarkedSquare.marks := by
  ext y
  rw [Finset.mem_coe, mem_marked_iff]
  rfl

/-- A diameter represents an arc exactly if it cuts out no unpunctured monogon or
digon. -/
theorem isSimpleArcCurve_diameter_iff (k : Fin 2) :
    IsSimpleArcCurve (𝓡∂ 2) marked (diameter k) ↔
      ¬ CutsOutUnpuncturedPolygon (𝓡∂ 2) marked (diameter k) := by
  obtain ⟨hw, he, hs, hn⟩ := diameterPath_ends
  refine and_iff_right ⟨diameterPath k, continuous_diameterPath k, range_diameterPath k,
    ?_, ?_, ?_, ?_⟩
  · fin_cases k
    · exact hw ▸ (by simp [marked])
    · exact hs ▸ (by simp [marked])
  · fin_cases k
    · exact he ▸ (by simp [marked])
    · exact hn ▸ (by simp [marked])
  · intro s t h
    left
    have h1 := (diameterPath_val k s).1
    rw [h, (diameterPath_val k t).1] at h1
    exact Subtype.ext (by linarith)
  · intro t h0 h1
    have h0' : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h => h0 (Subtype.ext h.symm)
    have h1' : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => h1 (Subtype.ext h)
    have hb : diameterPath k t ∉ (𝓡∂ 2).boundary Disc := by
      rw [mem_boundary_iff]
      fin_cases k <;> simp [diameterPath] <;> exact ⟨by linarith, h0⟩
    refine ⟨fun hm => hb ?_, hb⟩
    exact Surface.MarkedSquare.marks_subset_boundary (coe_marked ▸ hm)

/-- A diameter does not cut out an unpunctured monogon or digon: each of its two sides has a
marked point which is not on it. -/
theorem not_cutsOut_diameter (k : Fin 2) :
    ¬ CutsOutUnpuncturedPolygon (𝓡∂ 2) marked (diameter k) := by
  refine DiscModel.not_cutsOut_of_cover marked (fun i : Bool => side k (cond i 1 (-1))) ?_
    (fun i => ?_) (fun i => ?_) ?_ fun i => ?_
  · refine eq_empty_iff_forall_notMem.2 fun v hv => ?_
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior v hv
    have h1 : ∀ w ∈ interior (ClosedBall.val '' diameter k), w (1 - k) = 0 := by
      intro w hw
      obtain ⟨y, hy, rfl⟩ := interior_subset hw
      exact hy
    have h2 := h1 (v + EuclideanSpace.single (1 - k) (r / 2)) <| hball <| by
      simp [dist_eq_norm, abs_of_pos hr]
      linarith
    simp [h1 v hv] at h2
    linarith
  · rintro v ⟨hv1, hv2⟩
    refine ⟨mem_ball_zero_iff.2 hv1, ?_⟩
    rintro ⟨y, hy, rfl⟩
    rw [show y.val (1 - k) = 0 from hy, mul_zero] at hv2
    exact lt_irrefl 0 hv2
  · refine Convex.isPreconnected ?_
    have h1 : Convex ℝ {v : EuclideanSpace ℝ (Fin 2) | ‖v‖ < 1} := by
      have h := convex_ball (E := EuclideanSpace ℝ (Fin 2)) (0 : EuclideanSpace ℝ (Fin 2)) 1
      rwa [show ball (0 : EuclideanSpace ℝ (Fin 2)) 1 = {v | ‖v‖ < 1} from by
        ext; simp] at h
    exact h1.inter (convex_halfSpace_gt
      ((cond i (1 : ℝ) (-1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 - k)).toLinearMap).isLinear) 0)
  · rintro v ⟨hv1, hv2⟩
    rcases lt_trichotomy (v (1 - k)) 0 with h | h | h
    · exact mem_iUnion.2 ⟨false, mem_ball_zero_iff.1 hv1, by simpa using h⟩
    · exact absurd ⟨ClosedBall.mk v (mem_ball_zero_iff.1 hv1).le, h, rfl⟩ hv2
    · exact mem_iUnion.2 ⟨true, mem_ball_zero_iff.1 hv1, by simpa using h⟩
  · have hb : |cond i (1 : ℝ) (-1)| = 1 := by cases i <;> simp
    refine ⟨ClosedBall.mk (EuclideanSpace.single (1 - k) (cond i (1 : ℝ) (-1))) ?_, ?_, ?_, ?_⟩
    · simp [hb]
    · rw [mem_marked_iff]
      fin_cases k <;> cases i <;> simp
    · intro h
      have : (EuclideanSpace.single (1 - k) (cond i (1 : ℝ) (-1))) (1 - k) = 0 := h
      cases i <;> simp at this
    · refine mem_closure_of_tendsto
        (f := fun t : ℝ => t • EuclideanSpace.single (1 - k) (cond i (1 : ℝ) (-1)))
        (b := 𝓝[<] (1 : ℝ)) ?_ ?_
      · have hcts : Continuous fun t : ℝ =>
            t • EuclideanSpace.single (1 - k) (cond i (1 : ℝ) (-1)) := by fun_prop
        simpa using (hcts.tendsto 1).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
        refine ⟨?_, ?_⟩
        · simp [norm_smul, hb, abs_of_pos ht.1]; exact ht.2
        · cases i <;> simp <;> linarith [ht.1]

/-- A diameter represents an arc of the square. -/
theorem isSimpleArcCurve_diameter (k : Fin 2) : IsSimpleArcCurve (𝓡∂ 2) marked (diameter k) :=
  (isSimpleArcCurve_diameter_iff k).2 (not_cutsOut_diameter k)

/-- The arc of a diameter. -/
def diameterArc (k : Fin 2) : Arc (𝓡∂ 2) marked :=
  Arc.mk _ (isSimpleArcCurve_diameter k)

end MarkedSurface.SquareModel
