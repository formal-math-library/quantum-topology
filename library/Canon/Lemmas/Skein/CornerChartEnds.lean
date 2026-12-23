/-
Charts at a boundary puncture: a corner arc has ends, and a compact surface has no puncture.
-/
import Canon.Skein.MullerBasis
import Canon.Lemmas.Skein.CornerPair
import Canon.Lemmas.Skein.MullerEndsUnit
import Canon.Lemmas.Skein.PuncturedEdges

/-!
# Charts at a boundary puncture and the ends of a corner arc

A chart of a surface at a boundary puncture (`Skein.IsCornerChart`) sends the boundary points of
the half-plane other than the origin to boundary points.  So a tangle whose bands are the image
of the standard corner arc under such a chart and a change of heights has an end point, the
image of the lower end of the standard arc.  The chart is a closed embedding of the standard
half-disc without the origin, which is not compact: a compact surface has no such chart.

## Main statements

* `Skein.IsCornerChart.mem_boundary`: the images of the boundary points are boundary points.
* `Skein.IsCornerChart.boundary_nonempty`: a surface with a chart at a boundary puncture has a
  boundary point.
* `Skein.IsCornerChart.mem_endPoints`: the image of the point `(0, -1)` at height `0` is an end
  point of a tangle whose bands are the image of the standard corner arc.
* `Skein.IsCornerChart.false_of_compactSpace`: a compact surface has no chart at a boundary
  puncture.
* `Skein.PuncturedHalfPlane.isCornerChart_incl`: the identity is a chart of the half-plane
  without the origin at its boundary puncture, the origin.
* `Skein.PuncturedHalfPlane.not_isUnit_mk_cornerTangle`: the class of the arc around the origin
  is not a unit of the skein algebra of the half-plane without the origin, when `q + q⁻¹ = 1`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open PuncturedHalfPlane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {ψ : EuclideanHalfSpace 2 → S}

/-- A chart at a boundary puncture sends the boundary points of the half-plane other than the
origin to boundary points of the surface. -/
theorem IsCornerChart.mem_boundary (hψ : IsCornerChart I ψ) {s : ℝ} (hs : s ≠ 0) :
    ψ (bd s) ∈ I.boundary S :=
  (hψ.2.2 _ (bd_ne_zero hs)).2 (by rw [bd]; exact pt_val_zero 0 s le_rfl)

/-- A surface with a chart at a boundary puncture has a boundary point. -/
theorem IsCornerChart.boundary_nonempty (hψ : IsCornerChart I ψ) : (I.boundary S).Nonempty :=
  ⟨_, hψ.mem_boundary one_ne_zero⟩

/-- The point `(0, -1)` of the half-plane at height `0` is a point of the standard corner arc. -/
theorem bd_neg_one_mem_cornerArc : (bd (-1), (0 : ℝ)) ∈ cornerArc := by
  refine ⟨?_, ?_⟩
  · change 4 * (bd (-1)).val 0 = 1 - (bd (-1)).val 1 ^ 2
    rw [bd, pt_val_zero, pt_val_one]
    norm_num
  · change |(0 : ℝ) - (1 + (bd (-1)).val 1) / 2| ≤ 1 / 4
    rw [bd, pt_val_one]
    norm_num

/-- **A corner arc has an end.**  If the bands of a tangle without labels whose end locus is the
boundary of the surface are the image of the standard corner arc under a chart at a boundary
puncture and a map of heights, then the image of the point `(0, -1)` at height `0` is an end
point of the tangle. -/
theorem IsCornerChart.mem_endPoints (hψ : IsCornerChart I ψ) {f : ℝ → ℝ}
    {T : StatedTangle I (I.boundary S) Unit} (hT : T.1.1 = Prod.map ψ f '' cornerArc) :
    (ψ (bd (-1)), f 0) ∈ T.endPoints := by
  refine ⟨(), ?_⟩
  rw [StatedTangle.ends_eq_inter_boundary, hT]
  exact ⟨⟨_, bd_neg_one_mem_cornerArc, rfl⟩,
    Height.mem_boundary_prod_real_iff.2 (hψ.mem_boundary (by norm_num))⟩

/-- The origin is a limit of points of the standard half-disc other than the origin. -/
theorem zero_mem_closure_standardHalfDisc_diff :
    (0 : EuclideanHalfSpace 2) ∈ closure (standardHalfDisc \ {0}) := by
  have h0 : bd 0 = 0 := ext_val (by rw [bd, pt_val_zero]; rfl) (by rw [bd, pt_val_one]; rfl)
  have hsub : bd '' Ioc (0 : ℝ) 3 ⊆ standardHalfDisc \ {0} := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨fun k => ?_, bd_ne_zero hs.1.ne'⟩
    fin_cases k
    · change |(bd s).val 0| ≤ 3
      rw [bd, pt_val_zero, abs_zero]
      norm_num
    · change |(bd s).val 1| ≤ 3
      rw [bd, pt_val_one, abs_of_pos hs.1]
      exact hs.2
  have hcl : (0 : ℝ) ∈ closure (Ioc (0 : ℝ) 3) := by
    rw [closure_Ioc (by norm_num)]
    exact ⟨le_rfl, by norm_num⟩
  have h := closure_mono hsub (image_closure_subset_closure_image continuous_bd ⟨0, hcl, rfl⟩)
  rwa [h0] at h

/-- **A compact surface has no boundary puncture.**  A chart at a boundary puncture is a closed
embedding of the standard half-disc without the origin, which is not compact; so a compact
surface has no such chart. -/
theorem IsCornerChart.false_of_compactSpace [CompactSpace S] (hψ : IsCornerChart I ψ) : False := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have hc : CompactSpace ↥(standardHalfDisc \ ({0} : Set (EuclideanHalfSpace 2))) :=
    hψ.2.1.compactSpace
  have hK : IsCompact (standardHalfDisc \ ({0} : Set (EuclideanHalfSpace 2))) :=
    isCompact_iff_compactSpace.2 hc
  have h0 := hK.isClosed.closure_eq ▸ zero_mem_closure_standardHalfDisc_diff
  exact h0.2 rfl

namespace PuncturedHalfPlane

/-- The identity of the half-plane away from the origin is a chart of the half-plane without the
origin at a boundary puncture: the origin is a boundary puncture of this surface. -/
theorem isCornerChart_incl : IsCornerChart (𝓡∂ 2) incl :=
  ⟨contMDiffOn_incl.continuousOn,
    isClosedEmbedding_incl PuncturedBoundary.isClosed_standardHalfDisc,
    fun _ hx => incl_mem_boundary_iff hx⟩

/-- The arc around the origin of the half-plane without the origin has an end point: its end
over the boundary point `(0, -1)`, at height `0`. -/
theorem mem_endPoints_cornerTangle :
    (incl (bd (-1)), (0 : ℝ)) ∈ (cornerTangle () ()).endPoints :=
  isCornerChart_incl.mem_endPoints (f := id) (cornerTangle_bands () ())

/-- Over a non-trivial ring with `q + q⁻¹ = 1`, the class of the arc around the origin is not a
unit of the skein algebra of the half-plane without the origin, with the whole boundary as
marked locus. -/
theorem not_isUnit_mk_cornerTangle {R : Type*} [CommRing R] [Nontrivial R] {q : Rˣ}
    (hq : (q : R) + ((q⁻¹ : Rˣ) : R) = 1) :
    ¬IsUnit (MullerSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
      ((𝓡∂ 2).boundary puncturedHalfPlane) R q (cornerTangle () ())) := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  exact MullerSkein.not_isUnit_mk_of_mem_endPoints _ _ hq mem_endPoints_cornerTangle

end PuncturedHalfPlane

end Skein
