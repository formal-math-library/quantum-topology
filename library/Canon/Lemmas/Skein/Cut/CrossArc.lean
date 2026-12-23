/-
The value of the arc left at the boundary by the smoothing of two crossed strands.
-/
import Canon.Lemmas.Skein.Cut.CrossArcModel
import Canon.Lemmas.Skein.StretchedInsertion
import Canon.Lemmas.Skein.TurnBackArcValue

/-!
# The value of the arc left at the boundary by the smoothing of two crossed strands

When two strands of a stated tangle which end on the boundary at consecutive ends are slid past
each other and their crossing is smoothed, one of the two smoothings leaves, besides a cap, the
arc `Skein.crossArc` at the boundary: it leaves the boundary at the higher end, turns back and
returns to the boundary at the lower end, and its two ends are in positive order.  This file
shows that the arc has the value of a trivial arc.

The arc reaches the point `(21/16, 0)` of the half-plane, and the cap begins at the point
`(23/16, 0)`.  So the arc is read in the chart stretched by `Skein.KRel.crossArcStretch`, whose
half-ball is the part `x₀ ≤ crossArcStretch 3 < 7/5` of the half-ball: there it is the stated
tangle `Skein.KRel.crossArcTangle μ ν` of the half-plane, a vertical arc.

## Main statements

* `Skein.StatedSkein.mk_crossArcTangle`: the value of the model of the arc in the half-plane.
* `Skein.StatedSkein.mk_union_crossArc`: the arc next to a stated tangle of a surface has the
  value of a trivial arc.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace StatedSkein

/-- In the half-plane the model of the arc left at the boundary by the smoothing of two crossed
strands, whose ends are in positive order, has the value of a trivial arc. -/
theorem mk_crossArcTangle (R : Type*) [CommRing R] (r : Rˣ) (μ ν : ℤˣ) :
    mk halfPlaneOrientation R r (KRel.crossArcTangle μ ν) =
      arcCoeff r μ ν • mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ) :=
  mk_eq_arcCoeff_smul_of_isVerticalArc R r (KRel.isVerticalArc_crossArcTangle μ ν) (by norm_num)
    (by rw [HalfPlaneBand.pt_val_one, HalfPlaneBand.pt_val_one]; norm_num)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}

/-- **The value of the arc left at the boundary by the smoothing of two crossed strands.**  Let
`ψ` be an orientation-preserving chart of the surface at a boundary point, `f` a change of
heights, and `D` a stated tangle which does not meet the image under `ψ × f` of the part
`x₀ ≤ 7/5` of the standard half-ball and has no end, over the boundary component of `ψ 0`,
between the images of the two standard ends.  If the stated tangle `V` is `D` together with the
image of the arc `Skein.crossArc`, with the states `μ` on the image of the upper end and `ν` on
the image of the lower end, then the class of `V` is the value of a trivial arc times the class
of `D`: `r⁻¹` for the states `(+, -)`, `-r⁻⁵` for `(-, +)`, and `0` for equal states. -/
theorem mk_union_crossArc {R : Type*} [CommRing R] {r : Rˣ}
    (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f) {μ ν : ℤˣ}
    {D V : StatedSurfaceTangle I S}
    (hD : Disjoint (Prod.map ψ f '' {p ∈ standardHalfBall | p.1.1 0 ≤ 7 / 5}) D.1.1)
    (hno : NoEndBetween I D.1.1 (ψ 0) (Prod.map ψ f '' lowerEnd) (Prod.map ψ f '' upperEnd))
    (hV : V.1.1 = D.1.1 ∪ Prod.map ψ f '' crossArc)
    (hV' : V.1.2 = addEnds D.1.2 (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν) :
    mk o R r V = arcCoeff r μ ν • mk o R r D := by
  have h3 := (KRel.crossArcStretch_lt 3).le
  refine mk_union_image_stretch_eq_smul R r hψ hf KRel.contDiff_crossArcStretch
    KRel.deriv_crossArcStretch_pos KRel.crossArcStretch_zero (h3.trans (by norm_num))
    (hD.mono_left ?_) hno (fun p hp => KRel.abs_le_of_mem_crossArcTangle μ ν hp)
    (fun l p => KRel.mem_crossArcTangle_ends μ ν l p) ?_ hV' (mk_crossArcTangle R r μ ν)
  · exact image_mono fun p hp => ⟨hp.1, le_trans hp.2 h3⟩
  · rw [hV, KRel.image_crossArcTangle]

end StatedSkein

end Skein
