/-
The half circle of a chart as the standard curve of another chart.
-/
import Canon.Bridge.Proofs.MullerBasisProof.Reduction.Straighten
import Canon.Bridge.Proofs.Surface.IdealTriangulationExceptional
import Canon.Lemmas.Links5.Proofs.StatedBoundary.SlotChart
import Canon.Lemmas.Links5.Proofs.StatedTangle.CornerArc.Chart

/-!
# The half circle of a chart as the standard curve of another chart

Corner arcs given by bands lie over an arc of parabola of a half plane chart, those given by framed
curves over a half circle of radius `1 / 2`. A change of coordinates of the half plane carries the
one to the other.

## Main results

* `Links5.exists_halfCircleChart`: the change of coordinates.
* `Links5.exists_isCornerChart_halfCircle`: the change of the chart.
-/

noncomputable section

open Set Function Skein Skein.HalfPlaneStraightening
open Canon.Skein (IsCornerChart)
open scoped Manifold ContDiff

namespace Links5

variable {S : Canon.MarkedSurface} {p : S.carrier} {φ : EuclideanHalfSpace 2 → S.carrier}

/-- A change of coordinates of the half plane from the standard curve to the half circle of radius
`1 / 2`. -/
theorem exists_halfCircleChart : ∃ κ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2,
    IsOrientedHalfDisc halfPlaneOrientation κ ∧ Injective κ ∧
      (∀ t, κ (halfPlanePt 0 t) = halfPlanePt 0 (t / 2)) ∧
      κ '' cornerCurve = {x | x.1 0 ^ 2 + x.1 1 ^ 2 = 1 / 4} := by
  obtain ⟨A, hA, hAx⟩ := Surface.exists_diffeomorph_halfPlane_affine
    (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation) (one_half_pos (α := ℝ)) 0
  have hk : ∀ x, (A (semicircleChart x)).1 0 = 2 * x.1 0 ∧
      (A (semicircleChart x)).1 1 = x.1 1 * √(1 + 4 * x.1 0) / 2 := fun x => by
    rw [hAx]
    constructor <;> simp [semicircleChart] <;> ring
  have hκ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (A ∘ semicircleChart) :=
    A.contMDiff.comp contMDiff_semicircleChart
  have hi : Injective (A ∘ semicircleChart) := A.injective.comp semicircleChart_injective
  refine ⟨A ∘ semicircleChart, ⟨hκ, fun x => (hA _).comp (preserves_semicircleChart x)
    (A.contMDiff.mdifferentiableAt (by simp))
    (contMDiff_semicircleChart.mdifferentiableAt (by simp)), hi.injOn, fun x => ?_⟩, hi,
    fun t => ?_, ?_⟩
  · rw [Surface.HalfSpace.mem_boundary_iff, comp_apply, (hk x).1]
    simp
  · refine PuncturedHalfPlane.ext_val ?_ ?_
    · rw [comp_apply, (hk _).1, halfPlanePt_val_zero, halfPlanePt_val_zero]
      simp
    · rw [comp_apply, (hk _).2, halfPlanePt_val_zero, halfPlanePt_val_one, halfPlanePt_val_one]
      simp
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : 4 * x.1 0 = 1 - x.1 1 ^ 2 := hx
      have h0 : 0 ≤ x.1 0 := x.2
      show ((A ∘ semicircleChart) x).1 0 ^ 2 + ((A ∘ semicircleChart) x).1 1 ^ 2 = 1 / 4
      rw [comp_apply, (hk x).1, (hk x).2]
      linear_combination (1 + 4 * x.1 0) / 4 * hx' +
        x.1 1 ^ 2 / 4 * Real.sq_sqrt (show 0 ≤ 1 + 4 * x.1 0 by linarith)
    · intro hy
      have hy' : y.1 0 ^ 2 + y.1 1 ^ 2 = 1 / 4 := hy
      have h0 : 0 ≤ y.1 0 := y.2
      have hs : 0 < √(1 + 2 * y.1 0) := Real.sqrt_pos.2 (by linarith)
      refine ⟨PuncturedHalfPlane.pt (y.1 0 / 2) (2 * y.1 1 / √(1 + 2 * y.1 0)) (by linarith), ?_,
        PuncturedHalfPlane.ext_val ?_ ?_⟩
      · show 4 * (y.1 0 / 2) = 1 - (2 * y.1 1 / √(1 + 2 * y.1 0)) ^ 2
        rw [div_pow, Real.sq_sqrt (by linarith), show (2 * y.1 1) ^ 2 / (1 + 2 * y.1 0) =
          1 - 2 * y.1 0 by rw [div_eq_iff (by linarith)]; linear_combination 4 * hy']
        ring
      · rw [comp_apply, (hk _).1]
        show 2 * (y.1 0 / 2) = y.1 0
        ring
      · rw [comp_apply, (hk _).2]
        show 2 * y.1 1 / √(1 + 2 * y.1 0) * √(1 + 4 * (y.1 0 / 2)) / 2 = y.1 1
        rw [show 1 + 4 * (y.1 0 / 2) = 1 + 2 * y.1 0 by ring, div_mul_cancel₀ _ hs.ne']
        ring

/-- **The half circle as a standard curve.**  The half circle of radius `1 / 2` of a half plane
chart at a marked boundary point is the standard curve of another one. -/
theorem exists_isCornerChart_halfCircle (hφ : IsCornerChart S p φ) :
    ∃ φ' : EuclideanHalfSpace 2 → S.carrier, IsCornerChart S p φ' ∧
      (∀ t, φ' (halfPlanePt 0 t) = φ (halfPlanePt 0 (t / 2))) ∧
      φ' '' cornerCurve = φ '' {x | x.1 0 ^ 2 + x.1 1 ^ 2 = 1 / 4} := by
  obtain ⟨κ, hκ, hi, ht, hc⟩ := exists_halfCircleChart
  have hO := isOrientedHalfDisc_cornerChart hφ
  have hi' : Injective (φ ∘ κ) := hφ.chart.1.injective.comp hi
  have h := isPositiveHalfPlaneChart ⟨hO.1.comp hκ.1, fun x => (hO.2.1 _).comp (hκ.2.1 x)
    (hO.1.mdifferentiableAt (by simp)) (hκ.1.mdifferentiableAt (by simp)), hi'.injOn, fun x =>
      (hO.2.2.2 _).trans ((Surface.HalfSpace.mem_boundary_iff _).symm.trans (hκ.2.2.2 x))⟩ hi'
  rw [Manifold.Orientation.toOther_ofOther] at h
  refine ⟨φ ∘ κ, ⟨hφ.mem, h, ?_, fun x hx => hφ.isolated _ hx⟩, fun t => congrArg φ (ht t), ?_⟩
  · have h0 := ht 0
    rw [zero_div] at h0
    exact (congrArg φ h0).trans hφ.origin
  · rw [image_comp, hc]

end Links5
