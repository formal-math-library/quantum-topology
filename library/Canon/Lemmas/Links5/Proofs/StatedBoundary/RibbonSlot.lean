/-
The slot over a half-disc at the boundary, and the framed points of standard ribbons in it.
-/
import Canon.Lemmas.Links5.Proofs.StatedBoundary.Pictures
import Canon.Lemmas.Skein.Wall.ArcSqueeze
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.Reframe
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Outlet

/-!
# The slot over a half-disc at the boundary

A chart of the surface at the boundary, in new coordinates `κ₀ x`, `κ₁ y`, and the middle heights
form a slot.  The standard ribbons are upright, so their framed points are points of the slot, up to
the length of the vectors.

## Main definitions

* `Links5.ribbonSlot`: the slot.
* `Links5.ribbonFrame`: the framed points of upright ribbons.

## Main result

* `Links5.frame_ribbonSlot`: the framed points of the slot.
-/

open Set Skein
open Canon.Skein (FramedPoint IsPositiveHalfPlaneChart scalePoint thickeningModel)
open Canon.Skein.Splitting (Slot)
open scoped Manifold ContDiff

noncomputable section

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {ψ : EuclideanHalfSpace 2 → F}

/-! ### Framed points of ribbons -/

/-- The framed point of an upright ribbon over the point with the coordinates `x` and `y` of the
half-disc `ψ`, at the height `h` of the standard pictures. -/
def ribbonFrame (ψ : EuclideanHalfSpace 2 → F) (x y h : ℝ) : FramedPoint F :=
  ⟨(ψ (halfPlanePt x y), slotHeight h), ((0 : EuclideanSpace ℝ (Fin 2)), (1 / 64 : ℝ))⟩

/-- The framed points of the core of an upright ribbon. -/
theorem coreFrame_of_upright {b : ℝ × ℝ → F × ℝ} {t x y h : ℝ}
    (hb : ∀ s, b (t, s) = (ψ (halfPlanePt x y), slotHeight (h + s / 4))) :
    coreFrame b t = ribbonFrame ψ x y h := by
  have hd : HasDerivAt (fun s => (b (t, s)).2) (1 / 64) 0 := by
    have : (fun s => (b (t, s)).2) = fun s => 1 / 2 + (h + s / 4) / 16 := funext fun s => by
      rw [hb]
      rfl
    rw [this]
    exact (((((hasDerivAt_id (0 : ℝ)).div_const 4).const_add h).div_const 16).const_add
      (1 / 2)).congr_deriv (by norm_num)
  have hw : bandWidth b t = ((0 : EuclideanSpace ℝ (Fin 2)), (1 / 64 : ℝ)) := by
    rw [bandWidth_of_vertical (fun s => by rw [hb, hb]) hd.differentiableAt, hd.deriv]
  refine Canon.Skein.framedPoint_ext ?_ hw
  show b (t, 0) = (ψ (halfPlanePt x y), slotHeight h)
  rw [hb, zero_div, add_zero]

theorem coreFrame_returnBand {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    coreFrame (returnBand ψ slotHeight) t = ribbonFrame ψ (t * (1 - t)) (2 * t - 1) (1 - t) := by
  have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
  have ha : arch (fun t : ℝ => 2 * t - 1) t = halfPlanePt (t * (1 - t)) (2 * t - 1) :=
    PuncturedHalfPlane.ext_val (by rw [arch_val_zero, halfPlanePt_val_zero])
      (by rw [arch_val_one, halfPlanePt_val_one])
  have hc : halfDiscCompress (halfPlanePt (t * (1 - t)) (2 * t - 1)) =
      halfPlanePt (t * (1 - t)) (2 * t - 1) := halfDiscCompress_of_abs_le fun k => by
    fin_cases k
    · change |(halfPlanePt _ _).val 0| ≤ 2
      rw [halfPlanePt_val_zero, max_eq_left h0, abs_of_nonneg h0]
      nlinarith [ht.1, ht.2]
    · change |(halfPlanePt _ _).val 1| ≤ 2
      rw [halfPlanePt_val_one, abs_le]
      constructor <;> linarith [ht.1, ht.2]
  refine coreFrame_of_upright fun s => Prod.ext ?_ ?_
  · change ψ (halfDiscCompress (arch (fun t : ℝ => 2 * t - 1) t)) = _
    rw [ha, hc]
  · change slotHeight (1 + (0 - 1) * t + 1 / 4 * s) = slotHeight (1 - t + s / 4)
    ring_nf

/-! ### The slot -/

variable [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {κ₀ κ₁ : ℝ → ℝ}

/-- The slot over the half-disc `ψ` in the coordinates `κ₀`, `κ₁`, at the middle heights. -/
def ribbonSlot (h : IsPositiveHalfPlaneChart o.toOther
    fun p => ψ (halfPlanePt (κ₀ (p.1 0)) (κ₁ (p.1 1)))) : Slot o.toOther where
  chart := _
  center := 17 / 32
  size := 3 / 16
  positive := h
  size_pos := by norm_num
  bottom := by norm_num
  top := by norm_num

/-- The points of the slot. -/
theorem point_ribbonSlot (h : IsPositiveHalfPlaneChart o.toOther
    fun p => ψ (halfPlanePt (κ₀ (p.1 0)) (κ₁ (p.1 1)))) {x : ℝ} (hx : 0 ≤ x) (y z : ℝ) :
    (ribbonSlot h).point (x, y, z) =
      (ψ (halfPlanePt (κ₀ x) (κ₁ y)), slotHeight (1 / 2 + 3 * (z - 1 / 2))) := by
  refine Prod.ext ?_ ?_
  · show ψ (halfPlanePt (κ₀ ((Canon.Skein.planeCoords x y).1 0))
      (κ₁ ((Canon.Skein.planeCoords x y).1 1))) = _
    rw [Canon.Skein.planeCoords_zero hx, Canon.Skein.planeCoords_one hx]
  · show (17 / 32 : ℝ) + 3 / 16 * (z - 1 / 2) = 1 / 2 + (1 / 2 + 3 * (z - 1 / 2)) / 16
    ring

/-- **The framed points of the slot** are those of upright ribbons with vectors of three times the
length. -/
theorem frame_ribbonSlot (h : IsPositiveHalfPlaneChart o.toOther
    fun p => ψ (halfPlanePt (κ₀ (p.1 0)) (κ₁ (p.1 1)))) {x : ℝ} (hx : 0 ≤ x) (y z : ℝ) :
    (ribbonSlot h).frame (x, y, z) =
      scalePoint 3 (ribbonFrame ψ (κ₀ x) (κ₁ y) (1 / 2 + 3 * (z - 1 / 2))) := by
  refine Canon.Skein.framedPoint_ext ((point_ribbonSlot h hx y z).trans rfl) ?_
  show ((0 : EuclideanSpace ℝ (Fin 2)), (3 / 16 / 4 : ℝ)) =
    (3 : ℝ) • ((0 : EuclideanSpace ℝ (Fin 2)), (1 / 64 : ℝ))
  rw [Prod.smul_mk, smul_zero]
  norm_num

end Links5
