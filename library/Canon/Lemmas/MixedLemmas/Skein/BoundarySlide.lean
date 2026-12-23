/-
The flow that slides the half-plane along its boundary.
-/
import Canon.Lemmas.Skein.BoundaryOrder
import Canon.Lemmas.Skein.ExchangeTriple
import Canon.Lemmas.SurfaceDiagram.HalfPlane

/-!
# Sliding the half-plane along its boundary

The half-plane `{x₀ ≥ 0}` slides along its boundary with the speed `v`.  This is a smooth flow; read
in the coordinates about a boundary point, this point has moved by `t v` after the time `t`.

## Main definitions

* `MixedLemmas.Skein.slideFlow v`: the flow.
-/

open scoped Manifold ContDiff Topology
open Set _root_.Skein _root_.Skein.SurfaceDiagram _root_.Skein.HalfPlaneBoundary

noncomputable section

namespace MixedLemmas.Skein

/-- The flow that slides the half-plane along its boundary with the speed `v`. -/
def slideFlow (v t : ℝ) (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  (slideMap !₂[0, v] (by simp) (t, x)).2

/-- The first coordinate of a point is kept when the half-plane slides along its boundary. -/
theorem slideFlow_val_zero (v t : ℝ) (x : EuclideanHalfSpace 2) :
    (slideFlow v t x).1 0 = x.1 0 := by
  simp [slideFlow, slideMap]

/-- The second coordinate of a point after the time `t` of sliding with the speed `v`. -/
theorem slideFlow_val_one (v t : ℝ) (x : EuclideanHalfSpace 2) :
    (slideFlow v t x).1 1 = x.1 1 + t * v := by
  simp [slideFlow, slideMap]

/-- The flow that slides the half-plane is smooth. -/
theorem contMDiff_slideFlow (v : ℝ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
    fun p : ℝ × EuclideanHalfSpace 2 => slideFlow v p.1 p.2 :=
  (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := 𝓡∂ 2)).comp (contMDiff_slideMap _ _)

/-- At the time `0` nothing has moved. -/
theorem slideFlow_zero (v : ℝ) (x : EuclideanHalfSpace 2) : slideFlow v 0 x = x :=
  halfPlane_ext (slideFlow_val_zero v 0 x) (by rw [slideFlow_val_one, zero_mul, add_zero])

/-- Sliding for the time `s + t` is sliding for the time `t`, then for the time `s`. -/
theorem slideFlow_add (v s t : ℝ) (x : EuclideanHalfSpace 2) :
    slideFlow v (s + t) x = slideFlow v s (slideFlow v t x) := by
  refine halfPlane_ext ?_ ?_
  · rw [slideFlow_val_zero, slideFlow_val_zero, slideFlow_val_zero]
  · rw [slideFlow_val_one, slideFlow_val_one, slideFlow_val_one]
    ring

/-- Sliding moves the boundary point `(0, b)` to `(0, b + t v)`. -/
theorem slideFlow_bpt (v t b : ℝ) : slideFlow v t (bpt b) = bpt (b + t * v) := by
  refine halfPlane_ext ?_ ?_
  · rw [slideFlow_val_zero, bpt_val_zero, bpt_val_zero]
  · rw [slideFlow_val_one, bpt_val_one, bpt_val_one]

/-- The coordinates about the boundary point `(0, b)` carry the origin to this point. -/
theorem stretch_one_zero (b : ℝ) : stretch 1 b 0 = bpt b := by
  refine halfPlane_ext ?_ ?_
  · rw [stretch_val_zero, bpt_val_zero]
    rfl
  · rw [stretch_val_one, bpt_val_one]
    show 1 * (0 : ℝ) + b = b
    ring

/-- In the coordinates about the boundary point `(0, b)`, this point lies at `(0, t v)` after a
short time `t` of sliding. -/
theorem eventually_stretch_eq_slideFlow (v b : ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
    bpt (t * v) ∈ standardHalfDisc ∧ stretch 1 b (bpt (t * v)) = slideFlow v t (bpt b) := by
  have h0 : ∀ᶠ t in 𝓝 (0 : ℝ), |t * v| < 3 :=
    (continuous_id.mul continuous_const).abs.continuousAt.eventually_lt_const
      (show |(0 : ℝ) * v| < 3 by simp)
  filter_upwards [h0.filter_mono nhdsWithin_le_nhds] with t ht
  exact ⟨bpt_mem_standardHalfDisc ht.le, by rw [stretch_bpt, slideFlow_bpt, one_mul, add_comm]⟩

end MixedLemmas.Skein
