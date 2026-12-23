/-
Paths of simple closed polygons, shrunk into a box, give piecewise linear isotopies.
-/
import Canon.Lemmas.PiecewiseLinear.PolygonMove
import Mathlib.Topology.Order.Compact

/-!
# Polygons shrunk into a box

A path of simple closed polygons need not stay in a given box, but its multiples by a small
positive number do.  A simple closed polygon inside the box is joined to these multiples by the
path of its own multiples.

## Main results

* `PiecewiseLinear.polygonPath_linear_comp`: polygons are carried along by linear maps.
* `PiecewiseLinear.boxIsotopic_smul`: a polygon in a box is isotopic to its small multiples.
* `PiecewiseLinear.exists_forall_boxIsotopic_smul`: small multiples of the two ends of a path of
  simple polygons are isotopic in a given box.
-/

open Set Knot

namespace PiecewiseLinear

variable {n : ℕ}

/-- A linear map carries a polygonal path to the polygonal path of the images of the vertices. -/
theorem polygonPath_linear_comp {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] [FunLike G E F] [LinearMapClass G ℝ E F] (L : G) (v : Fin (n + 1) → E)
    (p : Fin (n + 1) × ℝ) : polygonPath (fun i => L (v i)) p = L (polygonPath v p) := by
  simp only [polygonPath, AffineMap.lineMap_apply_module, map_add, map_smul]

/-- A multiple of a polygonal path is the path of the multiples of the vertices. -/
theorem polygonPath_smul {E : Type*} [AddCommGroup E] [Module ℝ E] (c : ℝ)
    (v : Fin (n + 1) → E) (p : Fin (n + 1) × ℝ) :
    polygonPath (c • v) p = c • polygonPath v p := by
  simp only [polygonPath, AffineMap.lineMap_apply_module, Pi.smul_apply, smul_add]
  rw [smul_comm c (1 - p.2), smul_comm c p.2]

/-- The points of a multiple of a polygon are the multiples of its points. -/
theorem image_polygonPath_smul {E : Type*} [AddCommGroup E] [Module ℝ E] (c : ℝ)
    (v : Fin (n + 1) → E) (S : Set (Fin (n + 1) × ℝ)) :
    polygonPath (c • v) '' S = (c • ·) '' (polygonPath v '' S) := by
  rw [image_image]
  exact image_congr fun p _ => polygonPath_smul c v p

/-- A nonzero multiple of a simple polygon is simple. -/
theorem injOn_polygonPath_smul {E : Type*} [AddCommGroup E] [Module ℝ E] {c : ℝ} (hc : c ≠ 0)
    {v : Fin (n + 1) → E} (hv : InjOn (polygonPath v) (univ ×ˢ Ico (0 : ℝ) 1)) :
    InjOn (polygonPath (c • v)) (univ ×ˢ Ico (0 : ℝ) 1) := by
  intro p hp q hq h
  rw [polygonPath_smul, polygonPath_smul] at h
  exact hv hp hq (smul_right_injective E hc h)

/-- A simple polygon inside a box is isotopic in the box to each of its positive multiples by a
factor at most one, and they to it. -/
theorem boxIsotopic_smul {v : Fin (n + 1) → Fin 3 → ℝ} {R c : ℝ}
    (hv : InjOn (polygonPath v) (univ ×ˢ Ico (0 : ℝ) 1)) (hR : ‖v‖ < R) (hc : c ∈ Ioc (0 : ℝ) 1) :
    BoxIsotopic R (polygonPath v '' (univ ×ˢ Ico (0 : ℝ) 1))
        ((c • ·) '' (polygonPath v '' (univ ×ˢ Ico (0 : ℝ) 1))) ∧
      BoxIsotopic R ((c • ·) '' (polygonPath v '' (univ ×ˢ Ico (0 : ℝ) 1)))
        (polygonPath v '' (univ ×ˢ Ico (0 : ℝ) 1)) := by
  have key : ∀ a : ℝ → ℝ, Continuous a → (∀ s ∈ Icc (0 : ℝ) 1, a s ∈ Ioc (0 : ℝ) 1) →
      BoxIsotopic R ((a 0 • ·) '' (polygonPath v '' (univ ×ˢ Ico (0 : ℝ) 1)))
        ((a 1 • ·) '' (polygonPath v '' (univ ×ˢ Ico (0 : ℝ) 1))) := by
    intro a ha hs
    have h := boxIsotopic_of_continuousOn (v := fun s => a s • v) (R := R)
      (ha.smul continuous_const).continuousOn (fun s hs' => ?_)
      fun s hs' => injOn_polygonPath_smul (hs s hs').1.ne' hv
    · simpa only [image_polygonPath_smul] using h
    · rw [norm_smul, Real.norm_of_nonneg (hs s hs').1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hs s hs').2).trans_lt hR
  constructor
  · have h := key (fun s => 1 - s + s * c) (by fun_prop) fun s hs =>
      ⟨by nlinarith [hs.1, hs.2, hc.1, hc.2], by nlinarith [hs.1, hs.2, hc.1, hc.2]⟩
    simpa using h
  · have h := key (fun s => s + (1 - s) * c) (by fun_prop) fun s hs =>
      ⟨by nlinarith [hs.1, hs.2, hc.1, hc.2], by nlinarith [hs.1, hs.2, hc.1, hc.2]⟩
    simpa using h

/-- For all small positive `c` the `c`-multiples of the two ends of a path of simple closed
polygons are isotopic in a given box, in either order. -/
theorem exists_forall_boxIsotopic_smul {v : ℝ → Fin (n + 1) → Fin 3 → ℝ} {R : ℝ} (hR : 0 < R)
    (hc : ContinuousOn v (Icc 0 1))
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (polygonPath (v s)) (univ ×ˢ Ico (0 : ℝ) 1)) :
    ∃ δ > 0, ∀ c ∈ Ioc (0 : ℝ) δ,
      BoxIsotopic R ((c • ·) '' (polygonPath (v 0) '' (univ ×ˢ Ico (0 : ℝ) 1)))
          ((c • ·) '' (polygonPath (v 1) '' (univ ×ˢ Ico (0 : ℝ) 1))) ∧
        BoxIsotopic R ((c • ·) '' (polygonPath (v 1) '' (univ ×ˢ Ico (0 : ℝ) 1)))
          ((c • ·) '' (polygonPath (v 0) '' (univ ×ˢ Ico (0 : ℝ) 1))) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (left_mem_Icc.2 zero_le_one))
  refine ⟨R / (B + 1), by positivity, fun c ⟨hc0, hc1⟩ => ?_⟩
  have hlt : ∀ s ∈ Icc (0 : ℝ) 1, ‖c • v s‖ < R := fun s hs => by
    rw [norm_smul, Real.norm_of_nonneg hc0.le]
    have : c * (B + 1) ≤ R := (le_div_iff₀ (by linarith)).1 hc1
    nlinarith [hB s hs, norm_nonneg (v s)]
  have hr : MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  constructor
  · have h := boxIsotopic_of_continuousOn (v := fun s => c • v s) (R := R)
      (hc.const_smul c) hlt fun s hs => injOn_polygonPath_smul hc0.ne' (hv s hs)
    simpa only [image_polygonPath_smul] using h
  · have h := boxIsotopic_of_continuousOn (v := fun s => c • v (1 - s)) (R := R)
      ((hc.comp (by fun_prop) hr).const_smul c) (fun s hs => hlt _ (hr hs))
      fun s hs => injOn_polygonPath_smul hc0.ne' (hv _ (hr hs))
    simpa only [image_polygonPath_smul, sub_zero, sub_self] using h

end PiecewiseLinear
