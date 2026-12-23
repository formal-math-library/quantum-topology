/-
Tangles without closed components, built from a family of strands, and the position of the
explicit strands of `Canon.Lemmas.Tangle.HelixCurves` in the box of a tangle.
-/
import Canon.Tangle.Basic
import Canon.Lemmas.Tangle.HelixCurves

open Set
open scoped ContDiff

namespace TangleB

/-- The tangle without closed components, in the box of width `w` and height `h`, whose `i`-th
arc is the strand `γ i`, for a family of strands satisfying the conditions on the arcs of a
tangle. -/
def ofStrands (w h : ℝ) (hw : 0 < w) (hh : 0 < h) {n : ℕ} (γ : Fin n → ℝ → ℝ × ℝ × ℝ)
    (hsmooth : ∀ i, ContDiff ℝ ∞ (γ i))
    (hderiv : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (γ i) t ≠ 0)
    (hinj : ∀ i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, γ i t = γ i' t' → i = i' ∧ t = t')
    (hbox : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, γ i t ∈ TangleB.openBox w h)
    (h0 : ∀ i, γ i 0 ∈ TangleB.endLines w h) (h1 : ∀ i, γ i 1 ∈ TangleB.endLines w h) :
    TangleB n 0 where
  width := w
  height := h
  width_pos := hw
  height_pos := hh
  arc := γ
  circle := fun j _ => j.elim0
  arc_contDiff := hsmooth
  circle_contDiff := fun j => j.elim0
  circle_periodic := fun j => j.elim0
  arc_deriv_ne_zero := hderiv
  circle_deriv_ne_zero := fun j => j.elim0
  arc_injective := hinj
  circle_injective := fun j => j.elim0
  arc_ne_circle := fun _ j => j.elim0
  arc_mem_openBox := hbox
  circle_mem_openBox := fun j => j.elim0
  arc_zero_mem := h0
  arc_one_mem := h1

/-- Between its end points a helix strand stays in the open box, when the disc of radius `|r|`
around its axis lies inside the box. -/
theorem helixStrand_mem_openBox {c r w h a t : ℝ} (hh : 0 < h) (hl : |r| < c) (hr : c + |r| < w)
    (hr1 : |r| < 1) (ht : t ∈ Ioo (0 : ℝ) 1) : helixStrand c r h a t ∈ openBox w h :=
  helixStrand_mem_box hh hl hr hr1 ht

/-- The initial point of a helix strand lies on the top line of the box. -/
theorem helixStrand_zero_mem {c r w h a : ℝ} (hl : |r| < c) (hr : c + |r| < w) :
    helixStrand c r h a 0 ∈ endLines w h := by
  have := abs_le.mp (le_refl |r|)
  rw [helixStrand_zero]
  exact ⟨by linarith, by linarith, rfl, Or.inr rfl⟩

/-- The final point of a helix strand whose total angle has vanishing sine lies on the bottom
line of the box. -/
theorem helixStrand_one_mem {c r w h a : ℝ} (hl : |r| < c) (hr : c + |r| < w)
    (ha : Real.sin a = 0) : helixStrand c r h a 1 ∈ endLines w h := by
  have hc : |r * Real.cos a| ≤ |r| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg r) (Real.abs_cos_le_one _)
  have hc' := abs_le.mp hc
  rw [helixStrand_one, ha]
  exact ⟨by linarith, by linarith, by simp, Or.inl rfl⟩

/-- Between its end points a hump strand stays in the open box, when its amplitude `|b|` is
smaller than the distance of `x` to the sides of the box. -/
theorem humpStrand_mem_openBox {x b w h t : ℝ} (hh : 0 < h) (hl : |b| < x) (hr : x + |b| < w)
    (ht : t ∈ Ioo (0 : ℝ) 1) : humpStrand x b h t ∈ openBox w h :=
  humpStrand_mem_box hh hl hr ht

/-- A horizontal round circle stays in the open box, when the disc of radius `|r|` around its
centre lies inside the box. -/
theorem ringCurve_mem_openBox {c r z w h : ℝ} (t : ℝ) (hl : |r| < c) (hr : c + |r| < w)
    (hr1 : |r| < 1) (hz : 0 < z) (hzh : z < h) : ringCurve c r z t ∈ openBox w h :=
  ringCurve_mem_box t hl hr hr1 hz hzh

end TangleB
