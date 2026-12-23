/-
Tangles without arcs, that is, links in a box: a constructor from a family of closed curves, and
two explicit tangles made of two round circles, the Hopf link and a pair of circles lying side by
side, both in the box of width `3` and height `2`.
-/
import Canon.Tangle.Basic
import Canon.Lemmas.Tangle.HopfCurves

open Set
open scoped ContDiff

namespace TangleB

/-- The tangle without arcs, in the box of width `w` and height `h`, whose `j`-th closed component
is the curve `γ j`, for a family of curves satisfying the conditions on the closed components of a
tangle. -/
def ofCircles (w h : ℝ) (hw : 0 < w) (hh : 0 < h) {n : ℕ} (γ : Fin n → ℝ → ℝ × ℝ × ℝ)
    (hsmooth : ∀ j, ContDiff ℝ ∞ (γ j)) (hper : ∀ j, Function.Periodic (γ j) 1)
    (hderiv : ∀ j t, deriv (γ j) t ≠ 0)
    (hinj : ∀ j j', ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1, γ j t = γ j' t' → j = j' ∧ t = t')
    (hbox : ∀ j t, γ j t ∈ TangleB.openBox w h) : TangleB 0 n where
  width := w
  height := h
  width_pos := hw
  height_pos := hh
  arc := fun i _ => i.elim0
  circle := γ
  arc_contDiff := fun i => i.elim0
  circle_contDiff := hsmooth
  circle_periodic := hper
  arc_deriv_ne_zero := fun i => i.elim0
  circle_deriv_ne_zero := hderiv
  arc_injective := fun i => i.elim0
  circle_injective := hinj
  arc_ne_circle := fun i => i.elim0
  arc_mem_openBox := fun i => i.elim0
  circle_mem_openBox := hbox
  arc_zero_mem := fun i => i.elim0
  arc_one_mem := fun i => i.elim0

/-- The Hopf link in the box of width `3` and height `2`, as a tangle without arcs: its closed
components are the two circles `TangleB.hopfCircle`. -/
noncomputable def hopfCircles : TangleB 0 2 :=
  ofCircles 3 2 (by norm_num) (by norm_num) hopfCircle contDiff_hopfCircle hopfCircle_periodic
    deriv_hopfCircle_ne_zero hopfCircle_injective hopfCircle_mem_box

/-- The closed components of `TangleB.hopfCircles`. -/
theorem hopfCircles_circle : hopfCircles.circle = hopfCircle := rfl

/-- The box of `TangleB.hopfCircles` has height `2`. -/
theorem hopfCircles_height : hopfCircles.height = 2 := rfl

/-- The tangle without arcs made of two round circles lying side by side in the box of width `3`
and height `2`: its closed components are the two circles `TangleB.splitCircle`. -/
noncomputable def splitCircles : TangleB 0 2 :=
  ofCircles 3 2 (by norm_num) (by norm_num) splitCircle contDiff_splitCircle splitCircle_periodic
    deriv_splitCircle_ne_zero splitCircle_injective splitCircle_mem_box

/-- The closed components of `TangleB.splitCircles`. -/
theorem splitCircles_circle : splitCircles.circle = splitCircle := rfl

end TangleB
