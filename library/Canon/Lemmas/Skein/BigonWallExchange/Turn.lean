/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.Form
import Canon.Lemmas.Skein.BigonRules.CollarPt
import Canon.Lemmas.Skein.BigonBoxProfile

/-!
# The squeeze of a turn of the strip is a turn of the box

The collar at the time `1` of a germ squeezes the thickened strip onto its middle third
(`Skein.Bigon.collarPt`), and `Skein.Bigon.boxMap` sends the squeezed points to the unit box.
Under the two maps a segment orthogonal to the walls becomes a leg of the box and a turn of the
strip becomes a turn of the box; a vertical transversal which is run through upwards gives a
framing vector towards the viewer.

## Main results

* `Skein.Bigon.boxMap_collarPt`: the image of a squeezed point is a point of the leg over its
  point of the wall.
* `Skein.Bigon.boxMap_collarPt_segPt`: the image of a squeezed point of a segment.
* `Skein.Bigon.boxMap_collarPt_stripTurnPt`: the image of a squeezed point of a turn of the
  strip is the point of the same parameter of the turn of the box.
* `Skein.Bigon.boxFrame_collarPt_of_vertical`: the framing vector of a squeezed vertical
  transversal.
-/

open Set

noncomputable section

namespace Skein.Bigon

/-- The image in the box of a squeezed point of the thickened strip is the point of the leg
over its point `(y, h)` of the wall, at the squeezed level of its first coordinate. -/
theorem boxMap_collarPt (p : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    boxMap (collarPt p) = legPt (p.1.2, p.2) (((p.1.1 : ℝ) + 1) / 3) := by
  have hx : ((collarPt p).1.1 : ℝ) = ((p.1.1 : ℝ) + 1) / 3 := coords_collarPt_fst p
  show legPt ((collarPt p).1.2, (collarPt p).2) ((collarPt p).1.1 : ℝ) = _
  rw [hx]
  rfl

/-- The first coordinate of the point at a level `x` of `[0, 1]` of a segment orthogonal to the
walls. -/
theorem segPt_fst (e : ℝ × ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : ((segPt e x).1.1 : ℝ) = x :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one hx)

/-- The image in the box of the squeeze of a point of a segment orthogonal to the walls is the
point of the leg at the squeezed level. -/
theorem boxMap_collarPt_segPt (e : ℝ × ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    boxMap (collarPt (segPt e x)) = legPt e ((x + 1) / 3) := by
  rw [boxMap_collarPt, segPt_fst e hx]
  rfl

/-- The image in the box of the squeeze of a point of a turn of the strip is the point of the
turn of the box with the squeezed turning level. -/
theorem boxMap_collarPt_stripTurnPt (e₀ e₁ : ℝ × ℝ) {ξ m τ : ℝ}
    (h : ξ + m * τ ^ 2 ∈ Icc (0 : ℝ) 1) :
    boxMap (collarPt (stripTurnPt e₀ e₁ ξ m τ)) = turnPt e₀ e₁ ((ξ + 1) / 3) (m / 3) τ := by
  rw [stripTurnPt, boxMap_collarPt_segPt _ h, turnPt]
  congr 1
  ring

/-- The framing vector in the box of the squeeze of a vertical transversal which is run through
upwards points towards the viewer. -/
theorem boxFrame_collarPt_of_vertical {f : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hv : ∀ t, (f t).1 = (f 0).1) (hup : 0 < deriv (fun t => (f t).2) 0) :
    ∃ l : ℝ, 0 < l ∧
      boxFrame (fun p : ℝ × ℝ => collarPt (f p.2)) 0 = l • ((0, -1, 0) : ℝ × ℝ × ℝ) := by
  have hη : HasDerivAt (fun t => (f t).2) (deriv (fun t => (f t).2) 0) 0 :=
    (differentiableAt_of_deriv_ne_zero hup.ne').hasDerivAt
  have hstd : (fun s => boxStd (collarPt (f s))) = fun s =>
      (boxSigmoid (f 0).1.2, -boxTanh ((f s).2), ((collarPt (f 0)).1.1 : ℝ)) := by
    funext s
    simp only [boxStd, collarPt, hv s]
  have hd : HasDerivAt (fun s => boxStd (collarPt (f s)))
      ((0 : ℝ), -(deriv boxTanh ((f 0).2) * deriv (fun t => (f t).2) 0), (0 : ℝ)) 0 := by
    rw [hstd]
    have h1 : HasDerivAt (fun s => boxTanh ((f s).2))
        (deriv boxTanh ((f 0).2) * deriv (fun t => (f t).2) 0) 0 :=
      HasDerivAt.comp (h₂ := boxTanh) 0
        ((hasDerivAt_boxTanh _).differentiableAt.hasDerivAt) hη
    exact (hasDerivAt_const 0 _).prodMk (h1.neg.prodMk (hasDerivAt_const 0 _))
  refine ⟨deriv boxTanh ((f 0).2) * deriv (fun t => (f t).2) 0,
    mul_pos (deriv_boxTanh_pos _) hup, ?_⟩
  rw [boxFrame]
  simp only [boxCut_collarPt]
  rw [hd.deriv]
  ext <;> simp

end Skein.Bigon
