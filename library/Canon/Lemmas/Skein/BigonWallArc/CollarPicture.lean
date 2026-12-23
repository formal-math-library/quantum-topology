/-
The image in the box of the collar of an arc: points of legs, vectors towards the viewer.
-/
import Canon.Lemmas.Skein.BigonWallPicture
import Canon.Lemmas.Skein.BigonCollarGerm
import Canon.Lemmas.Skein.BigonBoxProfile

/-!
# The image in the box of the collar of an arc

The collar at the time `1` of an arc of a germ of tangles of the thickened strip is sent by
`Skein.Bigon.boxMap` to a curve of the box whose points are points of legs
(`Skein.Bigon.boxMap_collarArc`): the point of the parameter `t` lies on the leg over the point
`(y, h)` of the arc at the changed parameter, at the level of the first coordinate, shifted and
squeezed.  Where the transversal of the arc is vertical and run through upwards, the framing
vector of the collar in the box points towards the viewer (`Skein.Bigon.boxFrame_collarArc`).
These two statements hold for every arc and every width of the collar; they give the pictures
near the faces of the box of the collar of a germ which is straight near the walls, and of the
collar of a finger at a wall.
-/

open Set

noncomputable section

namespace Skein

namespace Bigon

/-- **The collar of an arc in the box.**  The image in the box of the point of the parameter `t`
of the collar at the time `1` of an arc is the point of the leg over the point `(y, h)` of the
arc at the changed parameter, at the level of its first coordinate, shifted and squeezed. -/
theorem boxMap_collarArc (δ : ℝ) (a : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    boxMap (collarArc δ 1 a (t, 0)) =
      legPt ((a (collarParam δ 1 t, 0)).1.2, (a (collarParam δ 1 t, 0)).2)
        ((((a (collarParam δ 1 t, 0)).1.1 : ℝ) - collarSlide a t + 1) / 3) := by
  have hϑ : Real.smoothTransition ((2 : ℝ) - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  have hx : ((collarArc δ 1 a (t, 0)).1.1 : ℝ) =
      (((a (collarParam δ 1 t, 0)).1.1 : ℝ) - collarSlide a t + 1) / 3 := by
    have h := congrArg Prod.fst (coords_collarArc δ 1 a ht 0)
    simpa [coords, squeezeMap, collarPre, hϑ, squeeze_one] using h
  show legPt ((collarArc δ 1 a (t, 0)).1.2, (collarArc δ 1 a (t, 0)).2)
    ((collarArc δ 1 a (t, 0)).1.1 : ℝ) = _
  rw [hx]
  rfl

/-- **The framing of the collar of an arc in the box.**  At a parameter `t` for which the
transversal of the arc at the changed parameter is vertical and run through upwards, the framing
vector in the box of the collar at the time `1` is a positive multiple of the vector `(0, -1, 0)`
towards the viewer. -/
theorem boxFrame_collarArc (δ : ℝ) {a : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {t : ℝ}
    (hv : ∀ s, (a (collarParam δ 1 t, s)).1 = (a (collarParam δ 1 t, 0)).1)
    (hup : 0 < deriv (fun s => (a (collarParam δ 1 t, s)).2) 0) :
    ∃ l : ℝ, 0 < l ∧ boxFrame (collarArc δ 1 a) t = l • ((0, -1, 0) : ℝ × ℝ × ℝ) := by
  have hη : HasDerivAt (fun s => (a (collarParam δ 1 t, s)).2)
      (deriv (fun s => (a (collarParam δ 1 t, s)).2) 0) 0 :=
    (differentiableAt_of_deriv_ne_zero hup.ne').hasDerivAt
  have hcol : ∀ s, collarArc δ 1 a (t, s) =
      ((collarArc δ 1 a (t, 0)).1, (a (collarParam δ 1 t, s)).2) := by
    intro s
    simp only [collarArc, hv s]
  have hstd : (fun s => boxStd (collarArc δ 1 a (t, s))) = fun s =>
      (boxSigmoid (collarArc δ 1 a (t, 0)).1.2, -boxTanh ((a (collarParam δ 1 t, s)).2),
        ((collarArc δ 1 a (t, 0)).1.1 : ℝ)) := by
    funext s
    rw [hcol s]
    rfl
  have hd : HasDerivAt (fun s => boxStd (collarArc δ 1 a (t, s)))
      ((0 : ℝ), -(deriv boxTanh ((a (collarParam δ 1 t, 0)).2) *
        deriv (fun s => (a (collarParam δ 1 t, s)).2) 0), (0 : ℝ)) 0 := by
    rw [hstd]
    have h1 : HasDerivAt (fun s => boxTanh ((a (collarParam δ 1 t, s)).2))
        (deriv boxTanh ((a (collarParam δ 1 t, 0)).2) *
          deriv (fun s => (a (collarParam δ 1 t, s)).2) 0) 0 :=
      HasDerivAt.comp (h₂ := boxTanh) 0
        ((hasDerivAt_boxTanh _).differentiableAt.hasDerivAt) hη
    exact (hasDerivAt_const 0 _).prodMk (h1.neg.prodMk (hasDerivAt_const 0 _))
  have hcut := boxCut_mem_Icc ((collarArc δ 1 a (t, 0)).1.1 : ℝ)
  have hpos : 0 < deriv boxTanh ((a (collarParam δ 1 t, 0)).2) *
      deriv (fun s => (a (collarParam δ 1 t, s)).2) 0 := mul_pos (deriv_boxTanh_pos _) hup
  refine ⟨(1 - boxCut ((collarArc δ 1 a (t, 0)).1.1 : ℝ)) *
      (deriv boxTanh ((a (collarParam δ 1 t, 0)).2) *
        deriv (fun s => (a (collarParam δ 1 t, s)).2) 0) +
      boxCut ((collarArc δ 1 a (t, 0)).1.1 : ℝ), ?_, ?_⟩
  · rcases hcut.1.lt_or_eq with h | h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hcut.2) hpos.le) h
    · rw [← h]
      simpa using hpos
  · rw [boxFrame, hd.deriv]
    ext
    · simp
    · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
      ring
    · simp

end Bigon

end Skein
