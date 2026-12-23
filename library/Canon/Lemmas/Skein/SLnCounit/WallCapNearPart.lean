/-
The arc that turns back in front of the wall, as a diagram in the column.
-/
import Canon.Lemmas.Skein.SLnCounit.WallPictureFrames
import Canon.Lemmas.Skein.SLnCounit.WallTurns
import Canon.Lemmas.Skein.SLnCut.FoldModel
import Canon.Lemmas.Skein.SLnCut.NearTurn

/-!
# The turn in front of the wall in the column

The part in the box of the arc that comes along a line, turns back in front of the wall and
leaves along another line is a turn over two places of the bottom of the column, with the entries
of the cap matrix.  It lies in the plane of the centres, framed towards the viewer, so in the
upper half the column and the middle block draw it alike.

## Main results

* `Skein.SLnCounit.exists_capNearPart`: the part.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein SLnCut WebPicture WallTangle Real

variable {r ρ : ℝ} {Z : ℝ → ℝ}

/-- The part in the box of the arc in front of the wall, in the coordinates of the column. -/
def capNearCurve (r s : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, 1 / 2 + 5 / 12 * (smoothTransition ((7 / 2 * s - 7 / 4 + 1) / 2) - 1 / 2),
    r * (11 / 4 - turnProfile (7 / 2 * s - 7 / 4)))

/-- The arc in front of the wall leaves the box after the time `7/4`. -/
theorem turnProfile_le_eleven_fourths_iff {t : ℝ} : turnProfile t ≤ 11 / 4 ↔ |t| ≤ 7 / 4 := by
  have habs : turnProfile |t| = turnProfile t := by
    rcases abs_choice t with h | h <;> rw [h]
    rw [SLnCut.turnProfile_neg]
  have h74 : turnProfile (7 / 4) = 11 / 4 := by
    rw [turnProfile_of_ge (by norm_num)]
    norm_num
  rw [← habs, ← h74]
  exact strictMonoOn_turnProfile.le_iff_le (abs_nonneg t) (by norm_num : (0 : ℝ) ≤ 7 / 4)

/-- The curve is smooth. -/
theorem contDiff_capNearCurve (r : ℝ) : ContDiff ℝ ∞ (capNearCurve r) := by
  have h : ContDiff ℝ ∞ fun s : ℝ => 7 / 2 * s - 7 / 4 :=
    (contDiff_const.mul contDiff_id).sub contDiff_const
  exact contDiff_const.prodMk ((contDiff_const.add (contDiff_const.mul
    ((smoothTransition.contDiff.comp ((h.add contDiff_const).div_const 2)).sub
      contDiff_const))).prodMk
    (contDiff_const.mul (contDiff_const.sub (contDiff_turnProfile.comp h))))

/-- **It is a turn with its ends on the bottom.** -/
theorem isTurnCurve_capNearCurve (hr : 0 < r) (hr' : r ≤ 1 / 32) :
    IsTurnCurve false ![1 / 2 - 5 / 24, 1 / 2 + 5 / 24] (capNearCurve r) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => 7 / 2 * s - 7 / 4) (7 / 2) s := fun s => by
    simpa using ((hasDerivAt_id s).const_mul (7 / 2 : ℝ)).sub_const (7 / 4)
  have hy : ∀ s, HasDerivAt (fun s => (capNearCurve r s).2.1)
      (5 / 12 * (deriv smoothTransition ((7 / 2 * s - 7 / 4 + 1) / 2) * (7 / 2 / 2))) s := fun s =>
    (((((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp s
      (((hd s).add_const 1).div_const 2)).sub_const (1 / 2)).const_mul (5 / 12)).const_add (1 / 2)
  have hz : ∀ s, HasDerivAt (fun s => (capNearCurve r s).2.2)
      (r * (-(deriv turnProfile (7 / 2 * s - 7 / 4) * (7 / 2)))) s := fun s =>
    (((contDiff_turnProfile.differentiable (by simp) _).hasDerivAt.comp s (hd s)).const_sub
      (11 / 4)).const_mul r
  refine ⟨contDiff_capNearCurve r, ⟨?_, ?_⟩, ⟨1 / 5, by norm_num, fun s => ⟨fun hs => ⟨rfl, ?_⟩,
    fun hs => ⟨rfl, ?_⟩⟩⟩, fun s hs => ?_, fun s _ => ?_, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_,
    fun s _ hs => ?_⟩
  · show r * (11 / 4 - turnProfile (7 / 2 * 0 - 7 / 4)) = level false
    rw [turnProfile_of_le (by norm_num)]
    simp [level]
    norm_num
  · show r * (11 / 4 - turnProfile (7 / 2 * 1 - 7 / 4)) = level false
    rw [turnProfile_of_ge (by norm_num)]
    simp [level]
    norm_num
  · simp [capNearCurve, smoothTransition.zero_of_nonpos
      (show (7 / 2 * s - 7 / 4 + 1) / 2 ≤ 0 by linarith)]
    norm_num
  · simp [capNearCurve, smoothTransition.one_of_one_le
      (show 1 ≤ (7 / 2 * s - 7 / 4 + 1) / 2 by linarith)]
    norm_num
  · have h1 := WallTangle.one_le_turnProfile (7 / 2 * s - 7 / 4)
    have h2 : turnProfile (7 / 2 * s - 7 / 4) < 11 / 4 := by
      refine lt_of_le_of_ne (turnProfile_le_eleven_fourths_iff.2
        (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)) fun h => ?_
      have h74 : turnProfile (7 / 4) = 11 / 4 := by
        rw [turnProfile_of_ge (by norm_num)]
        norm_num
      have := abs_eq_of_turnProfile_eq (h.trans h74.symm)
      rw [abs_of_pos (show (0 : ℝ) < 7 / 4 by norm_num)] at this
      rcases abs_choice (7 / 2 * s - 7 / 4) with e | e <;> rw [e] at this <;>
        linarith [hs.1, hs.2]
    have h3 := smoothTransition.nonneg ((7 / 2 * s - 7 / 4 + 1) / 2)
    have h4 := smoothTransition.le_one ((7 / 2 * s - 7 / 4 + 1) / 2)
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> simp only [capNearCurve] <;> nlinarith
  · rw [(hy s).deriv]
    have := smoothTransition.monotone.deriv_nonneg (x := (7 / 2 * s - 7 / 4 + 1) / 2)
    positivity
  · rw [(hy _).deriv]
    have := deriv_smoothTransition_pos
      (show (7 / 2 * (1 / 2) - 7 / 4 + 1) / 2 ∈ Ioo (0 : ℝ) 1 by constructor <;> norm_num)
    positivity
  · rw [(hz s).deriv]
    have hs' : (7 / 2 * s - 7 / 4 : ℝ) ≠ 0 := fun h => hs (by linarith)
    have := mul_pos hr (mul_deriv_turnProfile_pos hs')
    simp only [outward, Bool.false_eq_true, if_false]
    nlinarith

/-- The picture point of the arc at the time of the curve. -/
theorem wallMap_capNearPoint (r s : ℝ) :
    wallMap r (capNearPoint (7 / 2 * s - 7 / 4)) =
      (1 / 2, 1 / 2 + r * (smoothTransition ((7 / 2 * s - 7 / 4 + 1) / 2) - 1 / 2),
        1 / 2 - r * turnProfile (7 / 2 * s - 7 / 4)) := by
  simp [wallMap, capNearPoint]

/-- **The column draws the curve as the picture is drawn.** -/
theorem column_squeeze_capNearCurve (hr : 0 < r) (hr' : r ≤ 1 / 32) (hZ : IsColumnLevel r Z)
    (s : ℝ) :
    column r ρ Z (squeeze false (capNearCurve r s)) =
      squeeze false (wallMap r (capNearPoint (7 / 2 * s - 7 / 4))) := by
  rw [wallMap_capNearPoint]
  have h1 := WallTangle.one_le_turnProfile (7 / 2 * s - 7 / 4)
  set T := turnProfile (7 / 2 * s - 7 / 4)
  have hle : r * (11 / 4 - T) / 2 ≤ 1 / 20 := by nlinarith
  have hZe : Z (r * (11 / 4 - T) / 2) = (1 / 2 - r * T) / 2 := by
    rw [hZ.eq_add _ hle]
    ring
  have h30 : (1 / 2 - r * T) / 2 ≤ 3 / 10 := by nlinarith
  simp only [column, squeeze, capNearCurve, level, Bool.false_eq_true, if_false, zero_add,
    columnWidth, columnMid, columnDepth, columnShare]
  rw [show r * (11 / 4 - turnProfile (7 / 2 * s - 7 / 4)) / 2 = r * (11 / 4 - T) / 2 from rfl, hZe,
    smoothStep_of_le (show (36 / 100 : ℝ) < 39 / 100 by norm_num) (by linarith),
    smoothStep_of_le (show (3 / 10 : ℝ) < 35 / 100 by norm_num) h30]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only <;> ring

variable {R : Type u} [CommRing R] {n : ℕ} (v : Rˣ)

/-- The figure of the arc in the box, in the lower half of the cube. -/
theorem lowFigure_capNearWall (hr : 0 < r) (hρ : ρ ∈ Ioo (0 : ℝ) 1) (b : Bool) :
    lowFigure (R := R) (n := n) v
        (wallFrame r id '' (capNearWall b ∩ pairsOver (standardWallBox ρ))) =
      (curveFigure (fun s => wallMap r (capNearPoint (7 / 2 * s - 7 / 4))) (fun _ => (1, 0, 0))
        (outward b) (colour v)).map (squeeze false) := by
  have hp : ∀ t, 0 ≤ (capNearPoint t).1 0 := fun t => by
    simpa [capNearPoint] using zero_le_one.trans (WallTangle.one_le_turnProfile t)
  have hd : ∀ t, HasDerivAt capNearPoint (deriv capNearPoint t) t := fun t =>
    (contDiff_capNearPoint.differentiable (by simp) t).hasDerivAt
  have hbox : ∀ t, modelPoint (capNearPoint t) ∈ standardWallBox ρ ↔ |t| ≤ 7 / 4 := fun t => by
    obtain ⟨h0, h1⟩ : (modelPoint (capNearPoint t)).1.1 = (capNearPoint t).1 ∧
        (modelPoint (capNearPoint t)).2 = (capNearPoint t).2 :=
      Prod.ext_iff.1 (coe_modelPoint (hp t))
    rw [← turnProfile_le_eleven_fourths_iff, standardWallBox, mem_ofPred_eq, h0, h1]
    refine ⟨fun h => by simpa [capNearPoint] using h.2.2, fun h => ⟨?_, ?_, ?_⟩⟩
    · simpa [capNearPoint] using hρ.1.le
    · have h3 := smoothTransition.nonneg ((t + 1) / 2)
      have h4 := smoothTransition.le_one ((t + 1) / 2)
      simpa [capNearPoint] using abs_le.2 (⟨by linarith, by linarith⟩ :
        -(6 / 5 : ℝ) ≤ smoothTransition ((t + 1) / 2) - 1 / 2 ∧
          smoothTransition ((t + 1) / 2) - 1 / 2 ≤ 6 / 5)
    · simpa [capNearPoint] using h
  have hset : capNearWall b = oriented b (⋃ _ : Unit,
      framedPoints (modelCurve capNearPoint fun _ => (0, 1)) univ) := by
    rw [iUnion_const]
    rfl
  have hK : {t ∈ (univ : Set ℝ) | modelPoint (capNearPoint t) ∈ standardWallBox ρ} =
      Icc (-(7 / 4)) (7 / 4) :=
    ext fun t => ⟨fun h => abs_le.1 ((hbox t).1 h.2), fun h => ⟨trivial, (hbox t).2 (abs_le.2 h)⟩⟩
  have hG : ∀ t, deriv (fun t => wallMap r (capNearPoint t)) t =
      wallLin r (deriv capNearPoint t) := fun t =>
    ((hasFDerivAt_wallMap r _).comp_hasDerivAt t (hd t)).deriv
  rw [hset, image_wallFrame_iUnion r id (fun _ t _ => (hd t).hasDerivWithinAt) (fun _ t _ => hp t)
    uniqueDiffOn_univ b, iUnion_const, hK]
  simp only [id, fderiv_id, ContinuousLinearMap.coe_id', ← hG]
  rw [framedSet_congr (c' := fun t => wallMap r (capNearPoint t))
    (v' := fun t => outward b • deriv (fun t => wallMap r (capNearPoint t)) t)
    (ν' := fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (fun _ _ => rfl) (fun t _ =>
      ⟨1, r⁻¹, 0, one_pos, inv_pos.2 hr, (one_smul _ _).symm, by simp [wallLin, hr.ne']⟩),
    lowFigure_framedSet v _ _ _ (outward_ne_zero b),
    ← curveFigure_comp_affine (show -(7 / 4 : ℝ) < 7 / 4 by norm_num)]
  congr 2
  funext s
  congr 2
  ring

/-- **The part of the turn in front of the wall**: over two places of the bottom, drawn in the
column as the picture, with the entries of the cap matrix. -/
theorem exists_capNearPart (hr : 0 < r) (hr' : r ≤ 1 / 32) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hZ : IsColumnLevel r Z)
    (hq : ∀ i, (![1 / 2 - 5 / 24, 1 / 2 + 5 / 24] : Fin 2 → ℝ) i ∈ Ioo (0 : ℝ) 1)
    (hmono : StrictMono (![1 / 2 - 5 / 24, 1 / 2 + 5 / 24] : Fin 2 → ℝ)) (b : Bool) :
    ∃ D : Diagram (endRow (R := R) (n := n) v ![b, !b] ![1 / 2 - 5 / 24, 1 / 2 + 5 / 24] hq hmono)
        (Boundary.empty : Boundary (VectorCat R n v)),
      (D.figure.map (squeeze false)).map (column r ρ Z) =
          lowFigure v (wallFrame r id '' (capNearWall b ∩ pairsOver (standardWallBox ρ))) ∧
        D.figure.map middleTop = (D.figure.map (squeeze true)).map (column r ρ Z) ∧
        ∀ x y : Fin n, entry (D.presentedVal (VectorCat.isRibbon_twist v) isCentred_endRow
          Boundary.isCentred_empty) [x, y] [] = capMat v (x, y) PUnit.unit := by
  have h := isTurnCurve_capNearCurve hr hr'
  obtain ⟨D, hD, hentry⟩ := exists_turn_bot (R := R) (n := n) v hq hmono b h
  have hdiff : Differentiable ℝ (capNearCurve r) := h.contDiff.differentiable (by simp)
  have hσ : (if b then 1 else -1 : ℝ) = outward b := by cases b <;> simp [outward]
  rw [hσ] at hD
  refine ⟨D, ?_, ?_, hentry⟩
  · rw [hD, curveFigure, map_column_curveFigureOn hr hr' hρ hZ false hdiff,
      lowFigure_capNearWall v hr hρ b, curveFigure]
    have hw : Differentiable ℝ fun s => wallMap r (capNearPoint (7 / 2 * s - 7 / 4)) := fun s =>
      (hasFDerivAt_wallMap r _).differentiableAt.comp s
        ((contDiff_capNearPoint.differentiable (by simp) _).comp s (by fun_prop))
    rw [curveFigureOn_map_squeeze false hw]
    congr 1
    · exact funext (column_squeeze_capNearCurve hr hr' hZ)
    · simp
  · refine map_middleTop_of_planar (ι := Unit) hr hr' hρ hZ
      (by rw [hD, iUnion_const]) (fun _ => hdiff) (fun _ s hs => ⟨rfl, ?_⟩)
      (by simp [hD, curveFigure])
    have := turnProfile_le_eleven_fourths_iff.2
      (abs_le.2 (⟨by linarith [hs.1], by linarith [hs.2]⟩ :
        -(7 / 4) ≤ 7 / 2 * s - 7 / 4 ∧ 7 / 2 * s - 7 / 4 ≤ 7 / 4))
    exact mul_nonneg hr.le (by linarith)

end Skein.SLnCounit

end
