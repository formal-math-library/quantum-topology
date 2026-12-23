import Canon.Lemmas.Supplements.CobordismAction.CoreFrames
import Canon.Lemmas.Supplements.CobordismAction.CutMotion
import Canon.Lemmas.Supplements.CobordismAction.Proofs.MotionChains
import Canon.Lemmas.Supplements.CobordismAction.Proofs.MovedTuple
import Canon.Lemmas.Supplements.CobordismAction.Proofs.PictureScaling

/-!
# The paths of the scaled pictures can be straightened

When the strand region has collapsed and its pictures have been scaled, the matrices of their paths
are diagonal and positive.  So the straight paths take their place.

## Main results

* `Supplements.carriedPath_eq_diagonal`: the paths after the collapse.
* `Supplements.isStraightenable_scalingMotion`: the paths after the scaling can be straightened.
-/

open scoped Matrix
open HigherBord HigherFusion

noncomputable section

namespace Supplements

/-- A path of diagonal matrices that are positive after the time zero can be straightened. -/
theorem isStraightenable_of_diagonal {h : C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ)}
    (H : ∀ t, ∃ d : Fin 3 → ℝ, h t = Matrix.diagonal d ∧ (0 < t → ∀ i, 0 < d i)) :
    IsStraightenable h := by
  choose d hd hpos using H
  refine isStraightenable_of_isLowerTriangular (fun t => ?_) fun t ht i => ?_
  · rw [hd]
    exact Matrix.blockTriangular_diagonal _
  · rw [hd, Matrix.diagonal_apply_eq]
    exact hpos t ht i

variable {len : Fin 3 → ℕ} {m l : ℕ} {k : Fin 3 → ℕ} {ι : ℕ → ℕ}

/-- The matrices that the collapse carries next to a core line are diagonal. -/
theorem carriedPath_eq_diagonal {P : Set (PicturePoint l)}
    (had : (collapseMotion len).IsAdapted P) {z : PicturePoint l} (hz : z ∈ P) {y : Fin 3 → ℝ}
    (hy : regionCollapse 1 y = z.2.1) (h : gapOffset (y 0) ^ 2 + gapOffset (y 1) ^ 2 < 1 / 4)
    (t : unitInterval) : carriedPath ((collapseMotion len).jacobian 1 y) z.2.2 t =
      Matrix.diagonal ![1, 1, (z.2.2 t).det] := by
  have hC : z.2.1 ∈ cutCore := hy ▸ (regionCollapse_mem_cutCore_iff zero_le_one le_rfl).2
    (show _ ≤ (3 / 4 : ℝ) by linarith)
  obtain ⟨c, hc, h'⟩ := exists_fderiv_regionCollapse_eq h
  rcases h' with rfl | h'
  · have hJ : (collapseMotion len).jacobian 1 y = Matrix.diagonal ![0, 0, 1] := by
      ext i j
      have := congrFun (hc (Pi.single j 1)) i
      rw [RegionMotion.jacobian, LinearMap.toMatrix'_apply]
      refine this.trans ?_
      fin_cases i <;> fin_cases j <;> simp
    have h₀ := had.core z hz hC t 0 (by decide)
    have h₁ := had.core z hz hC t 1 (by decide)
    rw [carriedPath_apply, hJ, Matrix.det_fin_three, h₀, h₁]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h₀, h₁]
  · have h₁ : z.2.2 = 1 := had.beads z hz hC (show gapOffset (z.2.1 2) ^ 2 ≤ 9 / 16 by
      rw [← hy]
      linarith)
    rw [carriedPath_apply, h₁]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- **The paths of the scaled pictures can be straightened.** -/
theorem isStraightenable_scalingMotion {M : PictureMotion (Cell.standard len)} (hι : ι.Injective)
    (hιa : ∀ n, 7 ≤ ι n)
    (hM : ∀ {m : ℕ} {k : Fin 3 → ℕ} {l : ℕ} (q : PictureTuple (Cell.standard len) m k l), ∀ β,
      (collapseMotion len).IsAdapted ((M.move (OrderHom.const _ 1) q).1.2.2 β))
    (q : PictureTuple (Cell.standard len) m k l) (β : Fin m) :
    ∀ z ∈ (((scalingMotion len (S := 100) (by norm_num)).after
      ((regionFrames len).toPictureMotion.after (M.carry (collapseMotion len) hι hιa hM))).move
        (OrderHom.const _ 1) q).1.2.2 β, IsStraightenable z.2.2 := by
  intro z hz
  obtain ⟨w, hw, hsmall, rfl⟩ := (mem_scalingMotion_one _ _).1 hz
  obtain ⟨v, hv, rfl⟩ := hw
  obtain ⟨u, hu, y, hy, h₁, h₂⟩ := hv
  have ht : ambientTime (OrderHom.const (Fin (l + 1)) (1 : Fin 2)) u.1.2.2.1 = 1 :=
    motionTime_one _
  rw [ht] at hy h₂
  have hv : v.2.1 = y := congrArg Prod.fst h₂
  have hs : ∀ i : Fin 2, gapOffset (y i.castSucc) ^ 2 ≤ 1 / 160000 := fun i => by
    have h : |4 * 100 * gapOffset (y i.castSucc)| < 1 := hv ▸ hsmall i
    have := ((sq_lt_one_iff_abs_lt_one _).2 h).le
    linarith
  have h0 : gapOffset (y 0) ^ 2 ≤ 1 / 160000 := hs 0
  have h1 : gapOffset (y 1) ^ 2 ≤ 1 / 160000 := hs 1
  obtain ⟨a, b, ha, hb, hL⟩ := exists_regionFrameMatrix_eq_diagonal (q := y) (by linarith)
  refine isStraightenable_of_diagonal fun t => ?_
  -- the frame of the region
  let e : unitInterval := unitTime (OrderHom.const _ 1) v.1.2.2 * unitInterval.symm t
  let f : Fin 3 → ℝ := fun i => 1 - (e : ℝ) + e * ![a, a, b] i
  have hf : ∀ i, 0 < f i := fun i => by
    have hi : 0 < ![a, a, b] i := by fin_cases i <;> assumption
    rcases e.2.1.eq_or_lt with he | he
    · simp [f, ← he]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 e.2.2) (mul_pos he hi)
  have hframe : ((regionFrames len).frame (e, v.target
      ((M.carry (collapseMotion len) hι hιa hM).move (OrderHom.const _ 1) q).1.1))⁻¹ =
        Matrix.diagonal fun i => (f i)⁻¹ := by
    have h : (regionFrames len).frame (e, v.target
        ((M.carry (collapseMotion len) hι hιa hM).move (OrderHom.const _ 1) q).1.1) =
          Matrix.diagonal f := by
      change (1 - (e : ℝ)) • 1 + (e : ℝ) • regionFrameMatrix v.2.1 = _
      rw [hv, hL]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [f]
    rw [h]
    exact Matrix.inv_eq_right_inv (by
      rw [Matrix.diagonal_mul_diagonal]
      simp [(hf _).ne'])
  refine ⟨fun i => ((1 - (t : ℝ)) * ![4 * 100, 4 * 100, deriv (beadHeight 100) (y 2)] i + t) *
    (![1, 1, (u.2.2 t).det] i * (f i)⁻¹), ?_, fun h i => ?_⟩
  · change enlargedPath 100 v.2.1 t * (v.2.2 t * ((regionFrames len).frame (e, v.target _))⁻¹) = _
    rw [hframe, h₂, carriedPath_eq_diagonal (hM q β) hu hy (by linarith),
      Matrix.diagonal_mul_diagonal]
    exact Matrix.diagonal_mul_diagonal _ _
  · have hdet := ((M.move (OrderHom.const _ 1) q).2 β).det_pos u hu t h
    have h2 := deriv_beadHeight_nonneg (S := 100) (by norm_num) (y 2)
    refine mul_pos (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 t.2.2) ?_) h)
      (mul_pos ?_ (inv_pos.2 (hf i)))
    · fin_cases i
      · simp
      · simp
      · exact h2
    · fin_cases i
      · simp
      · simp
      · exact hdet

end Supplements
