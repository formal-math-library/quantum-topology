/-
The map that bends a short edge and its new leaf into the place where an edge is cut.
-/
import Canon.Bridge.Proofs.Clasper.Model.Edge
import Canon.Lemmas.Links5.Proofs.CutEdge.Embedding

/-!
# Bending a short edge

In the coordinates `(u, v, h)` of a band the short edge with its new leaf is flat and long.  The map
`Links5.CutEdge.bendMap` shortens it, makes it thin and tilts it by `1/4` across the band; near the
old end of the edge it is the identity.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Links5.CutEdge

open Canon.UnknotTube (V contDiff_coord)
open Clasper.ModelBridge

/-- The position along the old edge over the position along the short edge. -/
def bendRun : ℝ → ℝ := mix (23 / 10) (12 / 5) id fun u => 229 / 100 + u / 20

/-- The height over the plane of the bent short edge. -/
def bendHeight (u h : ℝ) : ℝ :=
  (1 - step (23 / 10) (12 / 5) u) * h + step (23 / 10) (12 / 5) u * (squeeze h / 50)

/-- Four times the slope of the bent short edge across the band. -/
def bendTilt (x : ℝ) : ℝ := Real.smoothTransition (20 * (x - 13 / 5) + 4)

/-- The bending of a short edge. -/
def bendMap (q : V) : V :=
  !₂[bendRun (q 0), q 1, bendHeight (q 0) (q 2) + bendTilt (bendRun (q 0)) * (q 1 / 4)]

variable {u h : ℝ}

theorem bendRun_eq_self (h : u ≤ 23 / 10) : bendRun u = u := mix_eq_left (by norm_num) h

theorem bendRun_eq_line (h : 12 / 5 ≤ u) : bendRun u = 229 / 100 + u / 20 :=
  mix_eq_right (by norm_num) h

theorem exists_hasDerivAt_bendRun (u : ℝ) : ∃ d, 0 < d ∧ HasDerivAt bendRun d u :=
  exists_hasDerivAt_mix (by norm_num) (hasDerivAt_id u) one_pos
    (((hasDerivAt_id u).div_const 20).const_add _) (by norm_num) fun h => by
      show u ≤ 229 / 100 + u / 20
      linarith [h.2]

theorem strictMono_bendRun : StrictMono bendRun :=
  strictMono_of_exists_hasDerivAt exists_hasDerivAt_bendRun

theorem bendHeight_eq_self (hu : u ≤ 23 / 10) : bendHeight u h = h := by
  simp [bendHeight, step_eq_zero (by norm_num : (23 / 10 : ℝ) < 12 / 5) hu]

theorem bendHeight_zero : bendHeight u 0 = 0 := by
  simp [bendHeight, squeeze_eq_self (x := 0) (by norm_num)]

theorem abs_bendHeight_lt (hu : 12 / 5 ≤ u) : |bendHeight u h| < 1 / 40 := by
  have := abs_squeeze_lt h
  rw [bendHeight, step_eq_one (by norm_num) hu, sub_self, zero_mul, zero_add, one_mul, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 50)]
  linarith

theorem exists_hasDerivAt_bendHeight (u h : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (bendHeight u) d h := by
  obtain ⟨d, hd, hs⟩ := exists_hasDerivAt_squeeze h
  refine ⟨_, ?_, ((hasDerivAt_id h).const_mul _).add ((hs.div_const 50).const_mul _)⟩
  have h0 : 0 ≤ step (23 / 10) (12 / 5) u := step_nonneg
  have h1 : step (23 / 10) (12 / 5) u ≤ 1 := step_le_one
  rcases h0.eq_or_lt with h2 | h2
  · rw [← h2]
    norm_num
  · have := mul_pos h2 (div_pos hd (by norm_num : (0 : ℝ) < 50))
    linarith

theorem bendTilt_eq_zero (h : u ≤ 12 / 5) : bendTilt u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem bendTilt_eq_one (h : 49 / 20 ≤ u) : bendTilt u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Near the old end of the edge nothing is bent. -/
theorem bendMap_eq_self {q : V} (h : q 0 ≤ 23 / 10) : bendMap q = q := by
  ext i
  fin_cases i <;>
    simp [bendMap, bendRun_eq_self h, bendHeight_eq_self h,
      bendTilt_eq_zero (by linarith : q 0 ≤ 12 / 5)]

theorem contDiff_bendMap : ContDiff ℝ ∞ bendMap := by
  have hr : ContDiff ℝ ∞ fun q : V => bendRun (q 0) :=
    (contDiff_mix contDiff_id (contDiff_const.add (contDiff_id.div_const _)) :
      ContDiff ℝ ∞ bendRun).comp (contDiff_coord 0)
  have hs : ContDiff ℝ ∞ fun q : V => step (23 / 10) (12 / 5) (q 0) :=
    contDiff_step.comp (contDiff_coord 0)
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact hr
  · exact contDiff_coord 1
  · exact (((contDiff_const.sub hs).mul (contDiff_coord 2)).add
      (hs.mul ((contDiff_squeeze.comp (contDiff_coord 2)).div_const _))).add
        ((Real.smoothTransition.contDiff.comp ((contDiff_const.mul (hr.sub contDiff_const)).add
          contDiff_const)).mul ((contDiff_coord 1).div_const _))

theorem isPosEmbedding_bendMap : IsPosEmbedding univ bendMap := by
  refine ⟨fun p _ => contDiff_bendMap.contDiffAt, fun p _ => ?_, injOn_univ.2 fun p q h => ?_⟩
  · refine .of_triangular (contDiff_bendMap.differentiable (by simp) p) (Equiv.refl _)
      (fun i j hij => Eventually.of_forall fun t => ?_) fun i => ?_
    · fin_cases i <;> fin_cases j <;> simp [bendMap] at hij ⊢
    · fin_cases i
      · obtain ⟨d, hd, h⟩ := exists_hasDerivAt_bendRun (p 0)
        exact ⟨d, hd, by
          simpa [bendMap] using HasDerivAt.comp_const_add (p 0) 0 (by simpa using h)⟩
      · exact ⟨1, one_pos, by simpa [bendMap] using (hasDerivAt_id (0 : ℝ)).const_add (p 1)⟩
      · obtain ⟨d, hd, h⟩ := exists_hasDerivAt_bendHeight (p 0) (p 2)
        exact ⟨d, hd, by
          simpa [bendMap] using (HasDerivAt.comp_const_add (p 2) 0 (by simpa using h)).add_const
            (bendTilt (bendRun (p 0)) * (p 1 / 4))⟩
  · have h0 := strictMono_bendRun.injective (congrArg (fun r : V => r 0) h)
    have h1 : p 1 = q 1 := by simpa [bendMap] using congrArg (fun r : V => r 1) h
    have h2 := congrArg (fun r : V => r 2) h
    have e0 : p 0 = q 0 := h0
    simp only [bendMap] at h2
    have hm : StrictMono (bendHeight (q 0)) :=
      strictMono_of_exists_hasDerivAt (exists_hasDerivAt_bendHeight (q 0))
    have e2 : p 2 = q 2 := hm.injective (by
      rw [e0, h1] at h2
      simpa using h2)
    ext i
    fin_cases i
    exacts [e0, h1, e2]

end Links5.CutEdge
