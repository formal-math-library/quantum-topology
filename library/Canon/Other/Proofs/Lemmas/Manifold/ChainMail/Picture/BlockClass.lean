import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.BlockLegs
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Placement
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.LocalGenerator

/-!
# The orientation of the model of a block

The model carries the inner simplex of a positive tetrahedron into the unit ball and, round the
centre, with the sense of space; that of a negative one with the opposite sense. No point but
the centre is sent against the linear picture of the tetrahedron, so the straight homotopy to
that picture keeps the frontier away from the centre.

## Main definitions

* `Canon.ChainMail.blockSimplex`: the inner simplex in the model.

## Main results

* `Canon.ChainMail.norm_blockSimplex_lt_one`;
* `Canon.ChainMail.hasLocalOrientationClass_blockSimplex`.
-/

open Set Real
open scoped Manifold

noncomputable section

namespace Canon.ChainMail

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The inner simplex of a tetrahedron in the model of its block. -/
def blockSimplex (b : Bool) : SingularSimplex E3 3 :=
  ⟨fun u => blockMap b (shrinkPoint u).1, (continuousOn_blockMap b).comp_continuous
    (continuous_subtype_val.comp continuous_shrinkPoint) fun u => (shrinkPoint u).2⟩

theorem blockSimplex_apply (b : Bool) (u : stdSimplex ℝ (Fin 4)) :
    blockSimplex b u = blockMap b (shrinkPoint u).1 := rfl

/-- The inner simplex stays inside the unit ball. -/
theorem norm_blockSimplex_lt_one (b : Bool) (u : stdSimplex ℝ (Fin 4)) :
    ‖blockSimplex b u‖ < 1 := by
  have hsix : ∀ k, 1 / 6 ≤ (shrinkPoint u).1 k := fun k => by
    show 1 / 6 ≤ 1 / 6 + u.1 k / 3
    linarith [u.2.1 k]
  set w := (shrinkPoint u).1
  have hw : w ∈ stdSimplex ℝ (Fin 4) := (shrinkPoint u).2
  suffices h : ‖positiveModel w‖ < 1 by
    rw [blockSimplex_apply]
    cases b
    · simpa [blockMap, norm_mirrorPoint] using h
    · exact h
  have hi := nearestFace_le w
  rw [positiveModel]
  set i := nearestFace w
  have hc : blockHeight w ≤ 2 / 3 := by
    rw [blockHeight_eq hw hi]
    linarith [(faceGauge_scaled_le hw hi).2.1, hsix i]
  rcases model_cases hw hi hc with h | ⟨s, x, y, h, hs0, hs, hxy⟩
  · exact h
  · have hs' : s ≤ 2 / 3 := by linarith [hsix i]
    rw [h]
    refine (sq_lt_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    clear_value i
    fin_cases i <;> simp [legAxis, legRight, upright] <;> nlinarith

/-- The centre of the tetrahedron. -/
theorem realisePoint_barycentre :
    realisePoint (fun _ => (1 / 4 : ℝ)) = 0 := by
  ext k
  fin_cases k <;> simp [realisePoint]

/-- The centre goes to the centre. -/
theorem blockMap_centre (b : Bool) : blockMap b (fun _ => (1 / 4 : ℝ)) = 0 := by
  have h : positiveModel (fun _ => (1 / 4 : ℝ)) = 0 := by
    simp [positiveModel, conePoint]
  cases b
  · rw [blockMap, if_neg Bool.false_ne_true, h]
    ext k
    fin_cases k <;> simp [mirrorPoint]
  · exact h

/-- No point but the centre goes against the linear picture. -/
theorem eq_centre_of_positiveModel {w : Fin 4 → ℝ} (hw : w ∈ stdSimplex ℝ (Fin 4)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (h : (1 - s) • positiveModel w + s • realisePoint w = 0) :
    w = fun _ => 1 / 4 := by
  have hi := nearestFace_le w
  obtain ⟨hμ, -, hp⟩ := faceGauge_scaled_le hw hi
  rw [positiveModel] at h
  set i := nearestFace w
  rcases hμ.eq_or_lt with hμ | hμ
  · exact eq_quarter i hw hi hμ.symm
  exfalso
  obtain ⟨t, ht, et⟩ := faceImage_ne_zero i hp
  set e := cellPoint (legTurn i) ((1 - 4 * w i)⁻¹ • faceCoord i w)
  rw [conePoint, et, cellVector, smul_smul, smul_smul, smul_smul] at h
  set a := (1 - s) * (1 - 4 * w i) * t * 2
  have ha : 0 ≤ a :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith [hs.2]) hμ.le) ht.le) zero_le_two
  have hsum : ∑ k, (a * cellWeights i e k + s * w k) = a + s := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_cellWeights, hw.2]
    ring
  have hlin : realisePoint (fun k => a * cellWeights i e k + s * w k) = 0 := by
    rw [← h]
    ext k
    fin_cases k <;> simp [realisePoint, a] <;> ring
  have e' := congrFun (eq_of_realisePoint (w' := fun _ => (a + s) / 4)
    (by rw [hsum]; simp; ring) (by
      rw [hlin]
      ext k
      fin_cases k <;> simp [realisePoint])) i
  simp only [cellWeights_self, mul_zero, zero_add] at e'
  have hwi : w i < 1 / 4 := by linarith
  rcases hs.1.eq_or_lt with hs0 | hs0
  · rw [← hs0] at e'
    have : 0 < a := by
      simp only [a, ← hs0, sub_zero, one_mul]
      positivity
    linarith
  · nlinarith [mul_lt_mul_of_pos_left hwi hs0]

/-- The linear picture of the inner simplex. -/
private def linearVertex (b : Bool) (k : Fin 4) : E3 :=
  let p := (1 / 3 : ℝ) • realisePoint (Pi.single k 1)
  if b then p else mirrorPoint p

private theorem straightSimplex_linearVertex (b : Bool) (u : stdSimplex ℝ (Fin 4)) :
    straightSimplex (linearVertex b) u =
      if b then realisePoint (shrinkPoint u).1 else mirrorPoint (realisePoint (shrinkPoint u).1) := by
  rw [straightSimplex_apply, Fin.sum_univ_four]
  simp only [show ∀ k, u k = u.1 k from fun _ => rfl]
  ext k
  cases b <;> fin_cases k <;>
    simp [linearVertex, realisePoint, mirrorPoint, shrinkPoint] <;> ring

private theorem shrinkPoint_eq_centre {u : stdSimplex ℝ (Fin 4)}
    (h : (shrinkPoint u).1 = fun _ => 1 / 4) (k : Fin 4) : u k = 1 / 4 := by
  have e : 1 / 6 + u.1 k / 3 = 1 / 4 := congrFun h k
  show u.1 k = 1 / 4
  linarith

/-- The inner simplex of a tetrahedron, counted with its sign, has the class of space at the
centre of the model. -/
theorem hasLocalOrientationClass_blockSimplex (b : Bool) :
    HasLocalOrientationClass (n := 3) (standardOrientation 3) (0 : E3)
      ((if b then 1 else -1 : ℤ) • (blockSimplex b).toChain) := by
  refine ⟨straightSimplex (linearVertex b), if b then 1 else -1,
    ⟨finrank_euclideanSpace_fin, linearVertex b, by simp [chartAt_self_eq],
      ⟨SimplexSphere.barycentre, fun k => ?_,
      ?_⟩, fun t => by simp [straightSimplex_apply, chartAt_self_eq], ?_⟩, ?_⟩
  · rw [SimplexSphere.barycentre_apply]
    positivity
  · rw [← straightSimplex_apply, straightSimplex_linearVertex]
    have : (shrinkPoint (SimplexSphere.barycentre (n := 3))).1 = fun _ => 1 / 4 := by
      funext k
      show 1 / 6 + SimplexSphere.barycentre k / 3 = 1 / 4
      rw [SimplexSphere.barycentre_apply]
      norm_num
    rw [this, realisePoint_barycentre]
    cases b <;> ext k <;> fin_cases k <;> simp [mirrorPoint, chartAt_self_eq]
  · cases b
    · refine Or.inr ⟨rfl, ?_⟩
      show IsPositiveFrame (-euclideanOrientation 3) _
      simp only [euclideanOrientation]
      rw [Module.Basis.orientation, isPositiveFrame_neg_rayOfNeZero, Module.Basis.det_reindex,
        Module.Basis.det_apply, Matrix.det_fin_three]
      simp [Module.Basis.toMatrix_apply, linearVertex, mirrorPoint, realisePoint]
      norm_num
    · refine Or.inl ⟨rfl, ?_⟩
      show IsPositiveFrame (euclideanOrientation 3) _
      simp only [euclideanOrientation]
      rw [Module.Basis.orientation, isPositiveFrame_rayOfNeZero, Module.Basis.det_reindex,
        Module.Basis.det_apply, Matrix.det_fin_three]
      simp [Module.Basis.toMatrix_apply, linearVertex, realisePoint]
  · rw [← zsmul_sub]
    refine IsNullAway.zsmul (isNullAway_sub_of_homotopy
      (⟨fun p => (1 - (p.1 : ℝ)) • straightSimplex (linearVertex b) p.2 +
        (p.1 : ℝ) • blockSimplex b p.2, by fun_prop⟩) (fun t => by simp) (fun t => by simp)
      fun s u hu h0 => ?_) _
    obtain ⟨k, hk⟩ := hu
    have hs' : (1 - (s : ℝ)) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [s.2.2], by linarith [s.2.1]⟩
    have h : (1 - (1 - (s : ℝ))) • positiveModel (shrinkPoint u).1 +
        (1 - (s : ℝ)) • realisePoint (shrinkPoint u).1 = 0 := by
      change (1 - (s : ℝ)) • straightSimplex (linearVertex b) u +
        (s : ℝ) • blockSimplex b u = 0 at h0
      rw [straightSimplex_linearVertex, blockSimplex_apply] at h0
      rw [sub_sub_cancel, add_comm]
      cases b
      · have := congrArg mirrorPoint h0
        ext l
        have e0 := congrArg (fun v : E3 => v 0) h0
        have e1 := congrArg (fun v : E3 => v 1) h0
        have e2 := congrArg (fun v : E3 => v 2) h0
        simp [blockMap, mirrorPoint] at e0 e1 e2
        fin_cases l <;> simp <;> linarith
      · exact h0
    linarith [shrinkPoint_eq_centre (eq_centre_of_positiveModel (shrinkPoint u).2 hs' h) k]

end Canon.ChainMail

end
