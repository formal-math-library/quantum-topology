/-
The sign of a zero on a closed piece is the parity of the outward field times the monopole's.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.GluedSign.TurnedFactor
import Canon.Lemmas.SeibergWitten.Reduction.Main
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.Parity
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.ZeroSignRepresentative
import Canon.Lemmas.SeibergWitten.TurnDefect.Parity
import Canon.Lemmas.SeibergWitten.TurnDefect.VectorField

/-!
# The sign of a zero on a closed piece

Without ends the turned field is the outward field and the turned configuration is zero, so by
the factorisation of the sign of a configuration the sign of a zero is the parity of the turn of
the outward field times the sign of the monopole.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Data.zeroSign_mk_eq_turnParity_mul`: the rule.
* `SeibergWitten.TorsionSide.TorusManifold.Data.zeroSign_mk_eq_closedParity_mul`: the same sign
  for all data.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Filter Quaternion Manifold MeasureTheory Module AffineMap

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

open Cylinder

attribute [local instance] holderTriple_four fact_one_le_four

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H}

/-- Without ends the exhaustion is nowhere positive. -/
private theorem exhaustion_nonpos (d : P.PreData b) (hP : P.numEnds = 0) (x : P.carrier) :
    d.exhaustion x ≤ 0 :=
  not_lt.1 fun hx => ((d.exhaustion_pos_iff x).1 hx).elim fun i _ => (hP ▸ i).elim0

/-- Without ends the turned field is the outward field and the turned configuration is zero. -/
private theorem turned_eq (d : P.PreData b) (Q : P.OutwardField) (hP : P.numEnds = 0) :
    d.turnedField Q = Q.toFun ∧ d.turnedConfiguration Q = fun _ => 0 := by
  refine ⟨funext fun x => ?_, funext fun x => ?_⟩ <;>
    have hx := exhaustion_nonpos d hP x <;> have hR := PreData.turnDepth_pos Q
  · simp [PreData.turnedField, Real.smoothTransition.zero_of_nonpos
      (by linarith : d.exhaustion x - PreData.turnDepth Q ≤ 0)]
  · simp [PreData.turnedConfiguration, Real.smoothTransition.zero_of_nonpos
      (by linarith : d.exhaustion x - PreData.turnDepth Q - 1 ≤ 0)]

/-- Without ends the sign of a configuration is the parity of the field times its sign. -/
theorem PreData.pieceSign_eq_turnParity_mul [CompactSpace P.carrier] (d : P.PreData b)
    (Q : P.OutwardField) (hP : P.numEnds = 0) {u : P.Field}
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) P.carrier)) ∧
      ∀ x, u x ≠ 0)
    {f : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)} (hf : Continuous f) {c : Configuration d.isFrame}
    (hc : jetValueFour finrank_euclideanSpace_fin d.isFrame (ℍ[ℝ] × (Fin 3 → ℝ)) c
      =ᵐ[frameVolume d.frame] f) :
    (d.pieceSign Q u f : ℤ) = (turnParity finrank_euclideanSpace_fin d.isFrame hu
      (contMDiff_direction d.isFrame Q.toFun Q.contMDiff Q.ne_zero) : ℤ) *
        monopoleSign d.isFrame u c := by
  set q := direction d.isFrame Q.toFun
  have hq := contMDiff_direction d.isFrame Q.toFun Q.contMDiff Q.ne_zero
  have hq1 : ∀ x, q x ⬝ᵥ q x = 1 := fun x =>
    dotProduct_direction_self d.isFrame _ (Q.ne_zero x)
  have hbot : comap d.exhaustion atTop = ⊥ :=
    empty_mem_iff_bot.1 (mem_of_superset (preimage_mem_comap (Ioi_mem_atTop (0 : ℝ)))
      fun x hx => absurd hx (not_lt.2 (exhaustion_nonpos d hP x)))
  have hdir : ∀ x, 1 < d.exhaustion x →
      direction d.isFrame u x = direction d.isFrame d.endField x :=
    fun x hx => absurd hx (by linarith [exhaustion_nonpos d hP x])
  have hv : IsEndField d.isFrame d.endField u :=
    ⟨hu.1, hu.2, _, d.isCompact_le 1, fun x hx => hdir x (not_le.1 hx)⟩
  have hm : ∀ {F : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)}, Continuous F →
      MemLp (linearizationField d.isFrame u F) ∞ (frameVolume d.frame) := fun hF =>
    d.memLp_top_linearizationField_of_tendsto hdir hv hF (s := 0) (by rw [hbot]; exact tendsto_bot)
  have hD := d.memLp_defectTerm_turnedField Q
  rw [(turned_eq d Q hP).1] at hD
  have h0 : (0 : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 4 (frameVolume d.frame)) =ᵐ[frameVolume d.frame]
      fun _ => (0 : ℍ[ℝ] × (Fin 3 → ℝ)) :=
    Lp.coeFn_zero _ _ _
  rw [monopoleSign_eq_turnParity_mul finrank_euclideanSpace_fin d.isFrame hu hq hq1
    (isTurned_zero (q := q) d.isFrame) c, ← Units.val_mul, ← mul_assoc, Int.units_mul_self,
    one_mul, PreData.pieceSign, (turned_eq d Q hP).1, (turned_eq d Q hP).2,
    pieceParity_eq (hm continuous_const) (hm hf) hD]
  refine congrArg (fun k : ℤ => ((k.negOnePow : ℤˣ) : ℤ))
    (SpectralFlow.segmentFlow_congr _ fun t => ?_)
  rw [defectFamily_lineMap finrank_euclideanSpace_fin hu hq h0 hc (hm continuous_const) (hm hf)
    hD t]
  simp [lineMap_apply_ring']

/-- **The sign of a zero on a closed piece.** -/
theorem Data.zeroSign_mk_eq_turnParity_mul [CompactSpace P.carrier] (d : P.Data b)
    (Q : P.OutwardField) (hP : P.numEnds = 0)
    (p : EndSolution d.isFrame d.endField d.form d.reference) (c : Configuration d.isFrame)
    (hc : ∀ᵐ x ∂frameVolume d.frame,
      c.1 x = (p.1.2 x, fun i => frameDeriv d.frame i p.1.2 x)) :
    d.zeroSign Q (Quot.mk _ p) = (turnParity finrank_euclideanSpace_fin d.isFrame
      ⟨p.2.1.contMDiff, p.2.1.ne_zero⟩
      (contMDiff_direction d.isFrame Q.toFun Q.contMDiff Q.ne_zero) : ℤ) *
        monopoleSign d.isFrame p.1.1 c := by
  have hτ := exhaustion_nonpos d.toPreData hP
  rw [d.zeroSign_mk Q p (fun x hx => absurd hx (by linarith [hτ x]))
    ((empty_mem_iff_bot.1 (mem_of_superset (preimage_mem_comap (Ioi_mem_atTop (0 : ℝ)))
      fun x hx => absurd hx (not_lt.2 (hτ x)))).symm ▸ tendsto_bot)]
  refine d.toPreData.pieceSign_eq_turnParity_mul Q hP _ p.2.2.contMDiff.continuous ?_
  filter_upwards [coeFn_jetValueFour finrank_euclideanSpace_fin d.isFrame c, hc] with x h1 h2
  rw [h1, h2]

/-- Without ends the parity of the turn of an outward field is the closed parity, in every positive
frame. -/
theorem PreData.turnParity_eq_closedParity [CompactSpace P.carrier] (d : P.PreData b)
    (Q : P.OutwardField) (hP : P.numEnds = 0) {u : P.Field}
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) P.carrier)) ∧
      ∀ x, u x ≠ 0) :
    turnParity finrank_euclideanSpace_fin d.isFrame hu
      (contMDiff_direction d.isFrame Q.toFun Q.contMDiff Q.ne_zero) = P.closedParity Q.toFun := by
  have h : ((P.numEnds = 0 ∧
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, Q.toFun x⟩ : TangentBundle (𝓡 3) P.carrier)) ∧
      ∀ x, Q.toFun x ≠ 0) ∧
      ∃ (e : Fin 3 → P.Field)
        (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ),
        ∀ x, ((he.toBasisAt (mem_univ x)).reindex
          (finCongr finrank_euclideanSpace_fin.symm)).orientation = P.orientation.toFun x :=
    ⟨⟨⟨hP, Q.contMDiff⟩, Q.ne_zero⟩, d.frame, d.isFrame, d.orientation_eq⟩
  rw [closedParity, dif_pos h]
  exact turnParity_eq_of_vectorField finrank_euclideanSpace_fin d.isFrame h.2.choose_spec.choose
    (fun x => det_frameMatrix_pos_of_orientation_eq d.isFrame h.2.choose_spec.choose _ x
      ((d.orientation_eq x).trans (h.2.choose_spec.choose_spec x).symm))
    _ _ (Q := fun _ => Q.toFun) (Q.contMDiff.comp contMDiff_snd) (fun _ => Q.ne_zero) _ _

/-- **One sign for all data of a closed piece**: the sign of a zero is the closed parity of the
outward field times the sign of its monopole. -/
theorem Data.zeroSign_mk_eq_closedParity_mul [CompactSpace P.carrier] (d : P.Data b)
    (Q : P.OutwardField) (hP : P.numEnds = 0)
    (p : EndSolution d.isFrame d.endField d.form d.reference) (c : Configuration d.isFrame)
    (hc : ∀ᵐ x ∂frameVolume d.frame,
      c.1 x = (p.1.2 x, fun i => frameDeriv d.frame i p.1.2 x)) :
    d.zeroSign Q (Quot.mk _ p) = (P.closedParity Q.toFun : ℤ) *
      monopoleSign d.isFrame p.1.1 c := by
  rw [d.zeroSign_mk_eq_turnParity_mul Q hP p c hc,
    d.toPreData.turnParity_eq_closedParity Q hP]

end SeibergWitten.TorsionSide.TorusManifold

end
