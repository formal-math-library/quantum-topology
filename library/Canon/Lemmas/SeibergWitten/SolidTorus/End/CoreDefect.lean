/-
The core field of the solid torus has no turn defect.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.FrameScale
import Canon.Lemmas.SeibergWitten.SolidTorus.End.Piece
import Canon.Lemmas.SeibergWitten.TurnDefect.Covariance

/-!
# The core field has no defect

In the frame of the twisted solid torus the core field is the first field and the part of order
zero of the operator on forms and functions commutes with its turn, so the defect of the core
field vanishes.  The defect moves with rotations of the frame, descends along the cover and is
multiplied by the factor of a scaled frame, so it vanishes in the end frame, on a manifold
covered by the solid torus and in all scaled frames.

## Main results

* `SeibergWitten.turnDefect_scaledFrame`: the defect in a scaled frame.
* `SeibergWitten.SolidTorus.turnDefect_torusFrame_single`: no defect in the frame of the torus.
* `SeibergWitten.SolidTorus.IsSolidTorusCover.turnDefect_pieceField`: no defect on the piece.
-/

open scoped Manifold ContDiff Topology Matrix Quaternion
open Set Quaternion Manifold

noncomputable section

namespace SeibergWitten

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {c : ℝ} {he : IsLocalFrameOn I E ∞ e univ}
  {he' : IsLocalFrameOn I E ∞ (Cylinder.scaledFrame c e) univ}

/-- **The defect in a scaled frame** is the defect times the factor. -/
theorem turnDefect_scaledFrame (hc : c ≠ 0) (q : M → Fin 3 → ℝ) (x : M) :
    turnDefect he' q x = c • turnDefect he q x := by
  have hB : ∀ w, formBase he' x w = c • formBase he x w := fun w => by
    simp only [formBase_apply, Cylinder.frameDivergence_scaledFrame (he := he) hc,
      Cylinder.structureFunction_scaledFrame (he := he) hc, Prod.smul_mk, smul_zero, smul_eq_mul,
      Finset.mul_sum, mul_assoc, mul_neg]
    refine Prod.ext rfl (Prod.ext (funext fun k => ?_) rfl)
    simp [Finset.mul_sum]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [turnDefect_apply, hB, Cylinder.frameDeriv_scaledFrame, map_smul,
    _root_.smul_apply, ← Finset.smul_sum, ← smul_add]
  exact smul_comm _ c _

namespace SolidTorus

variable {q : ℝ → ℝ} {s : ℝ} (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ)
include hqs hq

/-- **No defect of the first field** in the frame of the solid torus. -/
theorem turnDefect_torusFrame_single (y : Fin 3 → ℝ) :
    turnDefect (isLocalFrameOn_torusFrame (s := s) hqs hq) (fun _ => Pi.single 0 1) y = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hd : ∀ i, frameDeriv (torusFrame q s) i (fun _ : Fin 3 → ℝ => (Pi.single 0 1 : Fin 3 → ℝ))
      y = 0 := fun i => by simp [frameDeriv_torusFrame]
  have e01 : (0 : Fin 3) + 1 = 1 := rfl
  have e02 : (0 : Fin 3) + 2 = 2 := rfl
  have e11 : (1 : Fin 3) + 1 = 2 := rfl
  have e12 : (1 : Fin 3) + 2 = 0 := rfl
  have e21 : (2 : Fin 3) + 1 = 0 := rfl
  have e22 : (2 : Fin 3) + 2 = 1 := rfl
  have hB : formTurn (Pi.single 0 1) (formBase (isLocalFrameOn_torusFrame (s := s) hqs hq) y
      (formTurn (Pi.single 0 1) v)) +
        formBase (isLocalFrameOn_torusFrame (s := s) hqs hq) y v = 0 := by
    simp only [formBase_apply, frameDivergence, structureFunction_torusFrame hqs hq,
      Fin.sum_univ_three]
    refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
    · simp [formTurn_apply]
    · fin_cases k <;>
        simp [formTurn_apply, cross_apply, Matrix.vecHead, Matrix.vecTail, dotProduct,
          Fin.sum_univ_three, e01, e02, e11, e12, e21, e22]
      ring
    · simp [formTurn_apply, cross_apply, Matrix.vecHead, Matrix.vecTail, dotProduct,
        Fin.sum_univ_three, e01, e02, e11, e12, e21, e22]
  rw [turnDefect_apply, _root_.zero_apply, add_assoc, hB]
  simp [hd]

/-- No defect of the core field in the end frame. -/
theorem turnDefect_endFrame (y : Fin 3 → ℝ) :
    turnDefect (isLocalFrameOn_endFrame (s := s) hqs hq)
      (direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0)) y = 0 := by
  set ht := isLocalFrameOn_torusFrame (s := s) hqs hq
  set A := frameMatrix ht (endFrame q s) with hAdef
  have hA : ∀ z, A z * (A z)ᵀ = 1 := (endFrameMatrix_isRotation hqs hq).1
  have hfun : direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) =
      fun z => A z *ᵥ (Pi.single 0 1 : Fin 3 → ℝ) := funext fun z => funext fun k => by
    rw [direction_endFrame_eq hqs hq, hAdef, frameMatrix_endFrame hqs hq]
    simp
  refine ContinuousLinearMap.ext fun v => ?_
  have h := turnDefect_tripleRotation ht (isLocalFrameOn_endFrame (s := s) hqs hq) hA
    (endFrameMatrix_isRotation hqs hq).2 (q := fun _ => Pi.single 0 1) contMDiff_const (x := y)
    (by simp) (tripleRotation (A y)ᵀ v)
  rw [turnDefect_torusFrame_single hqs hq, _root_.zero_apply, map_zero] at h
  rw [hfun, _root_.zero_apply]
  refine Eq.trans (congrArg _ ?_) h
  obtain ⟨φ, b, g⟩ := v
  simp only [tripleRotation_apply, rotTriple]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show φ = rotQ (A y) (rotQ (A y)ᵀ φ)
    refine ext_re_imVec (by simp [rotQ_re]) ?_
    rw [imVec_rotQ, imVec_rotQ, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
  · show b = A y *ᵥ ((A y)ᵀ *ᵥ b)
    rw [Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ℓ : ℝ} {Φ : (Fin 3 → ℝ) → M} {he : IsLocalFrameOn I E ∞ (pieceFrame I Φ q s) univ}

/-- **No defect of the core field on the piece.** -/
theorem IsSolidTorusCover.turnDefect_pieceField (hΦ : IsSolidTorusCover I ℓ Φ) (x : M) :
    turnDefect he (direction he (pieceField I Φ q s)) x = 0 := by
  obtain ⟨y, rfl⟩ := hΦ.surjective x
  have hs := hΦ.pieceField_isSmooth (s := s) hqs hq
  have hn := contMDiff_direction he (pieceField I Φ q s) hs.1 hs.2
  have hd : ∀ i, frameDeriv (pieceFrame I Φ q s) i (direction he (pieceField I Φ q s)) (Φ y) =
      frameDeriv (endFrame q s) i
        (direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0)) y := fun i =>
    (hΦ.frameDeriv_comp periodic_endFrame (hn.mdifferentiableAt (by simp)) i).symm.trans
      (congrArg (frameDeriv (endFrame q s) i · y)
        (funext (hΦ.direction_pieceField hqs hq (he := he))))
  have hB : ∀ w, formBase he (Φ y) w =
      formBase (isLocalFrameOn_endFrame (s := s) hqs hq) y w := fun w => by
    have hS := hΦ.structureFunction_cover periodic_endFrame
      (hXf := isLocalFrameOn_endFrame (s := s) hqs hq) (he := he) y
    have hV := hΦ.frameDivergence_cover periodic_endFrame
      (hXf := isLocalFrameOn_endFrame (s := s) hqs hq) (he := he) y
    rw [formBase_apply, formBase_apply]
    refine Prod.ext rfl (Prod.ext (funext fun k => ?_) ?_)
    · exact Finset.sum_congr (s₁ := Finset.univ) rfl fun m _ =>
        congrArg (fun t : ℝ => t * w.2.1 m) (hS (k + 1) (k + 2) m)
    · exact congrArg Neg.neg (Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
        congrArg (fun t : ℝ => t * w.2.1 i) (hV i))
  rw [← turnDefect_endFrame hqs hq (s := s) y]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [turnDefect_apply, hd, hB, hΦ.direction_pieceField hqs hq (he := he)]

end SolidTorus

end SeibergWitten

end
