/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.SLn.Classical.VerticalWebs
import Canon.Lemmas.Teichmuller.AnnulusKnot
import Canon.Surface.IdealTriangulation.Smooth
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation

/-!
# The core of the annulus of two triangles, for the `SLₙ` trace

The core loop of the annulus made of two ideal triangles is generically immersed, it is tight
with a left turn in the first face and a right turn in the second, and there is a vertically
framed knot over it.  For `n = 2` the trace of its monodromy is not constant in the coordinates.

## Main results

* `Teichmuller.isGenericLoop_annulusCore`, `Teichmuller.isTightLoop_annulusCore`.
* `Teichmuller.exists_isVerticalKnot_annulusCore`.
* `Teichmuller.exists_trace_monodromy_annulusCore_ne`.
-/

open scoped Manifold ContDiff
open Set Surface Surface.IdealRealization Skein

noncomputable section

namespace Teichmuller

/-- The annulus of two triangles is smoothly triangulated. -/
theorem isSmooth_annulusTriangulation :
    annulusTriangulation.IsSmooth (𝓡∂ 2) IdealRealization.orientation :=
  ⟨finrank_euclideanSpace_fin, fun f =>
    ⟨IdealRealization.planeFace annulusSide f,
      fun _ hp => IdealRealization.planeFace_of_mem f hp,
      IdealRealization.contMDiffOn_planeFace f,
      fun _ hp => IdealRealization.exists_basis_mfderivWithin_planeFace f hp⟩⟩

/-- The core loop of the annulus as a closed curve. -/
def annulusCore : C(AddCircle (1 : ℝ), IdealRealization annulusSide) :=
  ⟨periodic_annulusLoop.lift, continuous_quot_lift _ continuous_annulusLoop⟩

/-- The closed curve at a time is the loop at that time. -/
@[simp] theorem annulusCore_coe (t : ℝ) :
    annulusCore (t : AddCircle (1 : ℝ)) = annulusLoop t :=
  periodic_annulusLoop.lift_coe t

/-- The core closed curve is injective. -/
theorem annulusCore_injective : Function.Injective annulusCore := by
  intro a b h
  induction a using QuotientAddGroup.induction_on with | H s => ?_
  induction b using QuotientAddGroup.induction_on with | H t => ?_
  rw [annulusCore_coe, annulusCore_coe] at h
  obtain ⟨k, rfl⟩ := exists_int_of_annulusLoop_eq h
  refine (QuotientAddGroup.eq_iff_sub_mem.2 ?_)
  exact ⟨-k, by simp⟩

/-- The core curve is generically immersed. -/
theorem isGenericLoop_annulusCore : IsGenericLoop (𝓡∂ 2) annulusCore := by
  have he : (fun s : ℝ => annulusCore (s : AddCircle (1 : ℝ))) = annulusLoop :=
    funext annulusCore_coe
  refine ⟨he ▸ contMDiff_annulusLoop, fun t h0 => ?_,
    fun a b c hab _ => Or.inl (annulusCore_injective hab),
    fun s t hne hst => absurd (annulusCore_injective hst) hne⟩
  refine mfderiv_annulusLoop_ne_zero t (ContinuousLinearMap.ext_ring ?_)
  rw [loopVelocity, he] at h0
  exact h0

/-- A vertically framed knot over the core curve. -/
theorem exists_isVerticalKnot_annulusCore (n : ℕ) :
    ∃ W : FramedWeb (𝓡∂ 2) (IdealRealization annulusSide) n, W.IsVerticalKnot annulusCore := by
  have hp := isWebParam_verticalCurve (n := n) (h := fun _ => 0) contMDiff_annulusLoop
    contDiff_const periodic_annulusLoop (fun _ => rfl) mfderiv_annulusLoop_ne_zero
    isInteriorPoint_annulusLoop (fun _ _ h _ => exists_int_of_annulusLoop_eq h)
  obtain ⟨W, hf, hv, hs⟩ := exists_framedWeb_verticalCurve hp
  exact ⟨W, FramedWeb.isVerticalKnot_of_verticalCurve (fun t => (annulusCore_coe t).symm)
    hp hf hv hs⟩

/-- The pieces of the core loop in the triangle. -/
def annulusPiece (i : ℕ) (t : ℝ) : idealTriangle :=
  if i = 0 then
    ⟨![1 / 2 - max 0 (min (1 / 2) t), max 0 (min (1 / 2) t), 1 / 2],
      annulusLoop_mem_zero (le_max_left _ _) (max_le (by norm_num) (min_le_left _ _))⟩
  else
    ⟨![1 / 2, max (1 / 2) (min 1 t) - 1 / 2, 1 - max (1 / 2) (min 1 t)],
      annulusLoop_mem_one (le_max_left _ _) (max_le (by norm_num) (min_le_left _ _))⟩

/-- The core curve is tight: a left turn in the first face, then a right turn in the second. -/
theorem isTightLoop_annulusCore :
    annulusTriangulation.IsTightLoop annulusCore [(0, 2, true), (1, 2, false)] := by
  refine ⟨List.cons_ne_nil _ _, fun i => (i : ℝ) / 2, annulusPiece, by norm_num,
    fun i hi => ?_⟩
  rcases i with _ | _ | i
  · refine ⟨by norm_num, (Continuous.continuousOn ?_), ?_, ?_, ?_, ?_, ?_, ?_, by simp [exitSide]⟩
    · unfold annulusPiece
      simp only [↓reduceIte]
      fun_prop
    · intro r hr r' hr' h
      norm_num at hr hr'
      have := congrArg (fun p : idealTriangle => (p : Fin 3 → ℝ) 1) h
      simp [annulusPiece] at this
      rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_right (by linarith),
        max_eq_right (by linarith)] at this
      linarith
    · intro r hr k
      norm_num at hr
      fin_cases k <;> simp [annulusPiece] <;>
        linarith
    · norm_num [annulusPiece]
      rfl
    · norm_num [annulusPiece, exitSide]
      rfl
    · intro r hr
      norm_num at hr
      rw [annulusCore_coe, annulusLoop_of_le 0 (by simpa using hr.1) (by simpa using hr.2),
        mkOfPlane_of_mem 0 (by simpa using annulusLoop_mem_zero hr.1 hr.2)]
      simp only [annulusPiece, ↓reduceIte, Int.cast_zero, sub_zero, min_eq_right hr.2,
        max_eq_right hr.1]
      rfl
    · rfl
  · refine ⟨by norm_num, (Continuous.continuousOn ?_), ?_, ?_, ?_, ?_, ?_, ?_, by simp [exitSide]⟩
    · unfold annulusPiece
      simp only [Nat.reduceAdd, Nat.one_ne_zero, ↓reduceIte]
      fun_prop
    · intro r hr r' hr' h
      norm_num at hr hr'
      have := congrArg (fun p : idealTriangle => (p : Fin 3 → ℝ) 1) h
      simp [annulusPiece] at this
      rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_right (by linarith),
        max_eq_right (by linarith)] at this
      linarith
    · intro r hr k
      norm_num at hr
      fin_cases k <;> simp [annulusPiece] <;>
        first | linarith | (constructor <;> linarith)
    · norm_num [annulusPiece]
      rfl
    · norm_num [annulusPiece, exitSide]
      rfl
    · intro r hr
      norm_num at hr
      rw [annulusCore_coe, annulusLoop_of_ge 0 (by simpa using hr.1) (by simpa using hr.2),
        mkOfPlane_of_mem 1 (by simpa using annulusLoop_mem_one hr.1 hr.2)]
      simp only [annulusPiece, Nat.reduceAdd, Nat.one_ne_zero, ↓reduceIte, Int.cast_zero,
        sub_zero, min_eq_right hr.2, max_eq_right hr.1]
      rfl
    · rfl
  · simp at hi

/-- For `n = 2` the trace of the monodromy of the core is not constant in the coordinates. -/
theorem exists_trace_monodromy_annulusCore_ne :
    ∃ x y : annulusTriangulation.smallVertices 2 → ℂˣ,
      (annulusTriangulation.monodromy 2 x [(0, 2, some true, 0), (1, 2, some false, 0)]).trace ≠
        (annulusTriangulation.monodromy 2 y [(0, 2, some true, 0), (1, 2, some false, 0)]).trace := by
  refine ⟨fun _ => 1, fun _ => Units.mk0 2 two_ne_zero, ?_⟩
  simp [IdealTriangulation.monodromy, IdealTriangulation.crossingMatrix,
    IdealTriangulation.turnMatrix, IdealTriangulation.passageMatrix, IdealTriangulation.coordinateAt, IdealTriangulation.edgeSnake,
    IdealTriangulation.leftSnake, IdealTriangulation.rightSnake, List.range_succ,
    Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Fin.forall_fin_succ]
  norm_num

end Teichmuller
