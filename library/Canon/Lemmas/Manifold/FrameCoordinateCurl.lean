/-
Derivatives along a frame in linear coordinates of a chart.
-/
import Canon.Lemmas.Manifold.ChartPrimitive
import Canon.Lemmas.Manifold.FrameRadialGauge
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Derivatives in linear coordinates of a chart

In linear coordinates of a chart of a three-manifold with a frame, the derivative of a function is
the sum of its derivatives along the frame, with the coefficients of the direction, and the exterior
derivative of a one-form is given by its curl.

## Main results

* `Manifold.fderiv_coordinates`: functions.
* `Manifold.fderiv_frameCoordinateForm_sub`: one-forms.
-/

open Set Filter Topology Module
open scoped Manifold ContDiff Matrix

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] {e : Fin 3 → (x : M) → TangentSpace I x}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : M} {L : E ≃L[ℝ] F} {y : F}

/-- A vector in terms of the fields of the frame. -/
theorem sum_smul_frameCoordinateField (he : IsLocalFrameOn I E ∞ e univ)
    (hy : L.symm y ∈ (extChartAt I p).target) (X : F) :
    ∑ j, (frameCoordinateFrame p L e y).inverse X j • frameCoordinateField p L e j y = X := by
  rw [← frameCoordinateFrame_apply, (isInvertible_frameCoordinateFrame he hy).self_apply_inverse]

/-- **The derivative of a function** is the sum of the derivatives along the frame. -/
theorem fderiv_coordinates {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (he : IsLocalFrameOn I E ∞ e univ) (hy : L.symm y ∈ (extChartAt I p).target) {h : M → V}
    (hh : MDifferentiableAt I 𝓘(ℝ, V) h ((extChartAt I p).symm (L.symm y))) (X : F) :
    fderiv ℝ (fun z => h ((extChartAt I p).symm (L.symm z))) y X =
      ∑ j, (frameCoordinateFrame p L e y).inverse X j •
        frameDeriv e j h ((extChartAt I p).symm (L.symm y)) := by
  have h1 : fderiv ℝ (fun z => h ((extChartAt I p).symm (L.symm z))) y =
      (fderiv ℝ (h ∘ (extChartAt I p).symm) (L.symm y)).comp (L.symm : F →L[ℝ] E) :=
    L.symm.comp_right_fderiv (f := h ∘ (extChartAt I p).symm) (x := y)
  conv_lhs => rw [← sum_smul_frameCoordinateField he hy X, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, h1, ContinuousLinearMap.comp_apply, frameCoordinateField,
    ContinuousLinearEquiv.coe_coe, L.symm_apply_apply,
    fderiv_comp_extChartAt_symm_chartVectorField (e j) p hy hh]
  rfl

/-- **The exterior derivative of a one-form** is given by its curl. -/
theorem fderiv_frameCoordinateForm_sub [T2Space M] (he : IsLocalFrameOn I E ∞ e univ)
    {g : M → Fin 3 → ℝ} (hg : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ g)
    (hy : L.symm y ∈ (extChartAt I p).target) (X X' : F) :
    fderiv ℝ (frameCoordinateForm p L e g) y X X' - fderiv ℝ (frameCoordinateForm p L e g) y X' X =
      ∑ k, ((frameCoordinateFrame p L e y).inverse X ⨯₃
        (frameCoordinateFrame p L e y).inverse X') k *
          frameCurl he (fun l z => g z l) k ((extChartAt I p).symm (L.symm y)) := by
  set G := frameCoordinateForm p L e g
  set Ω : Set F := L.symm ⁻¹' (extChartAt I p).target
  have hΩ : IsOpen Ω := (isOpen_extChartAt_target_of_boundaryless p).preimage L.symm.continuous
  have hG : ContDiffOn ℝ ∞ G Ω := contDiffOn_frameCoordinateForm he hg fun z hz => hz
  have hGd : DifferentiableAt ℝ G y := (hG.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)
  -- the form in the chart
  set P : E → E →L[ℝ] ℝ := fun z => (G (L z)).comp (L : E →L[ℝ] F)
  have hP : ContDiffOn ℝ ∞ P (extChartAt I p).target :=
    (hG.comp L.contDiff.contDiffOn fun z hz => by simpa [Ω] using hz).clm_comp contDiffOn_const
  have hPX (z : E) (hz : z ∈ (extChartAt I p).target) (i : Fin 3) :
      P z (chartVectorField (e i) p z) = g ((extChartAt I p).symm z) i := by
    have h1 := frameCoordinateForm_apply_field (L := L) he g (y := L z) (by simpa using hz) i
    rwa [frameCoordinateField, L.symm_apply_apply] at h1
  have hPd (a c : E) : fderiv ℝ P (L.symm y) a c = fderiv ℝ G y (L a) (L c) := by
    have h1 : HasFDerivAt (G ∘ L) ((fderiv ℝ G y).comp (L : E →L[ℝ] F)) (L.symm y) :=
      HasFDerivAt.comp (g := G) (L.symm y) (by rw [L.apply_symm_apply]; exact hGd.hasFDerivAt)
        L.hasFDerivAt
    have h2 := (h1.clm_comp (hasFDerivAt_const (L : E →L[ℝ] F) (L.symm y))).fderiv
    simp only [Function.comp_def] at h2
    simp only [P]
    rw [h2]
    simp
  obtain ⟨R, hR0, hR⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isOpen_extChartAt_target_of_boundaryless p).mem_nhds hy)
  have key (i j : Fin 3) := curl_chartForm he (half_pos hR0) (half_lt_self hR0) hR hg hP hPX
    (Metric.mem_ball_self (half_pos hR0)) i j
  simp only [AveragedPoincare.curl, sub_apply, ContinuousLinearMap.flip_apply, hPd] at key
  set C := (frameCoordinateFrame p L e y).inverse
  set b := frameCoordinateField p L e
  have hexp (v w : F) :
      fderiv ℝ G y v w = ∑ i, ∑ j, C v i * (C w j * fderiv ℝ G y (b i y) (b j y)) := by
    conv_lhs => rw [← sum_smul_frameCoordinateField he hy v,
      ← sum_smul_frameCoordinateField he hy w]
    simp [C, b, map_sum, Finset.mul_sum, mul_left_comm]
    exact Finset.sum_comm
  have h01 : fderiv ℝ G y (b 0 y) (b 1 y) - fderiv ℝ G y (b 1 y) (b 0 y) = _ := key 0 1
  have h12 : fderiv ℝ G y (b 1 y) (b 2 y) - fderiv ℝ G y (b 2 y) (b 1 y) = _ := key 1 2
  have h20 : fderiv ℝ G y (b 2 y) (b 0 y) - fderiv ℝ G y (b 0 y) (b 2 y) = _ := key 2 0
  have e0 : frameCurl he (fun l z => g z l) 0 ((extChartAt I p).symm (L.symm y)) =
      fderiv ℝ G y (b 1 y) (b 2 y) - fderiv ℝ G y (b 2 y) (b 1 y) := h12.symm
  have e1 : frameCurl he (fun l z => g z l) 1 ((extChartAt I p).symm (L.symm y)) =
      fderiv ℝ G y (b 2 y) (b 0 y) - fderiv ℝ G y (b 0 y) (b 2 y) := h20.symm
  have e2 : frameCurl he (fun l z => g z l) 2 ((extChartAt I p).symm (L.symm y)) =
      fderiv ℝ G y (b 0 y) (b 1 y) - fderiv ℝ G y (b 1 y) (b 0 y) := h01.symm
  rw [hexp X, hexp X']
  simp only [Fin.sum_univ_three, cross_apply, e0, e1, e2, Matrix.cons_val]
  ring

end Manifold
