/-
The derivative of the gradient for perturbations which are a cosine on flat connections.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.CosineCircle
import Canon.Lemmas.MonopoleFloer.Reducible.FiniteZeros

/-!
# Cosines on a circle of flat connections and one-forms

At a reducible pair the derivative of the gradient takes a one-form to its exterior derivative, up
to the star operator, and to the derivative of the perturbation.  If the perturbation is the
gradient of a cosine on the circle of flat connections, the latter is a multiple of the projection
to the harmonic forms.

## Main result

* `MonopoleFloer.IsCosineAt.fieldDerivative_form`
-/

open scoped Manifold ContDiff Real
open Set Manifold Manifold.FrameHodge MeasureTheory

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a b c h : Y → Fin 3 → ℝ}
  (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include ha hb

/-- The derivative of the gradient on one-forms at a reducible pair. -/
theorem fieldDerivative_reducible_form
    (hc : ∀ y, HasDerivAt (fun s : ℝ => (q (a + s • b, 0)).1 y) (c y) 0) :
    (fieldDerivative (gradient he u q) ![((b, 0) : Field Y)] (a, 0)).1 =
      fun y k => frameCurl he (fun i z => b z i) k y + c y k := by
  have h0 (n : Fin 3 → ℝ) (k : Fin 3) : (SeibergWitten.quadratic n 0 (Pi.single k 1)).im = 0 := by
    rw [SeibergWitten.im_quadratic_eq_cliffordCLM]
    simp
  funext y
  refine HasDerivAt.deriv (hasDerivAt_pi.2 fun k => ?_)
  have h1 (s : ℝ) : (gradient he u q ((a, 0) + s • ((b, 0) : Field Y))).1 y k =
      starCurvature he u a y k + s * frameCurl he (fun i z => b z i) k y +
        (q (a + s • b, 0)).1 y k := by
    rw [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, ← starCurvature_add_smul ha hb]
    simp [gradient, h0]
  refine (HasDerivAt.congr_of_eventuallyEq ?_ (.of_forall h1))
  exact (((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _).congr_deriv (one_mul _) |>.add
    (hasDerivAt_pi.1 (hc y) k)

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

/-- **The derivative of the gradient** on one-forms for a perturbation which is a cosine. -/
theorem IsCosineAt.fieldDerivative_form (hh : IsCosineAt he q h) :
    (fieldDerivative (gradient he u q) ![((b, 0) : Field Y)] (a, 0)).1 =
      fun y k => frameCurl he (fun i z => b z i) k y +
        (-4 * π ^ 2 * Real.cos (2 * π * torusCoordinates e ![h] a 0) *
          ∫ z, ∑ i, b z i * h z i ∂frameVolume e) * h y k := by
  have hs : h ∈ harmonicForms he := hh.span_eq ▸ Submodule.mem_span_singleton_self h
  have hF (x : Fin 1 → ℝ) : fderiv ℝ (fun x : Fin 1 → ℝ => Real.cos (2 * π * x 0)) x
      (Pi.single 0 1) = -(2 * π * Real.sin (2 * π * x 0)) := by
    have h1 : HasFDerivAt (fun x : Fin 1 → ℝ => Real.cos (2 * π * x 0))
        ((-Real.sin (2 * π * x 0)) • ((2 * π) • ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin 1 => ℝ) 0)) x := ((hasFDerivAt_apply 0 x).const_mul (2 * π)).cos
    rw [h1.fderiv]
    simp
    ring
  refine fieldDerivative_reducible_form ha hb fun y => hasDerivAt_pi.2 fun k => ?_
  have h1 (s : ℝ) : (q (a + s • b, 0)).1 y k = 4 * π * Real.sin (2 * π *
      (torusCoordinates e ![h] a 0 + s * torusCoordinates e ![h] b 0)) * h y k := by
    rw [hh.eq_coordinatePerturbation (a := a + s • b)
      (ha.add ((s • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hb)),
      coordinatePerturbation, torusCoordinates_add_smul he (fun i => by
        fin_cases i
        exact ((mem_harmonicForms he).1 hs).1.continuous) ha.continuous hb.continuous]
    simp [hF]
    ring
  refine (HasDerivAt.congr_of_eventuallyEq ?_ (.of_forall h1))
  refine (((((((hasDerivAt_id (0 : ℝ)).mul_const (torusCoordinates e ![h] b 0)).const_add
    (torusCoordinates e ![h] a 0)).const_mul (2 * π)).sin).const_mul
      (4 * π)).mul_const (h y k)).congr_deriv ?_
  simp only [id, zero_mul, add_zero, one_mul, torusCoordinates, Matrix.cons_val_fin_one]
  ring

end MonopoleFloer
