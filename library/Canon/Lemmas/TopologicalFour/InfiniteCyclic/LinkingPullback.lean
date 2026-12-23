/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.GaussLinking
import Canon.Lemmas.TopologicalFour.InfiniteCyclic.LinkingPolar
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The difference of two discs in polar coordinates

For two maps `f`, `g` of the disc to `ℝ⁴` the difference `f a - g b` is read on the box of polar
coordinates `(t₁, s₁, t₂, s₂)`.

## Main definitions and results

* `TopologicalFour.InfiniteCyclic.crossMatrix`: the two pairs of partial derivatives at a pair.
* `TopologicalFour.InfiniteCyclic.polarDiff`: the difference in polar coordinates.
* `TopologicalFour.InfiniteCyclic.sign_det_fderiv_polarDiff`: its local sign is that of the pair.
-/

open Real GaussLinking
open scoped ContDiff

noncomputable section

namespace TopologicalFour.InfiniteCyclic

variable {f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4)}
  {c₁ c₂ : EuclideanSpace ℝ (Fin 2)}

/-- The matrix whose columns are the partial derivatives of `f` at the first point and of `g` at
the second. -/
def crossMatrix (f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4))
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => ![fderiv ℝ f p.1 (EuclideanSpace.single 0 1),
    fderiv ℝ f p.1 (EuclideanSpace.single 1 1), fderiv ℝ g p.2 (EuclideanSpace.single 0 1),
    fderiv ℝ g p.2 (EuclideanSpace.single 1 1)] j i

/-- The two points with polar coordinates `(q 0, q 1)` and `(q 2, q 3)`. -/
def polarPair (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (q : Fin 4 → ℝ) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (discPolar c₁ (q 0) (q 1), discPolar c₂ (q 2) (q 3))

/-- The difference of the two maps in polar coordinates. -/
def polarDiff (f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4))
    (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  WithLp.ofLp (f (polarPair c₁ c₂ q).1 - g (polarPair c₁ c₂ q).2)

/-- The difference is as smooth as the maps. -/
theorem contDiff_polarDiff (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 2 (polarDiff f g c₁ c₂) := by
  have hp : ∀ (c : EuclideanSpace ℝ (Fin 2)) (i j : Fin 4),
      ContDiff ℝ 2 fun q : Fin 4 → ℝ => discPolar c (q i) (q j) := fun c i j => by
    have hi : ContDiff ℝ 2 fun q : Fin 4 → ℝ => q i := contDiff_apply ℝ ℝ i
    have hj : ContDiff ℝ 2 fun q : Fin 4 → ℝ => q j := contDiff_apply ℝ ℝ j
    have he : ContDiff ℝ 2 fun q : Fin 4 → ℝ =>
        (!₂[cos (q j), sin (q j)] : EuclideanSpace ℝ (Fin 2)) := by
      refine (contDiff_piLp 2).2 fun k => ?_
      fin_cases k
      · exact contDiff_cos.comp hj
      · exact contDiff_sin.comp hj
    exact ((contDiff_const.sub hi).smul contDiff_const).add (hi.smul he)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).toContinuousLinearMap.contDiff.comp
    ((hf.comp (hp c₁ 0 1)).sub (hg.comp (hp c₂ 2 3)))

/-- The difference is periodic in the first angle. -/
theorem polarDiff_add_single_one (q : Fin 4 → ℝ) :
    polarDiff f g c₁ c₂ (q + Pi.single 1 (2 * π)) = polarDiff f g c₁ c₂ q := by
  simp [polarDiff, polarPair, discPolar_add_two_pi]

/-- The difference is periodic in the second angle. -/
theorem polarDiff_add_single_three (q : Fin 4 → ℝ) :
    polarDiff f g c₁ c₂ (q + Pi.single 3 (2 * π)) = polarDiff f g c₁ c₂ q := by
  simp [polarDiff, polarPair, discPolar_add_two_pi]

/-- The images of the coordinate directions under the differential of the difference. -/
theorem fderiv_polarDiff (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (q : Fin 4 → ℝ) (j : Fin 4) :
    fderiv ℝ (polarDiff f g c₁ c₂) q (Pi.single j 1) = WithLp.ofLp
      (![fderiv ℝ f (polarPair c₁ c₂ q).1 (!₂[cos (q 1) - c₁ 0, sin (q 1) - c₁ 1]),
        fderiv ℝ f (polarPair c₁ c₂ q).1 (!₂[q 0 * -sin (q 1), q 0 * cos (q 1)]),
        -fderiv ℝ g (polarPair c₁ c₂ q).2 (!₂[cos (q 3) - c₂ 0, sin (q 3) - c₂ 1]),
        -fderiv ℝ g (polarPair c₁ c₂ q).2 (!₂[q 2 * -sin (q 3), q 2 * cos (q 3)])] j) := by
  have hF : DifferentiableAt ℝ (polarDiff f g c₁ c₂) q :=
    ((contDiff_polarDiff hf hg).differentiable (by norm_num)) q
  have h := hasDerivAt_comp_line hF (Pi.single j 1 : Fin 4 → ℝ)
  refine h.unique ?_
  set L : EuclideanSpace ℝ (Fin 4) →L[ℝ] Fin 4 → ℝ :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).toContinuousLinearMap
  have hl : ∀ x : ℝ, HasDerivAt (fun τ : ℝ => x + τ) 1 0 := fun x => by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add x
  have ha : HasFDerivAt f (fderiv ℝ f (polarPair c₁ c₂ q).1) (polarPair c₁ c₂ q).1 :=
    ((hf.differentiable (by norm_num)) _).hasFDerivAt
  have hb : HasFDerivAt g (fderiv ℝ g (polarPair c₁ c₂ q).2) (polarPair c₁ c₂ q).2 :=
    ((hg.differentiable (by norm_num)) _).hasFDerivAt
  fin_cases j
  · have hd : HasDerivAt (fun τ : ℝ => discPolar c₁ (q 0 + τ) (q 1))
        (!₂[cos (q 1) - c₁ 0, sin (q 1) - c₁ 1]) 0 := by
      exact ((hasDerivAt_discPolar_left c₁ (q 0 + 0) (q 1)).scomp (0 : ℝ)
        (hl (q 0))).congr_deriv (by simp)
    have := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) ha hd (by simp [polarPair])).sub_const
        (g (polarPair c₁ c₂ q).2))
    exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => by
      simp [polarDiff, polarPair, L, PiLp.coe_continuousLinearEquiv]) |>.congr_deriv
        (by simp [polarPair, L, PiLp.coe_continuousLinearEquiv])
  · have hd : HasDerivAt (fun τ : ℝ => discPolar c₁ (q 0) (q 1 + τ))
        (!₂[q 0 * -sin (q 1), q 0 * cos (q 1)]) 0 := by
      exact ((hasDerivAt_discPolar_right c₁ (q 0) (q 1 + 0)).scomp (0 : ℝ)
        (hl (q 1))).congr_deriv (by simp)
    have := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) ha hd (by simp [polarPair])).sub_const
        (g (polarPair c₁ c₂ q).2))
    exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => by
      simp [polarDiff, polarPair, L, PiLp.coe_continuousLinearEquiv]) |>.congr_deriv
        (by simp [polarPair, L, PiLp.coe_continuousLinearEquiv])
  · have hd : HasDerivAt (fun τ : ℝ => discPolar c₂ (q 2 + τ) (q 3))
        (!₂[cos (q 3) - c₂ 0, sin (q 3) - c₂ 1]) 0 := by
      exact ((hasDerivAt_discPolar_left c₂ (q 2 + 0) (q 3)).scomp (0 : ℝ)
        (hl (q 2))).congr_deriv (by simp)
    have := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hb hd (by simp [polarPair])).const_sub
        (f (polarPair c₁ c₂ q).1))
    exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => by
      simp [polarDiff, polarPair, L, PiLp.coe_continuousLinearEquiv]) |>.congr_deriv
        (by simp [polarPair, L, PiLp.coe_continuousLinearEquiv])
  · have hd : HasDerivAt (fun τ : ℝ => discPolar c₂ (q 2) (q 3 + τ))
        (!₂[q 2 * -sin (q 3), q 2 * cos (q 3)]) 0 := by
      exact ((hasDerivAt_discPolar_right c₂ (q 2) (q 3 + 0)).scomp (0 : ℝ)
        (hl (q 3))).congr_deriv (by simp)
    have := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hb hd (by simp [polarPair])).const_sub
        (f (polarPair c₁ c₂ q).1))
    exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => by
      simp [polarDiff, polarPair, L, PiLp.coe_continuousLinearEquiv]) |>.congr_deriv
        (by simp [polarPair, L, PiLp.coe_continuousLinearEquiv])

/-- A linear map of the plane in coordinates. -/
theorem clm_apply_fin_two {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : EuclideanSpace ℝ (Fin 2) →L[ℝ] F) (a b : ℝ) :
    D (!₂[a, b]) = a • D (EuclideanSpace.single 0 1) + b • D (EuclideanSpace.single 1 1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext i
  fin_cases i <;> simp

/-- The determinant in the coordinate basis. -/
theorem det_fderiv_polarDiff (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (q : Fin 4 → ℝ) :
    (fderiv ℝ (polarDiff f g c₁ c₂) q).det =
      (crossMatrix f g (polarPair c₁ c₂ q)).det *
        (((cos (q 1) - c₁ 0) * (q 0 * cos (q 1)) - (sin (q 1) - c₁ 1) * (q 0 * -sin (q 1))) *
          ((cos (q 3) - c₂ 0) * (q 2 * cos (q 3)) - (sin (q 3) - c₂ 1) * (q 2 * -sin (q 3)))) := by
  set B : Matrix (Fin 4) (Fin 4) ℝ :=
    !![cos (q 1) - c₁ 0, q 0 * -sin (q 1), 0, 0;
      sin (q 1) - c₁ 1, q 0 * cos (q 1), 0, 0;
      0, 0, -(cos (q 3) - c₂ 0), -(q 2 * -sin (q 3));
      0, 0, -(sin (q 3) - c₂ 1), -(q 2 * cos (q 3))] with hB
  have hBdet : B.det =
      ((cos (q 1) - c₁ 0) * (q 0 * cos (q 1)) - (sin (q 1) - c₁ 1) * (q 0 * -sin (q 1))) *
        ((cos (q 3) - c₂ 0) * (q 2 * cos (q 3)) - (sin (q 3) - c₂ 1) * (q 2 * -sin (q 3))) := by
    rw [hB, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]
    ring
  rw [← hBdet, ← Matrix.det_mul, ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  congr 1
  ext i j
  rw [LinearMap.toMatrix'_apply]
  simp only [ContinuousLinearMap.coe_coe, fderiv_polarDiff hf hg]
  fin_cases j <;>
    simp [crossMatrix, Matrix.mul_apply, Fin.sum_univ_four, clm_apply_fin_two, hB] <;> ring

/-- **The local sign in polar coordinates** is the sign of the pair of points. -/
theorem sign_det_fderiv_polarDiff (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (h₁ : ‖c₁‖ < 1)
    (h₂ : ‖c₂‖ < 1) {q : Fin 4 → ℝ} (h0 : 0 < q 0) (h2 : 0 < q 2) :
    SignType.sign (fderiv ℝ (polarDiff f g c₁ c₂) q).det =
      SignType.sign (crossMatrix f g (polarPair c₁ c₂ q)).det := by
  rw [det_fderiv_polarDiff hf hg, sign_mul, sign_pos (mul_pos (discPolar_jacobian_pos h₁ h0 _)
    (discPolar_jacobian_pos h₂ h2 _)), mul_one]

/-- The determinant of a `4 × 4` matrix by its last row. -/
theorem det_fin_four_last_row (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det = -(M 3 0 * det3 (M 0 1, M 1 1, M 2 1) (M 0 2, M 1 2, M 2 2) (M 0 3, M 1 3, M 2 3) -
      M 3 1 * det3 (M 0 0, M 1 0, M 2 0) (M 0 2, M 1 2, M 2 2) (M 0 3, M 1 3, M 2 3) +
      M 3 2 * det3 (M 0 0, M 1 0, M 2 0) (M 0 1, M 1 1, M 2 1) (M 0 3, M 1 3, M 2 3) -
      M 3 3 * det3 (M 0 0, M 1 0, M 2 0) (M 0 1, M 1 1, M 2 1) (M 0 2, M 1 2, M 2 2)) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, det3]
  ring

end TopologicalFour.InfiniteCyclic
