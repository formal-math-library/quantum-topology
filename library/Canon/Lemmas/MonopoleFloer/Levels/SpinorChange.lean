/-
The functional in a moving frame at a moving spinor, at a time when the spinor is harmonic.
-/
import Canon.Lemmas.MonopoleFloer.Levels.StationaryDerivative
import Canon.Lemmas.SeibergWitten.LargeField.DiracDivergence

/-!
# The functional at a moving spinor

The frame of a three-manifold and a spinor depend on the time.  At a time when the spinor is
harmonic, the derivative of the functional depends on the change of the metric only, up to a
divergence.  If the spinor is harmonic at another time for a changed connection, then the value of
the functional is the product of this change with the vector of the spinor.

## Main results

* `FurtherProofs.MonopoleKnot.frameRatio_mul_dotProduct_starCurvature`: the curvature in another
  frame.
* `FurtherProofs.MonopoleKnot.four_mul_functionalChange`: the functional at a spinor which is
  harmonic for a changed connection.
* `FurtherProofs.MonopoleKnot.hasDerivAt_functionalChange_spinor`: the derivative.
-/

open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology
open Filter Manifold MeasureTheory MonopoleFloer SeibergWitten SeibergWitten.LargeField Set

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e' : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
  {u u' : (x : Y) → TangentSpace (𝓡 3) x} {z : MonopoleFloer.Field Y}

/-- The difference of the curvatures of two connections. -/
theorem starCurvature_sub_zero (u : (x : Y) → TangentSpace (𝓡 3) x) (a : Y → Fin 3 → ℝ) (y : Y) :
    starCurvature he u a y - starCurvature he u 0 y =
      fun k => frameCurl he (fun i y => a y i) k y := by
  funext k
  simp [starCurvature, curvature, frameCurl, frameDeriv_fun_const]

/-- The product of a one-form with the curvature of a connection, in another frame. -/
theorem frameRatio_mul_dotProduct_starCurvature {a c : Y → Fin 3 → ℝ}
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (hc : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ c) {y : Y}
    (hdet : 0 < (frameMatrix he e' y).det) (η : Fin 3 → ℝ) :
    frameRatio he e' y * ((frameMatrix he e' y *ᵥ η) ⬝ᵥ
      (starCurvature he' u' (fun y => frameMatrix he e' y *ᵥ a y + c y) y -
        starCurvature he' u' 0 y)) =
      η ⬝ᵥ (starCurvature he u a y - starCurvature he u 0 y) +
        frameRatio he e' y * ((frameMatrix he e' y *ᵥ η) ⬝ᵥ
          fun k => frameCurl he' (fun i y => c y i) k y) := by
  have hB : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y => frameMatrix he e' y *ᵥ a y :=
    contMDiff_pi_space.2 fun i => .sum (t := Finset.univ) fun j _ =>
      (contMDiff_frameMatrix he he' i j).mul (contMDiff_pi_space.1 ha j)
  have h1 (k : Fin 3) := frameCurl_add_mul (he := he') hB hc 1 k y
  have h2 := frameRatio_mul_sum_frameCurl he he' ha η hdet
  simp only [one_mul] at h1
  simp only [starCurvature_sub_zero, dotProduct, Pi.add_apply, h1, ← h2,
    mul_comm ((frameMatrix he e' y *ᵥ η) _), add_mul, Finset.sum_add_distrib]
  rw [mul_add]

/-- The functional at a spinor which is harmonic in another frame, for a changed connection. -/
theorem four_mul_functionalChange (h : direction he' u' = direction he u) (hz : IsSmoothField z)
    {y : Y} (hdet : 0 < (frameMatrix he e' y).det) {c : Fin 3 → ℝ}
    (hD : dirac he' u' y (frameMatrix he e' y *ᵥ z.1 y + c) (z.2 y)
      (fun i => frameDeriv e' i z.2 y) = 0) :
    4 * functionalChange he he' u 0 z y =
      frameRatio he e' y * (spinorVector (direction he u y) (z.2 y) ⬝ᵥ c) := by
  have h1 := frameRatio_mul_functionalDensity he he' h hz hdet (b := 0)
  have h2 := FlowAsymptotics.frameRatio_mul_functionalDensity_mulVec he he' h hz.1 hdet
  have h3 : functionalDensity he' u' (fun y => frameMatrix he e' y *ᵥ z.1 y, z.2) y =
      1 / 2 * ⟪z.2 y, diracOperator he' u' (fun y => frameMatrix he e' y *ᵥ z.1 y) z.2 y⟫ +
        functionalDensity he' u' (fun y => frameMatrix he e' y *ᵥ z.1 y, 0) y := by
    simp [functionalDensity]
  have h4 := dirac_add_form (he := he') (u := u') (y := y) (frameMatrix he e' y *ᵥ z.1 y) c (z.2 y)
    fun i => frameDeriv e' i z.2 y
  rw [hD] at h4
  have h5 : diracOperator he' u' (fun y => frameMatrix he e' y *ᵥ z.1 y) z.2 y =
      -(1 / 2 : ℝ) • (imQ c * z.2 y * imQ (direction he' u' y)) := by
    rw [neg_smul]
    change -dirac he' u' y (frameMatrix he e' y *ᵥ z.1 y) (z.2 y) _ = _
    rw [← sub_eq_zero.1 h4.symm]
  have h6 : ⟪z.2 y, imQ c * z.2 y * imQ (direction he' u' y)⟫ =
      -(spinorVector (direction he u y) (z.2 y) ⬝ᵥ c) := by
    rw [← neg_eq_iff_eq_neg, mul_assoc, ← LargeField.inner_imQ_mul, h]
    exact (sum_spinorVector_mul_eq _ _ _).symm
  rw [h3, h5, real_inner_smul_right, h6, mul_add, mul_add, h2] at h1
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, add_zero] at h1
  linarith

/-- The functional in the same frame. -/
theorem functionalChange_self (y : Y) : functionalChange he he u 0 z y =
    -(1 / 2) * ⟪z.2 y, dirac he u y (z.1 y) (z.2 y) fun i => frameDeriv e i z.2 y⟫ := by
  simp [functionalChange, frameRatio, frameMatrix_self, Matrix.one_apply, dirac, inner_sum,
    SeibergWitten.clifford]

variable {f : ℝ → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (hf : ∀ s, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (f s) univ) {t : ℝ}
  (hA : ∀ i j, IsSmoothFunctionFamily fun s y => frameMatrix (hf t) (f s) y i j)
  (hdet : ∀ s y, 0 < (frameMatrix (hf t) (f s) y).det)
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (hf t) u))
  (hn : ∀ y, direction (hf t) u y ⬝ᵥ direction (hf t) u y = 1) {a : Y → Fin 3 → ℝ}
  (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) {ψ : ℝ → Y → ℍ[ℝ]} (hψ : IsSmoothFunctionFamily ψ)

include hA hdet hu hn ha hψ in
/-- The derivative of the functional in a moving frame at a moving spinor, at a time when the spinor
is harmonic. -/
theorem hasDerivAt_functionalChange_spinor {y : Y}
    (hD : dirac (hf t) u y (a y) (ψ t y) (fun i => frameDeriv (f t) i (ψ t) y) = 0)
    {X : Fin 3 → Y → ℝ} (hX : ∀ᶠ z in 𝓝 y, ∀ k, X k z = 1 / 8 * (frameTurn hf t k z * ‖ψ t z‖ ^ 2) -
      1 / 2 * ⟪ψ t z, imQ (Pi.single k 1) * deriv (fun s => ψ s z) t⟫) :
    HasDerivAt (fun s => functionalChange (hf t) (hf s) u 0 (a, ψ s) y)
      (-(1 / 2) * (∑ j, ∑ k, (frameSpeed hf t j k y + frameSpeed hf t k j y) / 2 *
        ⟪ψ t y, imQ (Pi.single k 1) * spinorDeriv (hf t) u y (a y) (ψ t y)
          (fun i => frameDeriv (f t) i (ψ t) y) j⟫) +
        ∑ k, (frameDeriv (f t) k (X k) y + frameDivergence (hf t) k y * X k y)) t := by
  have h0 : IsSmoothFunctionFamily (0 : ℝ → Y → Fin 3 → ℝ) := contMDiff_const
  have h1 := hasDerivAt_functionalChange hf hA hdet hu hn (m := 0) (b := 0) h0
    (fun s k y => by simp [frameCurl, frameDeriv_fun_const]) (x := (a, ψ t)) ⟨ha, hψ.contMDiff t⟩
      (.inl (neg_eq_zero.2 hD))
  have h2 : HasDerivAt (fun s => functionalChange (hf t) (hf t) u 0 (a, ψ s) y)
      (-(1 / 2) * ⟪ψ t y, dirac (hf t) u y (a y) (deriv (fun s => ψ s y) t)
        fun i => frameDeriv (f t) i (fun y => deriv (fun s => ψ s y) t) y⟫) t := by
    simp only [functionalChange_self]
    refine (((hψ.differentiableAt y t).hasDerivAt.inner ℝ (hasDerivAt_dirac (he := hf t) (u := u)
      (a y) hψ t y)).const_mul _).congr_deriv ?_
    rw [hD, inner_zero_right, add_zero]
  refine (hasDerivAt_functionalChange_of_isSmoothFamily (hf t) hf hdet hA (b := 0) h0 hu
    (z := fun s => (a, ψ s)) ⟨isSmoothFunctionFamily_const ha, hψ⟩ h1 h2).congr_deriv ?_
  have h3 (k : Fin 3) : MDifferentiableAt (𝓡 3) 𝓘(ℝ)
      (fun y => frameTurn hf t k y * ‖ψ t y‖ ^ 2) y :=
    ((contMDiff_frameTurn hA k).mul
      ((contDiff_norm_sq ℝ).comp_contMDiff (hψ.contMDiff t))).mdifferentiableAt (by simp)
  have h4 (k : Fin 3) : MDifferentiableAt (𝓡 3) 𝓘(ℝ)
      (fun y => ⟪ψ t y, imQ (Pi.single k 1) * deriv (fun s => ψ s y) t⟫) y :=
    (contMDiff_bilin (innerSL ℝ) (hψ.contMDiff t) (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      contMDiff_const (hψ.deriv.contMDiff t))).mdifferentiableAt (by simp)
  have h5 (k : Fin 3) : frameDeriv (f t) k (X k) y =
      1 / 8 * frameDeriv (f t) k (fun y => frameTurn hf t k y * ‖ψ t y‖ ^ 2) y + -(1 / 2) *
        frameDeriv (f t) k
          (fun y => ⟪ψ t y, imQ (Pi.single k 1) * deriv (fun s => ψ s y) t⟫) y := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← frameDeriv_const_smul k _ (h3 k),
      ← frameDeriv_const_smul k _ (h4 k), ← frameDeriv_fun_add _ k ((h3 k).const_smul (1 / 8 : ℝ))
        ((h4 k).const_smul (-(1 / 2) : ℝ))]
    refine frameDeriv_eq_of_eventuallyEq (hX.mono fun z hz => (hz k).trans ?_) k
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have h6 := sum_frameDeriv_inner_add (he := hf t) hu hn a (hψ.contMDiff t) (hψ.deriv.contMDiff t) y
  rw [hD, inner_zero_left, sub_zero] at h6
  rw [← h6]
  have h7 (k : Fin 3) : frameCurl (hf t)
      (fun k y => deriv (fun s => (0 : ℝ → Y → Fin 3 → ℝ) s y k) t) k y = 0 := by
    simp [frameCurl, frameDeriv_fun_const]
  simp only [h5, h7, hX.self_of_nhds, mul_zero, Finset.sum_const_zero, Fin.sum_univ_three]
  ring

end FurtherProofs.MonopoleKnot
