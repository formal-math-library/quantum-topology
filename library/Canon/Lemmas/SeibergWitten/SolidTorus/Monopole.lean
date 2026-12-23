/-
Monopoles on the twisted solid torus with a cylindrical end.
-/
import Canon.Lemmas.SeibergWitten.SolidTorus.Calculus
import Canon.Lemmas.SeibergWitten.SolidTorus.Laplacian

/-!
# Monopoles on the twisted solid torus

A monopole is given on three-space, periodic along the core, with `|β|² → 0` and `|α|² → 4 r` at
infinity of the disc.  If `r / 2 + K` is positive then `β = 0` by the maximum principle, so the
covariant derivative of `α` along `e 0` vanishes and `α` is holomorphic transversally.

## Main definitions

* `SeibergWitten.SolidTorus.IsTorusMonopole`: monopoles.

## Main results

* `SeibergWitten.SolidTorus.IsTorusMonopole.betaSq_eq_zero`: `β = 0`.
* `SeibergWitten.SolidTorus.IsTorusMonopole.alpha_equations`: the equations left on `α`.
* `SeibergWitten.SolidTorus.IsTorusMonopole.laplacians`: the equation for `|α|²`.
-/

open scoped Manifold ContDiff Quaternion
open Set Quaternion Manifold Filter Topology

noncomputable section

namespace SeibergWitten.SolidTorus

variable {q : ℝ → ℝ} {s ℓ r : ℝ} {hqs : ContDiff ℝ ∞ q} {hq : ∀ σ, 0 ≤ σ → 0 < q σ}
  {η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ}
  {ψ : (Fin 3 → ℝ) → ℍ[ℝ]} {a : (Fin 3 → ℝ) → Fin 3 → ℝ}

/-- A monopole on the solid torus for the perturbation `r + K` on the plane of `e 1`, `e 2`,
tending to the constant solution at the end. -/
structure IsTorusMonopole (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ) (s ℓ r : ℝ)
    (η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ)
    (ψ : (Fin 3 → ℝ) → ℍ[ℝ]) (a : (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop where
  contDiff_spinor : ContDiff ℝ 2 ψ
  contDiff_gauge : ContDiff ℝ 1 a
  period_pos : 0 < ℓ
  periodic_spinor : ∀ y, ψ (y + Pi.single 0 ℓ) = ψ y
  periodic_gauge : ∀ y, a (y + Pi.single 0 ℓ) = a y
  perturbation : ∀ y k, η y ![torusFrame q s (k + 1) y, torusFrame q s (k + 2) y] =
    (r + gaussCurvature q (coreDistSq y)) * (Pi.single 0 1 : Fin 3 → ℝ) k
  equation : ∀ y, seibergWittenAt (isLocalFrameOn_torusFrame (s := s) hqs hq) (torusFrame q s 0) η y
    ((ψ y, a y), fun i => (frameD q s i ψ y, frameD q s i a y)) = 0
  beta_end : ∀ ε > 0, ∃ T, ∀ y, T ≤ coreDistSq y → Cylinder.betaSq (ψ y) ≤ ε
  alpha_end : ∀ ε > 0, ∃ T, ∀ y, T ≤ coreDistSq y → |Cylinder.alphaSq (ψ y) - 4 * r| ≤ ε

/-- The two derivatives of a sum of two squares. -/
theorem frameD_sq_add_sq (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ)
    {ψ : (Fin 3 → ℝ) → ℍ[ℝ]}
    (hψ : ContDiff ℝ 2 ψ) (P Q : ℍ[ℝ] →L[ℝ] ℝ) (y : Fin 3 → ℝ) (k : Fin 3) :
    frameD q s k (fun z => P (ψ z) ^ 2 + Q (ψ z) ^ 2) y =
        2 * (P (ψ y) * P (frameD q s k ψ y) + Q (ψ y) * Q (frameD q s k ψ y)) ∧
      frameD q s k (frameD q s k fun z => P (ψ z) ^ 2 + Q (ψ z) ^ 2) y =
        2 * (P (frameD q s k ψ y) ^ 2 + Q (frameD q s k ψ y) ^ 2 +
          P (ψ y) * P (frameD q s k (frameD q s k ψ) y) +
          Q (ψ y) * Q (frameD q s k (frameD q s k ψ) y)) := by
  have hd : ∀ (R : ℍ[ℝ] →L[ℝ] ℝ) z, HasFDerivAt (fun z => R (ψ z)) (R ∘L fderiv ℝ ψ z) z :=
    fun R z => R.hasFDerivAt.comp z (hψ.differentiable (by norm_num) z).hasFDerivAt
  have h1 : ∀ z, frameD q s k (fun z => P (ψ z) ^ 2 + Q (ψ z) ^ 2) z =
      2 * (P (ψ z) * P (frameD q s k ψ z) + Q (ψ z) * Q (frameD q s k ψ z)) := fun z => by
    show fderiv ℝ (fun z => P (ψ z) ^ 2 + Q (ψ z) ^ 2) z _ = _
    have h2 : HasFDerivAt (fun z => P (ψ z) ^ 2 + Q (ψ z) ^ 2) _ z :=
      ((hd P z).pow 2).add ((hd Q z).pow 2)
    rw [h2.fderiv]
    simp [frameD]
    ring
  refine ⟨h1 y, ?_⟩
  have hd' : ∀ (R : ℍ[ℝ] →L[ℝ] ℝ), HasFDerivAt (fun z => R (frameD q s k ψ z))
      (R ∘L fderiv ℝ (frameD q s k ψ) y) y := fun R =>
    R.hasFDerivAt.comp y (differentiable_frameD hqs hq hψ k y).hasFDerivAt
  show fderiv ℝ (frameD q s k fun z => P (ψ z) ^ 2 + Q (ψ z) ^ 2) y _ = _
  have h2 : HasFDerivAt (fun z =>
      2 * (P (ψ z) * P (frameD q s k ψ z) + Q (ψ z) * Q (frameD q s k ψ z))) _ y :=
    (((hd P y).mul (hd' P)).add ((hd Q y).mul (hd' Q))).const_mul 2
  rw [show (frameD q s k fun z => P (ψ z) ^ 2 + Q (ψ z) ^ 2) = _ from funext h1, h2.fderiv]
  simp [frameD]
  ring

/-- The four coordinates as continuous linear maps. -/
def coordCLM (i : Fin 4) : ℍ[ℝ] →L[ℝ] ℝ :=
  ![LinearMap.toContinuousLinearMap (QuaternionAlgebra.reₗ (-1) 0 (-1)),
    LinearMap.toContinuousLinearMap (QuaternionAlgebra.imIₗ (-1) 0 (-1)),
    LinearMap.toContinuousLinearMap (QuaternionAlgebra.imJₗ (-1) 0 (-1)),
    LinearMap.toContinuousLinearMap (QuaternionAlgebra.imKₗ (-1) 0 (-1))] i

@[simp] theorem coordCLM_zero (p : ℍ[ℝ]) : coordCLM 0 p = p.re := rfl

@[simp] theorem coordCLM_one (p : ℍ[ℝ]) : coordCLM 1 p = p.imI := rfl

@[simp] theorem coordCLM_two (p : ℍ[ℝ]) : coordCLM 2 p = p.imJ := rfl

@[simp] theorem coordCLM_three (p : ℍ[ℝ]) : coordCLM 3 p = p.imK := rfl

variable (h : IsTorusMonopole hqs hq s ℓ r η ψ a)
include h

namespace IsTorusMonopole

/-- The equations in coordinates. -/
theorem pointwise (y : Fin 3 → ℝ) :
    diracSum (fun i => torusCovDeriv (a y i) (spinScalar q s y i) (ψ y) (frameD q s i ψ y)) = 0 ∧
      frameD q s 1 a y 2 - frameD q s 2 a y 1 + scaleDeriv q 2 y * a y 1 -
          scaleDeriv q 1 y * a y 2 =
        ((ψ y).re ^ 2 + (ψ y).imI ^ 2 - (ψ y).imJ ^ 2 - (ψ y).imK ^ 2) / 4 -
          (r + gaussCurvature q (coreDistSq y)) ∧
      frameD q s 2 a y 0 - frameD q s 0 a y 2 - s * a y 1 =
        ((ψ y).imI * (ψ y).imJ + (ψ y).re * (ψ y).imK) / 2 ∧
      frameD q s 0 a y 1 - frameD q s 1 a y 0 - s * a y 2 =
        ((ψ y).imI * (ψ y).imK - (ψ y).re * (ψ y).imJ) / 2 :=
  (seibergWittenAt_torus_eq_zero_iff hqs hq y (h.perturbation y) (ψ y) (a y)
    (fun i => frameD q s i ψ y) fun i => frameD q s i a y).1 (h.equation y)

/-- The two Laplacians. -/
theorem laplacians (y : Fin 3 → ℝ) :
    ∑ k, ((frameD q s k ψ y).imJ ^ 2 + (frameD q s k ψ y).imK ^ 2 +
        (ψ y).imJ * (frameD q s k (frameD q s k ψ) y).imJ +
        (ψ y).imK * (frameD q s k (frameD q s k ψ) y).imK) =
      ∑ k, Cylinder.betaSq (torusCovDeriv (a y k) (spinScalar q s y k) (ψ y) (frameD q s k ψ y)) +
        (((ψ y).re ^ 2 + (ψ y).imI ^ 2 + (ψ y).imJ ^ 2 + (ψ y).imK ^ 2) / 8 + r / 2 +
          gaussCurvature q (coreDistSq y)) * Cylinder.betaSq (ψ y) +
        scaleDeriv q 1 y * ((ψ y).imJ * (frameD q s 1 ψ y).imJ +
          (ψ y).imK * (frameD q s 1 ψ y).imK) +
        scaleDeriv q 2 y * ((ψ y).imJ * (frameD q s 2 ψ y).imJ +
          (ψ y).imK * (frameD q s 2 ψ y).imK) ∧
    ∑ k, ((frameD q s k ψ y).re ^ 2 + (frameD q s k ψ y).imI ^ 2 +
        (ψ y).re * (frameD q s k (frameD q s k ψ) y).re +
        (ψ y).imI * (frameD q s k (frameD q s k ψ) y).imI) =
      ∑ k, Cylinder.alphaSq (torusCovDeriv (a y k) (spinScalar q s y k) (ψ y) (frameD q s k ψ y)) +
        (((ψ y).re ^ 2 + (ψ y).imI ^ 2 + (ψ y).imJ ^ 2 + (ψ y).imK ^ 2) / 8 - r / 2) *
          Cylinder.alphaSq (ψ y) +
        scaleDeriv q 1 y * ((ψ y).re * (frameD q s 1 ψ y).re +
          (ψ y).imI * (frameD q s 1 ψ y).imI) +
        scaleDeriv q 2 y * ((ψ y).re * (frameD q s 2 ψ y).re +
          (ψ y).imI * (frameD q s 2 ψ y).imI) := by
  have hψ := h.contDiff_spinor
  obtain ⟨hd, f0, f1, f2⟩ := h.pointwise y
  obtain ⟨c01, c20, c12⟩ := deriv_frameField_comm (s := s) hqs hq hψ y
  obtain ⟨G01, G02, GK⟩ := fderiv_scaleDeriv_frameField (s := s) hqs hq y
  refine torus_laplacians (b := fun l k => frameD q s l a y k)
    (G := fun l k => frameD q s l (fun z => spinScalar q s z k) y)
    (S := fun l k => frameD q s l (frameD q s k ψ) y) c01 c20 c12 (fun l => ?_) ?_ ?_ ?_ hd
    (fun l => ?_) f0 f1 f2
  · simp [frameD, spinScalar]
  · simpa [spinScalar] using G02
  · simp only [spinScalar, frameD, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [fderiv_fun_neg, neg_apply]
    simpa [frameD] using G01
  · simp only [spinScalar, frameD, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.tail_cons,
      Matrix.head_cons, Matrix.cons_val_zero, fderiv_fun_neg, neg_apply, sub_neg_eq_add]
    linarith [GK, show frameD q s 1 (scaleDeriv q 1) y + frameD q s 2 (scaleDeriv q 2) y =
      fderiv ℝ (scaleDeriv q 1) y (frameField q s 1 y) +
        fderiv ℝ (scaleDeriv q 2) y (frameField q s 2 y) from rfl]
  -- differentiate the Dirac equation
  have hc : ∀ k, DifferentiableAt ℝ (fun z => spinScalar q s z k) y := fun k => by
    have h1 := (contDiff_scaleDeriv hqs hq 1).differentiable (by simp) y
    have h2 := (contDiff_scaleDeriv hqs hq 2).differentiable (by simp) y
    fin_cases k
    exacts [differentiableAt_const s, h2, h1.neg]
  have hdd := fun k => (differentiable_frameD (s := s) hqs hq hψ k y)
  have hψd := hψ.differentiable (by norm_num) y
  have had := fun k => differentiableAt_pi.1 (h.contDiff_gauge.differentiable (by norm_num) y) k
  have hP : ∀ (i : Fin 4) k, HasFDerivAt (fun z => coordCLM i (frameD q s k ψ z)) _ y := fun i k =>
    (coordCLM i).hasFDerivAt.comp y (hdd k).hasFDerivAt
  have hp : ∀ i : Fin 4, HasFDerivAt (fun z => coordCLM i (ψ z)) _ y := fun i =>
    (coordCLM i).hasFDerivAt.comp y hψd.hasFDerivAt
  have hA := fun k => (((had k).hasFDerivAt.sub (hc k).hasFDerivAt).mul_const (2⁻¹ : ℝ))
  have hB := fun k => (((had k).hasFDerivAt.add (hc k).hasFDerivAt).mul_const (2⁻¹ : ℝ))
  have R₁ := fun k => (hP 0 k).add ((hA k).mul (hp 1))
  have I₁ := fun k => (hP 1 k).sub ((hA k).mul (hp 0))
  have J₁ := fun k => (hP 2 k).sub ((hB k).mul (hp 3))
  have K₁ := fun k => (hP 3 k).add ((hB k).mul (hp 2))
  have hz := fun z => (h.pointwise z).1
  have hpa : ∀ k v, fderiv ℝ a y v k = fderiv ℝ (fun z => a z k) y v := fun k v => by
    rw [fderiv_pi fun j => had j]
    rfl
  have key : ∀ (L : (Fin 3 → ℝ) → ℝ) (L' : (Fin 3 → ℝ) →L[ℝ] ℝ), 
      HasFDerivAt L L' y → (∀ z, L z = 0) →
      L' (frameField q s l y) = 0 := fun L L' hL h0 => by
    rw [hL.unique ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq (.of_forall h0)), zero_apply]
  have e0 := key _ _ (((I₁ 0).neg.sub (J₁ 1)).sub (K₁ 2)) fun z => by
    simpa [diracSum, div_eq_mul_inv] using congrArg (fun p : ℍ[ℝ] => p.re) (hz z)
  have e1 := key _ _ (((R₁ 0).add (K₁ 1)).sub (J₁ 2)) fun z => by
    simpa [diracSum, div_eq_mul_inv] using congrArg (fun p : ℍ[ℝ] => p.imI) (hz z)
  have e2 := key _ _ (((K₁ 0).neg.add (R₁ 1)).add (I₁ 2)) fun z => by
    simpa [diracSum, div_eq_mul_inv] using congrArg (fun p : ℍ[ℝ] => p.imJ) (hz z)
  have e3 := key _ _ (((J₁ 0).sub (I₁ 1)).add (R₁ 2)) fun z => by
    simpa [diracSum, div_eq_mul_inv] using congrArg (fun p : ℍ[ℝ] => p.imK) (hz z)
  simp [spinScalar] at e0 e1 e2 e3
  ext
  · simp [diracSum, spinScalar, hpa, frameD] at e0 ⊢
    linarith
  · simp [diracSum, spinScalar, hpa, frameD] at e1 ⊢
    linarith
  · simp [diracSum, spinScalar, hpa, frameD] at e2 ⊢
    linarith
  · simp [diracSum, spinScalar, hpa, frameD] at e3 ⊢
    linarith

/-- **The spinor has no part `β`.** -/
theorem betaSq_eq_zero (hK : ∀ σ, 0 ≤ σ → 0 < r / 2 + gaussCurvature q σ) (y : Fin 3 → ℝ) :
    Cylinder.betaSq (ψ y) = 0 := by
  have hψ := h.contDiff_spinor
  refine le_antisymm (le_of_periodic_disc (s := s) hqs hq h.period_pos
    (u := fun z => coordCLM 2 (ψ z) ^ 2 + coordCLM 3 (ψ z) ^ 2) ?_
    (fun z => by rw [h.periodic_spinor]) (fun ε hε => ?_) (fun m hm hcrit => ?_) y)
    (by unfold Cylinder.betaSq; positivity)
  · exact (((coordCLM 2).contDiff.comp hψ).pow 2).add (((coordCLM 3).contDiff.comp hψ).pow 2)
  · obtain ⟨T, hT⟩ := h.beta_end ε hε
    exact ⟨T, fun z hz => by simpa [Cylinder.betaSq] using hT z hz⟩
  · have hfirst := fun k => (hcrit k).symm.trans
      (frameD_sq_add_sq hqs hq hψ (coordCLM 2) (coordCLM 3) m k).1
    have hsum := (h.laplacians m).1
    have hcov : 0 ≤ ∑ k, Cylinder.betaSq
        (torusCovDeriv (a m k) (spinScalar q s m k) (ψ m) (frameD q s k ψ m)) :=
      Finset.sum_nonneg fun k _ => by unfold Cylinder.betaSq; positivity
    rw [Finset.sum_congr rfl fun k _ =>
      (frameD_sq_add_sq hqs hq hψ (coordCLM 2) (coordCLM 3) m k).2, ← Finset.mul_sum]
    simp only [coordCLM_two, coordCLM_three] at hfirst hm ⊢
    rw [show (ψ m).imJ * (frameD q s 1 ψ m).imJ + (ψ m).imK * (frameD q s 1 ψ m).imK = 0 by
        linarith [hfirst 1],
      show (ψ m).imJ * (frameD q s 2 ψ m).imJ + (ψ m).imK * (frameD q s 2 ψ m).imK = 0 by
        linarith [hfirst 2], mul_zero, mul_zero, add_zero, add_zero] at hsum
    rw [hsum]
    have h2 := hK _ (coreDistSq_nonneg m)
    have h3 : 0 ≤ ((ψ m).re ^ 2 + (ψ m).imI ^ 2 + (ψ m).imJ ^ 2 + (ψ m).imK ^ 2) / 8 := by
      positivity
    have h4 : 0 < Cylinder.betaSq (ψ m) := hm
    nlinarith

/-- `β` and its derivatives vanish. -/
theorem beta_zero (hK : ∀ σ, 0 ≤ σ → 0 < r / 2 + gaussCurvature q σ) (y : Fin 3 → ℝ) :
    (ψ y).imJ = 0 ∧ (ψ y).imK = 0 ∧
      ∀ k, (frameD q s k ψ y).imJ = 0 ∧ (frameD q s k ψ y).imK = 0 := by
  have hz : ∀ z, (ψ z).imJ = 0 ∧ (ψ z).imK = 0 := fun z => by
    have := h.betaSq_eq_zero hK z
    unfold Cylinder.betaSq at this
    exact ⟨by nlinarith, by nlinarith⟩
  have hd : ∀ (i : Fin 4) k, (∀ z, coordCLM i (ψ z) = 0) → coordCLM i (frameD q s k ψ y) = 0 :=
      fun i k hi => by
    have h1 : HasFDerivAt (fun z => coordCLM i (ψ z)) (coordCLM i ∘L fderiv ℝ ψ y) y :=
      (coordCLM i).hasFDerivAt.comp y (h.contDiff_spinor.differentiable (by norm_num) y).hasFDerivAt
    exact DFunLike.congr_fun (h1.unique ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq
      (.of_forall hi))) (frameField q s k y)
  exact ⟨(hz y).1, (hz y).2, fun k =>
    ⟨hd 2 k fun z => (hz z).1, hd 3 k fun z => (hz z).2⟩⟩

/-- **The equations left on `α`**: it is parallel along `e 0` and holomorphic transversally. -/
theorem alpha_equations (hK : ∀ σ, 0 ≤ σ → 0 < r / 2 + gaussCurvature q σ) (y : Fin 3 → ℝ) :
    let D := fun k => torusCovDeriv (a y k) (spinScalar q s y k) (ψ y) (frameD q s k ψ y)
    (D 0).re = 0 ∧ (D 0).imI = 0 ∧ (D 1).re = -(D 2).imI ∧ (D 1).imI = (D 2).re := by
  obtain ⟨hJ, hK', hd⟩ := h.beta_zero hK y
  have e := (h.pointwise y).1
  have e0 := congrArg (fun p : ℍ[ℝ] => p.re) e
  have e1 := congrArg (fun p : ℍ[ℝ] => p.imI) e
  have e2 := congrArg (fun p : ℍ[ℝ] => p.imJ) e
  have e3 := congrArg (fun p : ℍ[ℝ] => p.imK) e
  simp [diracSum, hJ, hK', (hd _).1, (hd _).2] at e0 e1 e2 e3
  simp
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end IsTorusMonopole

end SeibergWitten.SolidTorus

end
