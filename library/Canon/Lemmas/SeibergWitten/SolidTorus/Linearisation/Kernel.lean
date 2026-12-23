/-
The linearised monopole operator on the twisted solid torus has no kernel.
-/
import Canon.Lemmas.SeibergWitten.SolidTorus.Linearisation.OddPart
import Canon.Lemmas.SeibergWitten.SolidTorus.Linearisation.RadialMode

/-!
# Non-degeneracy of the monopoles on the twisted solid torus

What is left of an element of the kernel after `f`, `b 0` and `β` are removed is invariant along
the core.  For an irrational twist the real and imaginary part of `φ / α` are then radial, and
both solve the linearised radial vortex equation, the first by the curvature equation, the second
by the slice.

## Main results

* `SeibergWitten.SolidTorus.IsLinearisedSolution.eq_zero`: **the kernel is zero at every monopole,
  of whatever degree.**
-/

open scoped Manifold ContDiff Quaternion
open Set Quaternion Manifold Filter Topology

noncomputable section

namespace SeibergWitten.SolidTorus

variable {q : ℝ → ℝ} {s ℓ r : ℝ} {hqs : ContDiff ℝ ∞ q} {hq : ∀ σ, 0 ≤ σ → 0 < q σ}
  {η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ}
  {ψ φ : (Fin 3 → ℝ) → ℍ[ℝ]} {a b : (Fin 3 → ℝ) → Fin 3 → ℝ} {f : (Fin 3 → ℝ) → ℝ}

/-- The real part of `⟨φ, α⟩`. -/
def pairingRe (ψ φ : (Fin 3 → ℝ) → ℍ[ℝ]) (y : Fin 3 → ℝ) : ℝ :=
  (ψ y).re * (φ y).re + (ψ y).imI * (φ y).imI

/-- The imaginary part of `⟨φ, α⟩`. -/
def pairingIm (ψ φ : (Fin 3 → ℝ) → ℍ[ℝ]) (y : Fin 3 → ℝ) : ℝ :=
  (ψ y).imI * (φ y).re - (ψ y).re * (φ y).imI

/-- The part of `b` across the radius, times the radius. -/
def angularPart (b : (Fin 3 → ℝ) → Fin 3 → ℝ) (y : Fin 3 → ℝ) : ℝ := y 1 * b y 2 - y 2 * b y 1

/-- The part of `b` along the radius, times the radius. -/
def radialPart (b : (Fin 3 → ℝ) → Fin 3 → ℝ) (y : Fin 3 → ℝ) : ℝ := y 1 * b y 1 + y 2 * b y 2

variable (h : IsLinearisedSolution hqs hq s ℓ ψ a φ b f) (hm : IsTorusMonopole hqs hq s ℓ r η ψ a)
  (hK : ∀ σ, 0 ≤ σ → 0 < r / 2 + gaussCurvature q σ)

include h hm hK

namespace IsLinearisedSolution

/-- The derivatives of the part `β` vanish. -/
theorem frameD_beta_eq_zero (y : Fin 3 → ℝ) (k : Fin 3) :
    (frameD q s k φ y).imJ = 0 ∧ (frameD q s k φ y).imK = 0 := by
  have hd : ∀ i : Fin 4, (∀ z, coordCLM i (φ z) = 0) → coordCLM i (frameD q s k φ y) = 0 :=
    fun i hi => hasFDerivAt_apply_eq_zero ((coordCLM i).hasFDerivAt.comp y
      (h.contDiff_spinor.differentiable (by norm_num) y).hasFDerivAt) hi (frameField q s k y)
  exact ⟨hd 2 fun z => (h.beta_eq_zero hm hK z).1, hd 3 fun z => (h.beta_eq_zero hm hK z).2⟩

/-- **The equations that are left.** -/
theorem reduced_equations (y : Fin 3 → ℝ) :
    let d := fun k => frameD q s k φ y
    let c := ![s, scaleDeriv q 2 y, -scaleDeriv q 1 y]
    let N := fun k => torusCovDeriv (a y k) (c k) (φ y) (d k)
    (N 0).re = 0 ∧ (N 0).imI = 0 ∧
    (N 1).re + (N 2).imI = (b y 2 * (ψ y).re - b y 1 * (ψ y).imI) / 2 ∧
    (N 2).re - (N 1).imI = -(b y 1 * (ψ y).re + b y 2 * (ψ y).imI) / 2 ∧
    frameD q s 0 b y 1 = s * b y 2 ∧ frameD q s 0 b y 2 = -(s * b y 1) ∧
    frameD q s 1 b y 2 - frameD q s 2 b y 1 + scaleDeriv q 2 y * b y 1 -
        scaleDeriv q 1 y * b y 2 = pairingRe ψ φ y / 2 ∧
    frameD q s 1 b y 1 + frameD q s 2 b y 2 - scaleDeriv q 1 y * b y 1 -
        scaleDeriv q 2 y * b y 2 = -(pairingIm ψ φ y / 2) := by
  have e := h.pointwise_function_zero hm hK y
  have h0 := h.core_eq_zero hm hK y
  have hd := h.frameD_core_eq_zero hm hK y
  obtain ⟨hJ, hK'⟩ := h.beta_eq_zero hm hK y
  have hb := h.frameD_beta_eq_zero hm hK y
  have e0 := e.spinor₀
  have e1 := e.spinor₁
  have e2 := e.spinor₂
  have e3 := e.spinor₃
  have e4 := e.form₀
  have e5 := e.form₁
  have e6 := e.form₂
  have e7 := e.function
  simp [diracSum, h0, hd, hJ, hK', (hb _).1, (hb _).2] at e0 e1 e2 e3 e4 e5 e6 e7
  simp [pairingRe, pairingIm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The four functions are constant along the first field. -/
theorem frameD_zero_invariants (y : Fin 3 → ℝ) :
    frameD q s 0 (pairingRe ψ φ) y = 0 ∧ frameD q s 0 (pairingIm ψ φ) y = 0 ∧
      frameD q s 0 (angularPart b) y = 0 ∧ frameD q s 0 (radialPart b) y = 0 := by
  obtain ⟨p₀, P₀, -, -⟩ := monopole_pointwise hm hK y
  obtain ⟨u₀, v₀, -, -, w₁, w₂, -, -⟩ := h.reduced_equations hm hK y
  simp at u₀ v₀
  have hφ : ∀ i, HasFDerivAt (fun z => coordCLM i (φ z)) (coordCLM i ∘L fderiv ℝ φ y) y := fun i =>
    (coordCLM i).hasFDerivAt.comp y (h.contDiff_spinor.differentiable (by norm_num) y).hasFDerivAt
  have hψ : ∀ i, HasFDerivAt (fun z => coordCLM i (ψ z)) (coordCLM i ∘L fderiv ℝ ψ y) y := fun i =>
    (coordCLM i).hasFDerivAt.comp y
      (hm.contDiff_spinor.differentiable (by norm_num) y).hasFDerivAt
  have hb := hasFDerivAt_pi'.1 (h.contDiff_form.differentiable (by norm_num) y).hasFDerivAt
  have hy : ∀ i : Fin 3, HasFDerivAt (fun z : Fin 3 → ℝ => z i) _ y := fun i =>
    hasFDerivAt_apply (𝕜 := ℝ) i y
  have k₁ : HasFDerivAt (pairingRe ψ φ) _ y := ((hψ 0).mul (hφ 0)).add ((hψ 1).mul (hφ 1))
  have k₂ : HasFDerivAt (pairingIm ψ φ) _ y := ((hψ 1).mul (hφ 0)).sub ((hψ 0).mul (hφ 1))
  have k₃ : HasFDerivAt (angularPart b) _ y := ((hy 1).mul (hb 2)).sub ((hy 2).mul (hb 1))
  have k₄ : HasFDerivAt (radialPart b) _ y := ((hy 1).mul (hb 1)).add ((hy 2).mul (hb 2))
  simp only [frameD] at p₀ P₀ u₀ v₀ w₁ w₂ ⊢
  rw [k₁.fderiv, k₂.fderiv, k₃.fderiv, k₄.fderiv]
  simp [frameField] at p₀ P₀ u₀ v₀ w₁ w₂ ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (φ y).re * p₀ + (φ y).imI * P₀ + (ψ y).re * u₀ + (ψ y).imI * v₀
  · linear_combination (φ y).re * P₀ - (φ y).imI * p₀ + (ψ y).imI * u₀ - (ψ y).re * v₀
  · linear_combination y 1 * w₂ - y 2 * w₁
  · linear_combination y 1 * w₁ + y 2 * w₂

omit hK in
/-- The four functions are differentiable and periodic. -/
theorem invariants_regular : (Differentiable ℝ (pairingRe ψ φ) ∧
      ∀ y, pairingRe ψ φ (y + Pi.single 0 ℓ) = pairingRe ψ φ y) ∧
    (Differentiable ℝ (pairingIm ψ φ) ∧
      ∀ y, pairingIm ψ φ (y + Pi.single 0 ℓ) = pairingIm ψ φ y) ∧
    (Differentiable ℝ (angularPart b) ∧
      ∀ y, angularPart b (y + Pi.single 0 ℓ) = angularPart b y) ∧
    Differentiable ℝ (radialPart b) ∧ ∀ y, radialPart b (y + Pi.single 0 ℓ) = radialPart b y := by
  have h1 : ∀ i, Differentiable ℝ fun z => coordCLM i (φ z) := fun i =>
    (coordCLM i).differentiable.comp (h.contDiff_spinor.differentiable (by norm_num))
  have h2 : ∀ i, Differentiable ℝ fun z => coordCLM i (ψ z) := fun i =>
    (coordCLM i).differentiable.comp (hm.contDiff_spinor.differentiable (by norm_num))
  have h3 : ∀ i, Differentiable ℝ fun z => b z i :=
    differentiable_pi.1 (h.contDiff_form.differentiable (by norm_num))
  exact ⟨⟨((h2 0).mul (h1 0)).add ((h2 1).mul (h1 1)), fun y => by
      simp [pairingRe, hm.periodic_spinor, h.periodic_spinor]⟩,
    ⟨((h2 1).mul (h1 0)).sub ((h2 0).mul (h1 1)), fun y => by
      simp [pairingIm, hm.periodic_spinor, h.periodic_spinor]⟩,
    ⟨((differentiable_apply 1).mul (h3 2)).sub ((differentiable_apply 2).mul (h3 1)), fun y => by
      simp [angularPart, h.periodic_form]⟩,
    ((differentiable_apply 1).mul (h3 1)).add ((differentiable_apply 2).mul (h3 2)), fun y => by
      simp [radialPart, h.periodic_form]⟩

variable (hs : Irrational (s * ℓ / (2 * Real.pi))) (hr : 0 < r)

include hs hr

/-- The two systems on the radius. -/
theorem hasDerivAt_radial {σ : ℝ} (hσ : 0 < σ) :
    let g := fun τ => scale q (radialPoint τ)
    let D := fun τ => pairingRe ψ φ (radialPoint τ) / profile ψ τ
    let D' := fun τ => pairingIm ψ φ (radialPoint τ) / profile ψ τ
    let U := fun τ => angularPart b (radialPoint τ) / (4 * g τ)
    let U' := fun τ => -radialPart b (radialPoint τ) / (4 * g τ)
    HasDerivAt D (U σ / σ) σ ∧ HasDerivAt U (q σ * profile ψ σ / 16 * D σ) σ ∧
      HasDerivAt D' (U' σ / σ) σ ∧ HasDerivAt U' (q σ * profile ψ σ / 16 * D' σ) σ := by
  intro g D D' U U'
  set y := radialPoint σ with hy
  set t := Real.sqrt σ
  have ht : 0 < t := Real.sqrt_pos.2 hσ
  have htt : t * t = σ := Real.mul_self_sqrt hσ.le
  have hy1 : y 1 = t := rfl
  have hy2 : y 2 = 0 := rfl
  have hg : 0 < scale q y := scale_pos hq y
  have hgq : scale q y ^ 2 * q σ = 1 := by
    rw [← coreDistSq_radialPoint hσ.le]
    exact scale_sq hq y
  have hf : 0 < profile ψ σ := hm.profile_pos hK hs hr hσ
  have hpr : profile ψ σ = (ψ y).re ^ 2 + (ψ y).imI ^ 2 := rfl
  obtain ⟨⟨dR, perR⟩, ⟨dT, perT⟩, ⟨dW, perW⟩, dV, perV⟩ := h.invariants_regular hm
  have z := fun w => h.frameD_zero_invariants hm hK w
  obtain ⟨R₁, R₂, -⟩ := frameD_radialPoint hs dR perR (fun w => (z w).1) hσ
  obtain ⟨T₁, T₂, -⟩ := frameD_radialPoint hs dT perT (fun w => (z w).2.1) hσ
  obtain ⟨-, W₂, -⟩ := frameD_radialPoint hs dW perW (fun w => (z w).2.2.1) hσ
  obtain ⟨-, V₂, -⟩ := frameD_radialPoint hs dV perV (fun w => (z w).2.2.2) hσ
  have hF := (contDiff_alphaSq hm.contDiff_spinor).differentiable (by norm_num)
  obtain ⟨F₁, F₂, -⟩ := frameD_radialPoint hs hF (fun w => by simp [hm.periodic_spinor])
    (hm.frameD_alphaSq_zero hK) hσ
  obtain ⟨-, -, p₁, P₁⟩ := monopole_pointwise hm hK y
  obtain ⟨-, -, u₁, v₁, -, -, w₀, wG⟩ := h.reduced_equations hm hK y
  have hφ : ∀ i, HasFDerivAt (fun w => coordCLM i (φ w)) (coordCLM i ∘L fderiv ℝ φ y) y := fun i =>
    (coordCLM i).hasFDerivAt.comp y (h.contDiff_spinor.differentiable (by norm_num) y).hasFDerivAt
  have hψ : ∀ i, HasFDerivAt (fun w => coordCLM i (ψ w)) (coordCLM i ∘L fderiv ℝ ψ y) y := fun i =>
    (coordCLM i).hasFDerivAt.comp y
      (hm.contDiff_spinor.differentiable (by norm_num) y).hasFDerivAt
  have hb := hasFDerivAt_pi'.1 (h.contDiff_form.differentiable (by norm_num) y).hasFDerivAt
  have hi : ∀ i : Fin 3, HasFDerivAt (fun w : Fin 3 → ℝ => w i) _ y := fun i =>
    hasFDerivAt_apply (𝕜 := ℝ) i y
  have k₁ : HasFDerivAt (pairingRe ψ φ) _ y := ((hψ 0).mul (hφ 0)).add ((hψ 1).mul (hφ 1))
  have k₂ : HasFDerivAt (pairingIm ψ φ) _ y := ((hψ 1).mul (hφ 0)).sub ((hψ 0).mul (hφ 1))
  have k₃ : HasFDerivAt (angularPart b) _ y := ((hi 1).mul (hb 2)).sub ((hi 2).mul (hb 1))
  have k₄ : HasFDerivAt (radialPart b) _ y := ((hi 1).mul (hb 1)).add ((hi 2).mul (hb 2))
  have k₅ : HasFDerivAt (fun w => Cylinder.alphaSq (ψ w)) _ y :=
    ((hψ 0).pow 2).add ((hψ 1).pow 2)
  have ey : frameField q s 1 y = scale q y • Pi.single 1 1 := by simp [frameField]
  have ey2 : frameField q s 2 y = scale q y • Pi.single 2 1 := by simp [frameField]
  simp only [← hy] at R₁ R₂ T₁ T₂ W₂ V₂ F₁ F₂
  -- first derivatives of the quotients
  simp only [frameD, k₁.fderiv, k₂.fderiv, k₅.fderiv] at R₁ R₂ T₁ T₂ F₁ F₂
  simp [frameD] at p₁ P₁ u₁ v₁
  simp at R₁ R₂ T₁ T₂ F₁ F₂
  set R := pairingRe ψ φ y with hR
  set T := pairingIm ψ φ y with hT
  set rd := fderiv ℝ (pairingRe ψ φ) y (Pi.single 1 1)
  set td := fderiv ℝ (pairingIm ψ φ) y (Pi.single 1 1)
  set fd := fderiv ℝ (fun w => Cylinder.alphaSq (ψ w)) y (Pi.single 1 1)
  have hRd := hasDerivAt_comp_radialPoint dR hσ
  have hTd := hasDerivAt_comp_radialPoint dT hσ
  have hFd := hasDerivAt_comp_radialPoint hF hσ
  have eR : scale q y * (rd * profile ψ σ - R * fd) = b y 2 / 2 * profile ψ σ ^ 2 := by
    simp only [rd, fd, R, hpr, pairingRe, k₁.fderiv, k₅.fderiv]
    simp [ey, ey2] at R₁ R₂ T₁ T₂ F₁ F₂ p₁ P₁ u₁ v₁ ⊢
    linear_combination ((φ y).re * ((ψ y).re ^ 2 + (ψ y).imI ^ 2) -
        2 * ((ψ y).re * (φ y).re + (ψ y).imI * (φ y).imI) * (ψ y).re) * p₁ +
      ((φ y).imI * ((ψ y).re ^ 2 + (ψ y).imI ^ 2) -
        2 * ((ψ y).re * (φ y).re + (ψ y).imI * (φ y).imI) * (ψ y).imI) * P₁ +
      ((ψ y).re ^ 2 + (ψ y).imI ^ 2) * T₂ +
      ((ψ y).re * ((ψ y).re ^ 2 + (ψ y).imI ^ 2)) * u₁ +
      ((ψ y).imI * ((ψ y).re ^ 2 + (ψ y).imI ^ 2)) * -v₁ -
      ((ψ y).imI * (φ y).re - (ψ y).re * (φ y).imI) * F₂
  have eT : scale q y * (td * profile ψ σ - T * fd) = -(b y 1 / 2 * profile ψ σ ^ 2) := by
    simp only [td, fd, T, hpr, pairingIm, k₂.fderiv, k₅.fderiv]
    simp [ey, ey2] at R₁ R₂ T₁ T₂ F₁ F₂ p₁ P₁ u₁ v₁ ⊢
    linear_combination -((φ y).imI * ((ψ y).re ^ 2 + (ψ y).imI ^ 2) +
        2 * ((ψ y).imI * (φ y).re - (ψ y).re * (φ y).imI) * (ψ y).re) * p₁ +
      ((φ y).re * ((ψ y).re ^ 2 + (ψ y).imI ^ 2) -
        2 * ((ψ y).imI * (φ y).re - (ψ y).re * (φ y).imI) * (ψ y).imI) * P₁ -
      ((ψ y).re ^ 2 + (ψ y).imI ^ 2) * R₂ +
      ((ψ y).imI * ((ψ y).re ^ 2 + (ψ y).imI ^ 2)) * u₁ +
      ((ψ y).re * ((ψ y).re ^ 2 + (ψ y).imI ^ 2)) * v₁ +
      ((ψ y).re * (φ y).re + (ψ y).imI * (φ y).imI) * F₂
  -- first derivatives of the fluxes
  have hgd := ((contDiff_scale hqs hq).differentiable (by simp))
  have hgr := hasDerivAt_comp_radialPoint hgd hσ
  rw [← hy] at hRd hTd hFd hgr
  have hW := hasDerivAt_comp_radialPoint dW hσ
  have hV := hasDerivAt_comp_radialPoint dV hσ
  rw [← hy, k₃.fderiv] at hW
  rw [← hy, k₄.fderiv] at hV
  rw [fderiv_scale hqs hq] at hgr
  simp only [frameD, k₃.fderiv, k₄.fderiv] at W₂ V₂
  simp [frameD, ey, ey2, hy1, hy2, scaleDeriv] at W₂ V₂ w₀ wG hW hV hgr
  have W₂' := W₂.resolve_left hg.ne'
  have V₂' := V₂.resolve_left hg.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (hRd.div hFd hf.ne').congr_deriv ?_
    show (rd / (2 * t) * profile ψ σ - R * (fd / (2 * t))) / profile ψ σ ^ 2 =
      angularPart b y / (4 * scale q y) / σ
    rw [angularPart, hy1, hy2]
    field_simp
    linear_combination 4 * σ * eR - 2 * profile ψ σ ^ 2 * b y 2 * htt
  · refine (hW.div (hgr.const_mul 4) (by positivity)).congr_deriv ?_
    show _ = q σ * profile ψ σ / 16 * (R / profile ψ σ)
    rw [← hy, angularPart, hy1, hy2]
    field_simp
    linear_combination 16 * t * w₀ + 16 * scale q y * V₂' - 8 * t * R * hgq
  · refine (hTd.div hFd hf.ne').congr_deriv ?_
    show (td / (2 * t) * profile ψ σ - T * (fd / (2 * t))) / profile ψ σ ^ 2 =
      -radialPart b y / (4 * scale q y) / σ
    rw [radialPart, hy1, hy2]
    field_simp
    linear_combination 4 * σ * eT + 2 * profile ψ σ ^ 2 * b y 1 * htt
  · refine (hV.neg.div (hgr.const_mul 4) (by positivity)).congr_deriv ?_
    show _ = q σ * profile ψ σ / 16 * (T / profile ψ σ)
    simp only [← hy, Pi.neg_apply, radialPart, hy1, hy2]
    field_simp
    linear_combination -16 * t * wG + 16 * scale q y * W₂' - 8 * t * T * hgq

/-- A radial pairing of `φ` with `α` is small arbitrarily far out, relative to `|α|²`. -/
theorem exists_pairing_sq_div_le {P : (Fin 3 → ℝ) → ℝ}
    (hP : ∀ y, P y ^ 2 ≤ Cylinder.alphaSq (ψ y) * Cylinder.tripleSq (φ y, b y, f y))
    (hPr : ∀ y, P y = P (radialPoint (coreDistSq y))) {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    ∃ σ, T ≤ σ ∧ (P (radialPoint σ) / profile ψ σ) ^ 2 ≤ ε := by
  have hℓ := hm.period_pos
  obtain ⟨T₁, hT₁⟩ := hm.alpha_end r hr
  obtain ⟨t, ht, htε⟩ := h.small_average (ℓ * (2 * Real.pi * (3 * r * ε))) (by positivity)
    (max (max T T₁) 1)
  set σ := Real.exp (2 * t)
  simp only [max_le_iff] at ht
  have htσ : t ≤ σ := by linarith [Real.add_one_le_exp (2 * t), ht.2]
  have h3 : 3 * r ≤ profile ψ σ := by
    have h' := abs_le.1 (hT₁ (radialPoint σ) (by
      rw [coreDistSq_radialPoint (Real.exp_pos _).le]
      exact ht.1.2.trans htσ))
    show 3 * r ≤ Cylinder.alphaSq (ψ (radialPoint σ))
    linarith [h'.1]
  have hp : 0 < profile ψ σ := by linarith
  refine ⟨σ, ht.1.1.trans htσ, ?_⟩
  set c := P (radialPoint σ) ^ 2 / profile ψ σ
  have hc : ℓ * (2 * Real.pi * c) ≤ ℓ * (2 * Real.pi * (3 * r * ε)) := by
    have hb := h.contDiff_form.continuous
    have hf := h.contDiff_function.continuous
    have hi := fun i => (coordCLM i).continuous.comp h.contDiff_spinor.continuous
    have h0 : Continuous fun y => (φ y).re := hi 0
    have h1 : Continuous fun y => (φ y).imI := hi 1
    have h2 : Continuous fun y => (φ y).imJ := hi 2
    have h4 : Continuous fun y => (φ y).imK := hi 3
    refine le_trans ?_ ((torusAverage_le hℓ.le (u := fun _ => c) continuous_const
      (v := fun y => Cylinder.tripleSq (φ y, b y, f y))
      (by simp only [Cylinder.tripleSq]; fun_prop) t fun x a' => ?_).trans htε)
    · simp [torusAverage, mul_comm, mul_assoc, mul_left_comm]
    · simp only [c, σ] at hp ⊢
      rw [div_le_iff₀ hp, ← coreDistSq_torusPoint t x a', ← hPr]
      refine (hP _).trans_eq ?_
      rw [coreDistSq_torusPoint, hm.alphaSq_eq_profile hK hs, coreDistSq_torusPoint, mul_comm]
  have hc' : c ≤ 3 * r * ε := le_of_mul_le_mul_left (le_of_mul_le_mul_left hc hℓ) (by positivity)
  calc (P (radialPoint σ) / profile ψ σ) ^ 2 = c / profile ψ σ := by
        simp only [c]
        field_simp
    _ ≤ 3 * r * ε / profile ψ σ := by gcongr
    _ ≤ ε := by
        rw [div_le_iff₀ hp]
        nlinarith

/-- **Non-degeneracy**: the linearised operator at a monopole on the twisted solid torus has no
kernel with small averages over tori arbitrarily far out, in
particular none which is square integrable on the end. -/
theorem eq_zero (y : Fin 3 → ℝ) : φ y = 0 ∧ b y = 0 ∧ f y = 0 := by
  obtain ⟨⟨dR, perR⟩, ⟨dT, perT⟩, ⟨dW, perW⟩, dV, perV⟩ := h.invariants_regular hm
  have hz := h.frameD_zero_invariants hm hK
  have hbc : ∀ k, Continuous fun z => b z k := fun k =>
    (continuous_apply k).comp h.contDiff_form.continuous
  have hg0 : ∀ τ, 0 < 4 * scale q (radialPoint τ) := fun τ => mul_pos four_pos (scale_pos hq _)
  have hflux : ∀ k, ∃ C, ∀ σ ∈ Ioc (0 : ℝ) 1,
      |radialPoint σ 1 * b (radialPoint σ) k / (4 * scale q (radialPoint σ))| ≤
        C * Real.sqrt σ := fun k => by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (f := fun σ => b (radialPoint σ) k / (4 * scale q (radialPoint σ)))
      (((hbc k).comp continuous_radialPoint).div (continuous_const.mul
        ((contDiff_scale hqs hq).continuous.comp continuous_radialPoint))
        fun τ => (hg0 τ).ne').continuousOn
    refine ⟨C, fun σ hσ => ?_⟩
    rw [mul_div_assoc, abs_mul, show radialPoint σ 1 = Real.sqrt σ from rfl,
      abs_of_nonneg (Real.sqrt_nonneg σ), mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC σ ⟨hσ.1.le, hσ.2⟩) (Real.sqrt_nonneg σ)
  have hc : ∀ σ, 0 < σ → 0 ≤ q σ * profile ψ σ / 16 := fun σ hσ =>
    div_nonneg (mul_nonneg (hq σ hσ.le).le (profile_nonneg σ)) (by norm_num)
  have hy2 : ∀ σ : ℝ, radialPoint σ 2 = 0 := fun _ => rfl
  obtain ⟨C₂, hC₂⟩ := hflux 2
  obtain ⟨C₁, hC₁⟩ := hflux 1
  -- both quotients vanish
  have hrR : ∀ z, pairingRe ψ φ z = pairingRe ψ φ (radialPoint (coreDistSq z)) :=
    eq_radial_of_frameD_zero hs dR perR fun w => (hz w).1
  have hrT : ∀ z, pairingIm ψ φ z = pairingIm ψ φ (radialPoint (coreDistSq z)) :=
    eq_radial_of_frameD_zero hs dT perT fun w => (hz w).2.1
  have hD : ∀ σ, 0 < σ → pairingRe ψ φ (radialPoint σ) / profile ψ σ = 0 := fun σ hσ => by
    refine eq_zero_of_radial_linear (C := C₂) (fun t ht => (h.hasDerivAt_radial hm hK hs hr ht).1)
      (fun t ht => (h.hasDerivAt_radial hm hK hs hr ht).2.1) hc (fun t ht => ?_)
      (fun ε hε T => h.exists_pairing_sq_div_le hm hK hs hr (fun z => ?_) hrR hε T) hσ
    · simpa [angularPart, hy2] using hC₂ t ht
    · simp only [pairingRe, Cylinder.alphaSq, Cylinder.tripleSq, Fin.sum_univ_three]
      nlinarith [sq_nonneg ((ψ z).re * (φ z).imI - (ψ z).imI * (φ z).re),
        mul_nonneg (add_nonneg (sq_nonneg (ψ z).re) (sq_nonneg (ψ z).imI))
          (by positivity : 0 ≤ (φ z).imJ ^ 2 + (φ z).imK ^ 2 +
            (b z 0 ^ 2 + b z 1 ^ 2 + b z 2 ^ 2) + f z ^ 2)]
  have hD' : ∀ σ, 0 < σ → pairingIm ψ φ (radialPoint σ) / profile ψ σ = 0 := fun σ hσ => by
    refine eq_zero_of_radial_linear (C := C₁)
      (fun t ht => (h.hasDerivAt_radial hm hK hs hr ht).2.2.1)
      (fun t ht => (h.hasDerivAt_radial hm hK hs hr ht).2.2.2) hc (fun t ht => ?_)
      (fun ε hε T => h.exists_pairing_sq_div_le hm hK hs hr (fun z => ?_) hrT hε T) hσ
    · simpa [radialPart, hy2, neg_div] using hC₁ t ht
    · simp only [pairingIm, Cylinder.alphaSq, Cylinder.tripleSq, Fin.sum_univ_three]
      nlinarith [sq_nonneg ((ψ z).re * (φ z).re + (ψ z).imI * (φ z).imI),
        mul_nonneg (add_nonneg (sq_nonneg (ψ z).re) (sq_nonneg (ψ z).imI))
          (by positivity : 0 ≤ (φ z).imJ ^ 2 + (φ z).imK ^ 2 +
            (b z 0 ^ 2 + b z 1 ^ 2 + b z 2 ^ 2) + f z ^ 2)]
  -- a vanishing quotient has vanishing flux
  have hU : ∀ σ, 0 < σ → ∀ (D U : ℝ → ℝ), HasDerivAt D (U σ / σ) σ → (∀ t, 0 < t → D t = 0) →
      U σ = 0 := fun σ hσ D U hd hz' => by
    have := hd.unique ((hasDerivAt_const σ (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hσ] with t ht using hz' t ht))
    exact (div_eq_zero_iff.1 this).resolve_right hσ.ne'
  have hoff : ∀ z, 0 < coreDistSq z →
      (φ z).re = 0 ∧ (φ z).imI = 0 ∧ b z 1 = 0 ∧ b z 2 = 0 := fun z hσ => by
    set σ := coreDistSq z with hσdef
    have hp : 0 < profile ψ σ := hm.profile_pos hK hs hr hσ
    have eR : pairingRe ψ φ z = 0 := by
      rw [hrR z]
      exact (div_eq_zero_iff.1 (hD σ hσ)).resolve_right hp.ne'
    have eT : pairingIm ψ φ z = 0 := by
      rw [hrT z]
      exact (div_eq_zero_iff.1 (hD' σ hσ)).resolve_right hp.ne'
    have eW : angularPart b z = 0 := by
      have := hU σ hσ _ (fun τ => angularPart b (radialPoint τ) / (4 * scale q (radialPoint τ)))
        (h.hasDerivAt_radial hm hK hs hr hσ).1 hD
      rw [eq_radial_of_frameD_zero hs dW perW (fun w => (hz w).2.2.1) z]
      exact (div_eq_zero_iff.1 this).resolve_right (hg0 σ).ne'
    have eV : radialPart b z = 0 := by
      have := hU σ hσ _ (fun τ => -radialPart b (radialPoint τ) / (4 * scale q (radialPoint τ)))
        (h.hasDerivAt_radial hm hK hs hr hσ).2.2.1 hD'
      rw [eq_radial_of_frameD_zero hs dV perV (fun w => (hz w).2.2.2) z]
      exact neg_eq_zero.1 ((div_eq_zero_iff.1 this).resolve_right (hg0 σ).ne')
    have hpz : profile ψ σ = (ψ z).re ^ 2 + (ψ z).imI ^ 2 :=
      (hm.alphaSq_eq_profile hK hs z).symm
    have hσz : σ = z 1 ^ 2 + z 2 ^ 2 := rfl
    simp only [pairingRe] at eR
    simp only [pairingIm] at eT
    simp only [angularPart] at eW
    simp only [radialPart] at eV
    refine ⟨((mul_eq_zero (a := profile ψ σ)).1 ?_).resolve_left hp.ne',
      ((mul_eq_zero (a := profile ψ σ)).1 ?_).resolve_left hp.ne',
      ((mul_eq_zero (a := σ)).1 ?_).resolve_left hσ.ne',
      ((mul_eq_zero (a := σ)).1 ?_).resolve_left hσ.ne'⟩
    · rw [hpz]
      linear_combination (ψ z).re * eR + (ψ z).imI * eT
    · rw [hpz]
      linear_combination (ψ z).imI * eR - (ψ z).re * eT
    · rw [hσz]
      linear_combination z 1 * eV - z 2 * eW
    · rw [hσz]
      linear_combination z 2 * eV + z 1 * eW
  have hφc : ∀ i, Continuous fun z => coordCLM i (φ z) := fun i =>
    (coordCLM i).continuous.comp h.contDiff_spinor.continuous
  obtain ⟨hJ, hK'⟩ := h.beta_eq_zero hm hK y
  refine ⟨Quaternion.ext _ _ ?_ ?_ hJ hK', funext fun k => ?_, h.function_eq_zero hm hK y⟩
  · exact eq_zero_of_forall_coreDistSq_pos (hφc 0) (fun z hz => (hoff z hz).1) y
  · exact eq_zero_of_forall_coreDistSq_pos (hφc 1) (fun z hz => (hoff z hz).2.1) y
  · fin_cases k
    · exact h.core_eq_zero hm hK y
    · exact eq_zero_of_forall_coreDistSq_pos (hbc 1) (fun z hz => (hoff z hz).2.2.1) y
    · exact eq_zero_of_forall_coreDistSq_pos (hbc 2) (fun z hz => (hoff z hz).2.2.2) y

end IsLinearisedSolution

end SeibergWitten.SolidTorus

end
