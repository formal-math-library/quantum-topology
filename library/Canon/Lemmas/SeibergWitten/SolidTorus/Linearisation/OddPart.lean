/-
The part of the kernel of the linearised operator that is exchanged with the derivatives along
the core.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.Linearisation
import Canon.Lemmas.SeibergWitten.SolidTorus.Linearisation.Identities
import Canon.Lemmas.SeibergWitten.SolidTorus.Linearisation.TorusAverage

/-!
# The vanishing of `f`, `b 0` and the part `β`

For an element of the kernel of the linearised operator at a monopole of the twisted solid torus
with small averages over tori arbitrarily far out, the squares of `f`, of `b 0` and of the part
`β` of the spinor satisfy the maximum principle in the mean one after the other.

## Main definitions

* `SeibergWitten.SolidTorus.IsLinearisedSolution`: periodic elements of the kernel with
  small averages arbitrarily far out.

## Main results

* `SeibergWitten.SolidTorus.IsLinearisedSolution.function_eq_zero`,
  `SeibergWitten.SolidTorus.IsLinearisedSolution.core_eq_zero`,
  `SeibergWitten.SolidTorus.IsLinearisedSolution.beta_eq_zero`.
-/

open scoped Manifold ContDiff Quaternion
open Set Quaternion Manifold Filter Topology

noncomputable section

namespace SeibergWitten.SolidTorus

variable {q : ℝ → ℝ} {s ℓ r : ℝ} {hqs : ContDiff ℝ ∞ q} {hq : ∀ σ, 0 ≤ σ → 0 < q σ}
  {η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ}
  {ψ φ : (Fin 3 → ℝ) → ℍ[ℝ]} {a b : (Fin 3 → ℝ) → Fin 3 → ℝ} {f : (Fin 3 → ℝ) → ℝ}

/-- A periodic element `(φ, b, f)` of the kernel of the linearised operator at `(ψ, a)`, whose
integrals over the tori are small arbitrarily far out. -/
structure IsLinearisedSolution (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ) (s ℓ : ℝ)
    (ψ : (Fin 3 → ℝ) → ℍ[ℝ]) (a : (Fin 3 → ℝ) → Fin 3 → ℝ) (φ : (Fin 3 → ℝ) → ℍ[ℝ])
    (b : (Fin 3 → ℝ) → Fin 3 → ℝ) (f : (Fin 3 → ℝ) → ℝ) : Prop where
  contDiff_spinor : ContDiff ℝ 2 φ
  contDiff_form : ContDiff ℝ 2 b
  contDiff_function : ContDiff ℝ 2 f
  periodic_spinor : ∀ y, φ (y + Pi.single 0 ℓ) = φ y
  periodic_form : ∀ y, b (y + Pi.single 0 ℓ) = b y
  periodic_function : ∀ y, f (y + Pi.single 0 ℓ) = f y
  equation : ∀ y,
    linearizationSymbol (isLocalFrameOn_torusFrame (s := s) hqs hq) (torusFrame q s 0) y (ψ y) (a y)
      ((φ y, b y, f y), fun i => (frameD q s i φ y, frameD q s i b y, frameD q s i f y)) = 0
  small_average : ∀ ε > 0, ∀ T, ∃ t, T ≤ t ∧
    torusAverage ℓ (fun y => Cylinder.tripleSq (φ y, b y, f y)) t ≤ ε

/-- Where a function is identically zero so are its derivatives. -/
theorem hasFDerivAt_apply_eq_zero {L : (Fin 3 → ℝ) → ℝ} {L' : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {y : Fin 3 → ℝ} (hL : HasFDerivAt L L' y) (h0 : ∀ z, L z = 0) (v : Fin 3 → ℝ) : L' v = 0 := by
  rw [hL.unique ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq (.of_forall h0)), zero_apply]

/-- The square of a function with `u Δ u ≥ 0` is subharmonic. -/
theorem torusLap_sq_nonneg (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ)
    {u : (Fin 3 → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) (y : Fin 3 → ℝ)
    (h : 0 ≤ u y * (frameD q s 0 (frameD q s 0 u) y + frameD q s 1 (frameD q s 1 u) y +
      frameD q s 2 (frameD q s 2 u) y - scaleDeriv q 1 y * frameD q s 1 u y -
      scaleDeriv q 2 y * frameD q s 2 u y)) : 0 ≤ torusLap q s (fun z => u z ^ 2) y := by
  have hd : ∀ z, HasFDerivAt u (fderiv ℝ u z) z := fun z =>
    (hu.differentiable (by norm_num) z).hasFDerivAt
  have h1 : ∀ k, frameD q s k (fun z => u z ^ 2) = fun z => 2 * (u z * frameD q s k u z) :=
    fun k => funext fun z => by
      have e : HasFDerivAt (fun z => u z ^ 2) _ z := (hd z).pow 2
      simp [frameD, e.fderiv]
      ring
  have h2 : ∀ k, frameD q s k (frameD q s k fun z => u z ^ 2) y =
      2 * (frameD q s k u y ^ 2 + u y * frameD q s k (frameD q s k u) y) := fun k => by
    have e : HasFDerivAt (fun z => 2 * (u z * frameD q s k u z)) _ y :=
      ((hd y).mul (differentiable_frameD (s := s) hqs hq hu k y).hasFDerivAt).const_mul 2
    rw [h1 k, frameD, e.fderiv]
    simp [frameD]
    ring
  simp only [torusLap, h2, Fin.sum_univ_three]
  simp only [h1]
  linarith [sq_nonneg (frameD q s 0 u y), sq_nonneg (frameD q s 1 u y),
    sq_nonneg (frameD q s 2 u y)]

/-- The derivative of a component along the frame. -/
theorem frameD_component {u : (Fin 3 → ℝ) → Fin 3 → ℝ} {y : Fin 3 → ℝ}
    (hu : DifferentiableAt ℝ u y) (l k : Fin 3) :
    frameD q s l (fun z => u z k) y = frameD q s l u y k := by
  have e : HasFDerivAt (fun z => u z k) _ y := (hasFDerivAt_pi'.1 hu.hasFDerivAt) k
  simp [frameD, e.fderiv]

variable (h : IsLinearisedSolution hqs hq s ℓ ψ a φ b f) (hm : IsTorusMonopole hqs hq s ℓ r η ψ a)
  (hK : ∀ σ, 0 ≤ σ → 0 < r / 2 + gaussCurvature q σ)

include h hm hK

namespace IsLinearisedSolution

omit hm hK in
/-- What is below the size of the triple has small averages arbitrarily far out. -/
theorem small_average_of_le {u : (Fin 3 → ℝ) → ℝ} (hu : Continuous u) (hℓ : 0 ≤ ℓ)
    (hle : ∀ y, u y ≤ Cylinder.tripleSq (φ y, b y, f y)) :
    ∀ ε > 0, ∀ T, ∃ t, T ≤ t ∧ torusAverage ℓ u t ≤ ε := fun ε hε T => by
  obtain ⟨t, ht, hε'⟩ := h.small_average ε hε T
  refine ⟨t, ht, (torusAverage_le hℓ hu ?_ t fun x a => hle _).trans hε'⟩
  have hb := h.contDiff_form.continuous
  have hφ := h.contDiff_spinor.continuous
  have hf := h.contDiff_function.continuous
  have hi := fun i => (coordCLM i).continuous.comp hφ
  simp only [Cylinder.tripleSq]
  have h0 : Continuous fun y => (φ y).re := hi 0
  have h1 : Continuous fun y => (φ y).imI := hi 1
  have h2 : Continuous fun y => (φ y).imJ := hi 2
  have h3 : Continuous fun y => (φ y).imK := hi 3
  fun_prop

/-- The kernel equations in coordinates. -/
theorem pointwise (y : Fin 3 → ℝ) :
    LinearisedEquations s (scaleDeriv q 1 y) (scaleDeriv q 2 y) (ψ y).re (ψ y).imI (a y) (φ y)
      (b y) (f y) (fun k => frameD q s k φ y) (fun k => frameD q s k b y)
      fun k => frameD q s k f y := by
  obtain ⟨hJ, hK', -⟩ := hm.beta_zero hK y
  exact (linearizationSymbol_torus_eq_zero_iff hqs hq y hJ hK' _ _).1 (h.equation y)

omit h in
/-- The equations of the spinor of the monopole, in the form used here. -/
theorem monopole_pointwise (y : Fin 3 → ℝ) :
    (frameD q s 0 ψ y).re + (a y 0 - s) / 2 * (ψ y).imI = 0 ∧
    (frameD q s 0 ψ y).imI - (a y 0 - s) / 2 * (ψ y).re = 0 ∧
    (frameD q s 1 ψ y).re + (a y 1 - scaleDeriv q 2 y) / 2 * (ψ y).imI +
      (frameD q s 2 ψ y).imI - (a y 2 + scaleDeriv q 1 y) / 2 * (ψ y).re = 0 ∧
    (frameD q s 1 ψ y).imI - (a y 1 - scaleDeriv q 2 y) / 2 * (ψ y).re -
      (frameD q s 2 ψ y).re - (a y 2 + scaleDeriv q 1 y) / 2 * (ψ y).imI = 0 := by
  obtain ⟨e0, e1, e2, e3⟩ := hm.alpha_equations hK y
  simp [spinScalar] at e0 e1 e2 e3
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **The function vanishes.** -/
theorem function_eq_zero (y : Fin 3 → ℝ) : f y = 0 := by
  suffices hu : ∀ z, f z ^ 2 ≤ 0 from pow_eq_zero_iff two_ne_zero |>.1 <|
    le_antisymm (hu y) (sq_nonneg _)
  refine fun z => (eq_zero_of_torusLap_nonneg (s := s) hqs hq hm.period_pos
    (h.contDiff_function.pow 2) (fun z => by simp [h.periodic_function]) (fun z => sq_nonneg _)
    (fun y => torusLap_sq_nonneg hqs hq h.contDiff_function y ?_)
    (h.small_average_of_le (h.contDiff_function.continuous.pow 2) hm.period_pos.le fun z => ?_)
    z).le
  swap
  · simp only [Cylinder.tripleSq]
    linarith [sq_nonneg (φ z).re, sq_nonneg (φ z).imI, sq_nonneg (φ z).imJ, sq_nonneg (φ z).imK,
      Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => sq_nonneg (b z k)]
  obtain ⟨p₀, P₀, p₁, P₁⟩ := monopole_pointwise hm hK y
  obtain ⟨c01, c20, c12⟩ := deriv_frameField_comm (s := s) hqs hq h.contDiff_form y
  obtain ⟨G01, G02, -⟩ := fderiv_scaleDeriv_frameField (s := s) hqs hq y
  have hφ : ∀ i, HasFDerivAt (fun z => coordCLM i (φ z)) (coordCLM i ∘L fderiv ℝ φ y) y := fun i =>
    (coordCLM i).hasFDerivAt.comp y (h.contDiff_spinor.differentiable (by norm_num) y).hasFDerivAt
  have hψ : ∀ i, HasFDerivAt (fun z => coordCLM i (ψ z)) (coordCLM i ∘L fderiv ℝ ψ y) y := fun i =>
    (coordCLM i).hasFDerivAt.comp y
      (hm.contDiff_spinor.differentiable (by norm_num) y).hasFDerivAt
  have hb := hasFDerivAt_pi'.1 (h.contDiff_form.differentiable (by norm_num) y).hasFDerivAt
  have hB := fun k => hasFDerivAt_pi'.1
    (differentiable_frameD (s := s) hqs hq h.contDiff_form k y).hasFDerivAt
  have hT := fun k =>
    (differentiable_frameD (s := s) hqs hq h.contDiff_function k y).hasFDerivAt
  have hg₁ := ((contDiff_scaleDeriv hqs hq 1).differentiable (by simp) y).hasFDerivAt
  have hg₂ := ((contDiff_scaleDeriv hqs hq 2).differentiable (by simp) y).hasFDerivAt
  have t₀ := hasFDerivAt_apply_eq_zero
    ((((((hψ 0).mul (hφ 0)).add ((hψ 1).mul (hφ 1))).mul_const (2⁻¹ : ℝ)).sub
      ((((hB 1 2).sub (hB 2 1)).add (hg₂.mul (hb 1))).sub (hg₁.mul (hb 2)))).add
      ((hT 0).const_mul 2))
    (fun z => by simpa [div_eq_mul_inv] using (h.pointwise hm hK z).form₀) (frameField q s 0 y)
  have t₁ := hasFDerivAt_apply_eq_zero
    ((((((hψ 0).mul (hφ 3)).add ((hψ 1).mul (hφ 2))).mul_const (2⁻¹ : ℝ)).sub
      (((hB 2 0).sub (hB 0 2)).sub ((hb 1).const_mul s))).add ((hT 1).const_mul 2))
    (fun z => by simpa [div_eq_mul_inv] using (h.pointwise hm hK z).form₁) (frameField q s 1 y)
  have t₂ := hasFDerivAt_apply_eq_zero
    ((((((hψ 1).mul (hφ 3)).sub ((hψ 0).mul (hφ 2))).mul_const (2⁻¹ : ℝ)).sub
      (((hB 0 1).sub (hB 1 0)).sub ((hb 2).const_mul s))).add ((hT 2).const_mul 2))
    (fun z => by simpa [div_eq_mul_inv] using (h.pointwise hm hK z).form₂) (frameField q s 2 y)
  have key := LinearisedEquations.function_laplacian (h.pointwise hm hK y)
    (dp := fun k => (frameD q s k ψ y).re) (dP := fun k => (frameD q s k ψ y).imI)
    (B := fun l k => frameD q s l (frameD q s k b) y)
    (T := fun l k => frameD q s l (frameD q s k f) y)
    (G := fun l k => frameD q s l (scaleDeriv q k) y) p₀ P₀ p₁ P₁
    (fun i => by simpa using congrFun c01 i) (fun i => by simpa using congrFun c20 i)
    (fun i => by simpa using congrFun c12 i) G01 G02
    (by simp [frameD] at t₀ ⊢; linarith) (by simp [frameD] at t₁ ⊢; linarith)
    (by simp [frameD] at t₂ ⊢; linarith)
  rw [key]
  positivity

/-- The derivatives of the function vanish. -/
theorem frameD_function_eq_zero (y : Fin 3 → ℝ) :
    (fun k => frameD q s k f y) = (0 : Fin 3 → ℝ) := by
  funext k
  have hf : f = fun _ => (0 : ℝ) := funext (h.function_eq_zero hm hK)
  simp [hf, frameD]

/-- The kernel equations with the function removed. -/
theorem pointwise_function_zero (y : Fin 3 → ℝ) :
    LinearisedEquations s (scaleDeriv q 1 y) (scaleDeriv q 2 y) (ψ y).re (ψ y).imI (a y) (φ y)
      (b y) 0 (fun k => frameD q s k φ y) (fun k => frameD q s k b y) 0 := by
  have e := h.pointwise hm hK y
  rwa [h.function_eq_zero hm hK, h.frameD_function_eq_zero hm hK] at e

/-- **The component along the core vanishes.** -/
theorem core_eq_zero (y : Fin 3 → ℝ) : b y 0 = 0 := by
  suffices hu : ∀ z, b z 0 ^ 2 ≤ 0 from pow_eq_zero_iff two_ne_zero |>.1 <|
    le_antisymm (hu y) (sq_nonneg _)
  have hc : ContDiff ℝ 2 fun z => b z 0 := (contDiff_pi.1 h.contDiff_form) 0
  refine fun z => (eq_zero_of_torusLap_nonneg (s := s) hqs hq hm.period_pos (hc.pow 2)
    (fun z => by simp [h.periodic_form]) (fun z => sq_nonneg _)
    (fun y => torusLap_sq_nonneg hqs hq hc y ?_)
    (h.small_average_of_le (hc.continuous.pow 2) hm.period_pos.le fun z => ?_) z).le
  swap
  · simp only [Cylinder.tripleSq, Fin.sum_univ_three]
    linarith [sq_nonneg (φ z).re, sq_nonneg (φ z).imI, sq_nonneg (φ z).imJ, sq_nonneg (φ z).imK,
      sq_nonneg (b z 1), sq_nonneg (b z 2), sq_nonneg (f z)]
  obtain ⟨p₀, P₀, p₁, P₁⟩ := monopole_pointwise hm hK y
  obtain ⟨c01, c20, -⟩ := deriv_frameField_comm (s := s) hqs hq h.contDiff_form y
  obtain ⟨G01, G02, -⟩ := fderiv_scaleDeriv_frameField (s := s) hqs hq y
  have hφ : ∀ i, HasFDerivAt (fun z => coordCLM i (φ z)) (coordCLM i ∘L fderiv ℝ φ y) y := fun i =>
    (coordCLM i).hasFDerivAt.comp y (h.contDiff_spinor.differentiable (by norm_num) y).hasFDerivAt
  have hψ : ∀ i, HasFDerivAt (fun z => coordCLM i (ψ z)) (coordCLM i ∘L fderiv ℝ ψ y) y := fun i =>
    (coordCLM i).hasFDerivAt.comp y
      (hm.contDiff_spinor.differentiable (by norm_num) y).hasFDerivAt
  have hb := hasFDerivAt_pi'.1 (h.contDiff_form.differentiable (by norm_num) y).hasFDerivAt
  have hB := fun k => hasFDerivAt_pi'.1
    (differentiable_frameD (s := s) hqs hq h.contDiff_form k y).hasFDerivAt
  have hg₁ := ((contDiff_scaleDeriv hqs hq 1).differentiable (by simp) y).hasFDerivAt
  have hg₂ := ((contDiff_scaleDeriv hqs hq 2).differentiable (by simp) y).hasFDerivAt
  have t := hasFDerivAt_apply_eq_zero
    ((((((hB 0 0).add (hB 1 1)).add (hB 2 2)).sub (hg₁.mul (hb 1))).sub
      (hg₂.mul (hb 2))).const_mul (-2) |>.sub (((hψ 1).mul (hφ 0)).sub ((hψ 0).mul (hφ 1))))
    (fun z => by simpa using (h.pointwise_function_zero hm hK z).function) (frameField q s 0 y)
  have t₁ := hasFDerivAt_apply_eq_zero
    (((((hψ 1).mul (hφ 3)).sub ((hψ 0).mul (hφ 2))).mul_const (2⁻¹ : ℝ)).sub
      (((hB 0 1).sub (hB 1 0)).sub ((hb 2).const_mul s)))
    (fun z => by simpa [div_eq_mul_inv] using (h.pointwise_function_zero hm hK z).form₂)
    (frameField q s 1 y)
  have t₂ := hasFDerivAt_apply_eq_zero
    (((((hψ 0).mul (hφ 3)).add ((hψ 1).mul (hφ 2))).mul_const (2⁻¹ : ℝ)).sub
      (((hB 2 0).sub (hB 0 2)).sub ((hb 1).const_mul s)))
    (fun z => by simpa [div_eq_mul_inv] using (h.pointwise_function_zero hm hK z).form₁)
    (frameField q s 2 y)
  have key := LinearisedEquations.core_laplacian (h.pointwise_function_zero hm hK y)
    (dp := fun k => (frameD q s k ψ y).re) (dP := fun k => (frameD q s k ψ y).imI)
    (B := fun l k => frameD q s l (frameD q s k b) y)
    (G := fun l k => frameD q s l (scaleDeriv q k) y) p₀ P₀ p₁ P₁
    (fun i => by simpa using congrFun c01 i) (fun i => by simpa using congrFun c20 i) G01 G02
    (by simp [frameD] at t ⊢; linarith) (by simp [frameD] at t₁ ⊢; linarith)
    (by simp [frameD] at t₂ ⊢; linarith)
  have hbd := h.contDiff_form.differentiable (by norm_num)
  have e1 : ∀ k, frameD q s k (fun z => b z 0) = fun z => frameD q s k b z 0 := fun k =>
    funext fun z => frameD_component (hbd z) k 0
  simp only [e1, frameD_component (differentiable_frameD hqs hq h.contDiff_form _ _)]
  rw [key]
  positivity

/-- The derivatives of the component along the core vanish. -/
theorem frameD_core_eq_zero (y : Fin 3 → ℝ) (k : Fin 3) : frameD q s k b y 0 = 0 := by
  rw [← frameD_component (h.contDiff_form.differentiable (by norm_num) y),
    show (fun z => b z 0) = fun _ => (0 : ℝ) from funext (h.core_eq_zero hm hK)]
  simp [frameD]

/-- **The part `β` vanishes.** -/
theorem beta_eq_zero (y : Fin 3 → ℝ) : (φ y).imJ = 0 ∧ (φ y).imK = 0 := by
  have hc := h.contDiff_spinor
  suffices hu : ∀ z, coordCLM 2 (φ z) ^ 2 + coordCLM 3 (φ z) ^ 2 ≤ 0 by
    have := hu y
    simp at this
    exact ⟨by nlinarith, by nlinarith⟩
  have hu2 : ContDiff ℝ 2 fun z => coordCLM 2 (φ z) ^ 2 + coordCLM 3 (φ z) ^ 2 :=
    (((coordCLM 2).contDiff.comp hc).pow 2).add (((coordCLM 3).contDiff.comp hc).pow 2)
  refine fun z => (eq_zero_of_torusLap_nonneg (s := s) hqs hq hm.period_pos hu2
    (fun z => by simp [h.periodic_spinor]) (fun z => add_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun y => ?_) (h.small_average_of_le hu2.continuous hm.period_pos.le fun z => ?_) z).le
  swap
  · simp only [Cylinder.tripleSq, Fin.sum_univ_three, coordCLM_two, coordCLM_three]
    linarith [sq_nonneg (φ z).re, sq_nonneg (φ z).imI, sq_nonneg (b z 0), sq_nonneg (b z 1),
      sq_nonneg (b z 2), sq_nonneg (f z)]
  obtain ⟨p₀, P₀, -, -⟩ := monopole_pointwise hm hK y
  obtain ⟨c01, c20, c12⟩ := deriv_frameField_comm (s := s) hqs hq hc y
  obtain ⟨G01, G02, GK⟩ := fderiv_scaleDeriv_frameField (s := s) hqs hq y
  obtain ⟨-, f₀, f₁, f₂⟩ := hm.pointwise y
  obtain ⟨hJ, hK', -⟩ := hm.beta_zero hK y
  simp [hJ, hK'] at f₀ f₁ f₂
  have hφ : ∀ i, HasFDerivAt (fun z => coordCLM i (φ z)) (coordCLM i ∘L fderiv ℝ φ y) y := fun i =>
    (coordCLM i).hasFDerivAt.comp y (hc.differentiable (by norm_num) y).hasFDerivAt
  have hψ : ∀ i, HasFDerivAt (fun z => coordCLM i (ψ z)) (coordCLM i ∘L fderiv ℝ ψ y) y := fun i =>
    (coordCLM i).hasFDerivAt.comp y
      (hm.contDiff_spinor.differentiable (by norm_num) y).hasFDerivAt
  have hS : ∀ (i : Fin 4) k, HasFDerivAt (fun z => coordCLM i (frameD q s k φ z)) _ y := fun i k =>
    (coordCLM i).hasFDerivAt.comp y (differentiable_frameD (s := s) hqs hq hc k y).hasFDerivAt
  have hb := hasFDerivAt_pi'.1 (h.contDiff_form.differentiable (by norm_num) y).hasFDerivAt
  have ha := hasFDerivAt_pi'.1 (hm.contDiff_gauge.differentiable (by norm_num) y).hasFDerivAt
  have hsp : ∀ k, HasFDerivAt (fun z => spinScalar q s z k)
      (fderiv ℝ (fun z => spinScalar q s z k) y) y := fun k => by
    refine DifferentiableAt.hasFDerivAt ?_
    have h1 := (contDiff_scaleDeriv hqs hq 1).differentiable (by simp) y
    have h2 := (contDiff_scaleDeriv hqs hq 2).differentiable (by simp) y
    fin_cases k
    exacts [differentiableAt_const s, h2, h1.neg]
  have hA := fun k => ((ha k).sub (hsp k)).mul_const (2⁻¹ : ℝ)
  have hB' := fun k => ((ha k).add (hsp k)).mul_const (2⁻¹ : ℝ)
  have R₁ := fun k => (hS 0 k).add ((hA k).mul (hφ 1))
  have I₁ := fun k => (hS 1 k).sub ((hA k).mul (hφ 0))
  have J₁ := fun k => (hS 2 k).sub ((hB' k).mul (hφ 3))
  have K₁ := fun k => (hS 3 k).add ((hB' k).mul (hφ 2))
  have e : ∀ z, _ := fun z => h.pointwise_function_zero hm hK z
  have hz0 := h.core_eq_zero hm hK
  have t0 := hasFDerivAt_apply_eq_zero (((I₁ 0).neg.sub (J₁ 1)).sub (K₁ 2)) fun z => by
    simpa [diracSum, div_eq_mul_inv, spinScalar, hz0] using (e z).spinor₀
  have t1 := hasFDerivAt_apply_eq_zero (((R₁ 0).add (K₁ 1)).sub (J₁ 2)) fun z => by
    simpa [diracSum, div_eq_mul_inv, spinScalar, hz0] using (e z).spinor₁
  have t2 := hasFDerivAt_apply_eq_zero ((((K₁ 0).neg.add (R₁ 1)).add (I₁ 2)).sub
      ((((hb 2).mul (hψ 0)).sub ((hb 1).mul (hψ 1))).mul_const (2⁻¹ : ℝ))) fun z => by
    simpa [diracSum, div_eq_mul_inv, spinScalar, hz0, sub_eq_zero] using (e z).spinor₂
  have t3 := hasFDerivAt_apply_eq_zero ((((J₁ 0).sub (I₁ 1)).add (R₁ 2)).add
      ((((hb 1).mul (hψ 0)).add ((hb 2).mul (hψ 1))).mul_const (2⁻¹ : ℝ))) fun z => by
    have := (e z).spinor₃
    simp [diracSum, div_eq_mul_inv, spinScalar] at this ⊢
    linarith
  have key := LinearisedEquations.beta_laplacian (e y)
    (r := r) (K := gaussCurvature q (coreDistSq y))
    (dp := fun k => (frameD q s k ψ y).re) (dP := fun k => (frameD q s k ψ y).imI)
    (A := fun l k => frameD q s l a y k) (S := fun l k => frameD q s l (frameD q s k φ) y)
    (G := fun l k => frameD q s l (fun z => spinScalar q s z k) y) (hz0 y)
    (fun l => h.frameD_core_eq_zero hm hK y l) p₀ P₀ f₀ f₁ f₂ c01 c20 c12
    (fun l => by simp [frameD, spinScalar]) (by simpa [spinScalar] using G02)
    (by
      simp only [spinScalar, frameD, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [fderiv_fun_neg, neg_apply]
      simpa [frameD] using G01)
    (by
      simp [spinScalar, frameD, fderiv_fun_neg] at GK ⊢
      linarith)
    (fun l => by
      have u0 := t0 (frameField q s l y)
      have u1 := t1 (frameField q s l y)
      have u2 := t2 (frameField q s l y)
      have u3 := t3 (frameField q s l y)
      simp [spinScalar] at u0 u1 u2 u3
      simp [diracSum, spinScalar, frameD]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
  have hsq := fun k => frameD_sq_add_sq (s := s) hqs hq hc (coordCLM 2) (coordCLM 3) y k
  have hK2 := hK _ (coreDistSq_nonneg y)
  have hcov : 0 ≤ ∑ k, Cylinder.betaSq (torusCovDeriv (a y k)
      (![s, scaleDeriv q 2 y, -scaleDeriv q 1 y] k) (φ y) (frameD q s k φ y)) :=
    Finset.sum_nonneg fun k _ => by unfold Cylinder.betaSq; positivity
  have hpot : 0 ≤ (((ψ y).re ^ 2 + (ψ y).imI ^ 2) / 8 + r / 2 +
      gaussCurvature q (coreDistSq y)) * Cylinder.betaSq (φ y) :=
    mul_nonneg (by nlinarith) (by unfold Cylinder.betaSq; positivity)
  simp only [torusLap, (hsq _).1, (hsq _).2]
  simp only [coordCLM_two, coordCLM_three, Fin.sum_univ_three] at key hcov ⊢
  linarith

end IsLinearisedSolution

end SeibergWitten.SolidTorus

end
