/-
Monopoles on a flat neck as two sections of one line bundle, and their second order equations.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.NeckConvergence.AxisConnection

/-!
# The equations on a flat neck

On the neck `|x₂| < ℓ` of flat three-space, perturbed by `r ⋆ dx₀`, a spinor is a pair `α`, `β` of
complex functions which see the gauge field `a` through one connection `a / 2`.  Both are then
solutions of covariant Laplace equations with real potentials, so `|α|²`, `|β|²` and the squares
of their derivatives satisfy differential inequalities whose constants depend only on `r` and a
bound of the spinor.

## Main definitions and results

* `SeibergWitten.Cylinder.IsNeckMonopole`: smooth solutions with periodic `|α|²` and `|β|²`.
* `SeibergWitten.Cylinder.IsNeckMonopole.laplacian_alphaSq`,
  `SeibergWitten.Cylinder.IsNeckMonopole.laplacian_betaSq`: their Laplacians.
* `SeibergWitten.Cylinder.IsNeckMonopole.covSq_alpha_ge`,
  `SeibergWitten.Cylinder.IsNeckMonopole.covSq_beta_ge`: those of the derivatives.
-/

open scoped Manifold Topology ContDiff ComplexConjugate Quaternion
open Set Filter Complex Manifold

noncomputable section

namespace SeibergWitten.Cylinder

/-- The part `α` of a spinor as a complex number. -/
def spinorAlpha : ℍ[ℝ] →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => ⟨q.re, q.imI⟩
      map_add' := fun p q => by apply Complex.ext <;> simp
      map_smul' := fun c q => by apply Complex.ext <;> simp }

/-- The part `β` of a spinor as a complex number, conjugated to have the same connection. -/
def spinorBeta : ℍ[ℝ] →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => ⟨q.imJ, -q.imK⟩
      map_add' := fun p q => by apply Complex.ext <;> simp [add_comm]
      map_smul' := fun c q => by apply Complex.ext <;> simp }

@[simp] theorem spinorAlpha_re (q : ℍ[ℝ]) : (spinorAlpha q).re = q.re := rfl

@[simp] theorem spinorAlpha_im (q : ℍ[ℝ]) : (spinorAlpha q).im = q.imI := rfl

@[simp] theorem spinorBeta_re (q : ℍ[ℝ]) : (spinorBeta q).re = q.imJ := rfl

@[simp] theorem spinorBeta_im (q : ℍ[ℝ]) : (spinorBeta q).im = -q.imK := rfl

/-- The squares of the parts. -/
theorem normSq_spinorAlpha (q : ℍ[ℝ]) : normSq (spinorAlpha q) = alphaSq q := by
  simp [normSq_apply, alphaSq]; ring

/-- The squares of the parts. -/
theorem normSq_spinorBeta (q : ℍ[ℝ]) : normSq (spinorBeta q) = betaSq q := by
  simp [normSq_apply, betaSq]; ring

variable {r ℓ M : ℝ} {Lat : Set (Fin 3 → ℝ)} {ψ : (Fin 3 → ℝ) → ℍ[ℝ]}
  {a : (Fin 3 → ℝ) → Fin 3 → ℝ}

/-- The connection on both parts. -/
def halfForm (a : (Fin 3 → ℝ) → Fin 3 → ℝ) (y : Fin 3 → ℝ) (k : Fin 3) : ℝ := a y k / 2

/-- A smooth solution on the neck `|x₂| < ℓ` of the equations in coordinates, with periodic
squares of the two parts. -/
structure IsNeckMonopole (r ℓ : ℝ) (Lat : Set (Fin 3 → ℝ)) (ψ : (Fin 3 → ℝ) → ℍ[ℝ])
    (a : (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop where
  /-- The spinor is smooth. -/
  smooth_spinor : ContDiff ℝ ∞ ψ
  /-- The gauge field is smooth. -/
  smooth_form : ContDiff ℝ ∞ a
  /-- The squares of the parts are periodic. -/
  periodic : ∀ l ∈ Lat, l 2 = 0 → ∀ y,
    alphaSq (ψ (y + l)) = alphaSq (ψ y) ∧ betaSq (ψ (y + l)) = betaSq (ψ y)
  /-- The Dirac equation. -/
  dirac : ∀ y : Fin 3 → ℝ, |y 2| < ℓ → ∀ D : Fin 3 → ℍ[ℝ],
    (∀ k, D k = covDeriv (a y k) (ψ y) (axisDeriv k ψ y)) →
      -(D 0).imI - (D 1).imJ - (D 2).imK = 0 ∧ (D 0).re + (D 1).imK - (D 2).imJ = 0 ∧
      -(D 0).imK + (D 1).re + (D 2).imI = 0 ∧ (D 0).imJ - (D 1).imI + (D 2).re = 0
  /-- The curvature equation. -/
  curvature : ∀ y : Fin 3 → ℝ, |y 2| < ℓ →
    axisDeriv 1 a y 2 - axisDeriv 2 a y 1 = (alphaSq (ψ y) - betaSq (ψ y)) / 4 - r ∧
    axisDeriv 2 a y 0 - axisDeriv 0 a y 2 = ((ψ y).imI * (ψ y).imJ + (ψ y).re * (ψ y).imK) / 2 ∧
    axisDeriv 0 a y 1 - axisDeriv 1 a y 0 = ((ψ y).imI * (ψ y).imK - (ψ y).re * (ψ y).imJ) / 2

/-- Monopoles of the frame model on the neck. -/
theorem IsNeckMonopole.of_seibergWittenAt
    {η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ x : Fin 3 → ℝ, |x 2| < ℓ → ∀ k,
      η x ![stdFrame (k + 1) x, stdFrame (k + 2) x] = r * coordVec 0 k)
    (hψ : ContDiff ℝ ∞ ψ) (ha : ContDiff ℝ ∞ a)
    (hsw : ∀ x : Fin 3 → ℝ, |x 2| < ℓ → seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η x
      ((ψ x, a x), fun i => (fderiv ℝ ψ x (coordVec i), fderiv ℝ a x (coordVec i))) = 0)
    (hper : ∀ l ∈ Lat, l 2 = 0 → ∀ y,
      alphaSq (ψ (y + l)) = alphaSq (ψ y) ∧ betaSq (ψ (y + l)) = betaSq (ψ y)) :
    IsNeckMonopole r ℓ Lat ψ a := by
  refine ⟨hψ, ha, hper, fun y hy D hD => ?_, fun y hy => ?_⟩
  · have h := ((seibergWittenAt_flat_eq_zero_iff y (hη y hy) (ψ y) (a y)
      (fun i => fderiv ℝ ψ y (coordVec i)) fun i => fderiv ℝ a y (coordVec i)).1 (hsw y hy)).1
    simp only [hD, axisDeriv]
    exact h
  · obtain ⟨h0, h1, h2⟩ := ((seibergWittenAt_flat_eq_zero_iff y (hη y hy) (ψ y) (a y)
      (fun i => fderiv ℝ ψ y (coordVec i)) fun i => fderiv ℝ a y (coordVec i)).1 (hsw y hy)).2
    refine ⟨?_, h1, h2⟩
    unfold alphaSq betaSq axisDeriv
    linarith

/-- The covariant derivatives of the parts are those of the spinor. -/
theorem covAxis_spinor (hψ : Differentiable ℝ ψ) (k : Fin 3) (y : Fin 3 → ℝ) :
    covAxis (halfForm a) k (fun z => spinorAlpha (ψ z)) y =
      spinorAlpha (covDeriv (a y k) (ψ y) (axisDeriv k ψ y)) ∧
    covAxis (halfForm a) k (fun z => spinorBeta (ψ z)) y =
      spinorBeta (covDeriv (a y k) (ψ y) (axisDeriv k ψ y)) := by
  have e : ∀ c (p d : ℍ[ℝ]), (covDeriv c p d).re = d.re + c / 2 * p.imI ∧
      (covDeriv c p d).imI = d.imI - c / 2 * p.re ∧
      (covDeriv c p d).imJ = d.imJ - c / 2 * p.imK ∧
      (covDeriv c p d).imK = d.imK + c / 2 * p.imJ := fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
  simp only [covAxis, axisDeriv_clm _ hψ]
  constructor <;> apply Complex.ext <;> simp [halfForm, e]
  ring

/-- The curl is antisymmetric. -/
theorem axisCurl_swap {A : (Fin 3 → ℝ) → Fin 3 → ℝ} (l k : Fin 3) :
    axisCurl A k l = fun y => -axisCurl A l k y := by
  funext y
  simp [axisCurl]

namespace IsNeckMonopole

variable (h : IsNeckMonopole r ℓ Lat ψ a)
include h

/-- The connection is smooth. -/
theorem smooth_halfForm : ContDiff ℝ ∞ (halfForm a) :=
  contDiff_pi.2 fun k => ((contDiff_apply ℝ ℝ k).comp h.smooth_form).div_const 2

/-- The part `α` is smooth. -/
theorem smooth_alpha : ContDiff ℝ ∞ fun z => spinorAlpha (ψ z) :=
  spinorAlpha.contDiff.comp h.smooth_spinor

/-- The part `β` is smooth. -/
theorem smooth_beta : ContDiff ℝ ∞ fun z => spinorBeta (ψ z) :=
  spinorBeta.contDiff.comp h.smooth_spinor

/-- The Dirac equation on the parts. -/
theorem dirac_parts {y : Fin 3 → ℝ} (hy : |y 2| < ℓ) :
    covAxis (halfForm a) 0 (fun z => spinorAlpha (ψ z)) y =
      1 * covAxis (halfForm a) 2 (fun z => spinorBeta (ψ z)) y +
        -I * covAxis (halfForm a) 1 (fun z => spinorBeta (ψ z)) y ∧
    covAxis (halfForm a) 1 (fun z => spinorAlpha (ψ z)) y =
      I * covAxis (halfForm a) 2 (fun z => spinorAlpha (ψ z)) y +
        I * covAxis (halfForm a) 0 (fun z => spinorBeta (ψ z)) y := by
  have hd := h.smooth_spinor.differentiable (by simp)
  obtain ⟨e0, e1, e2, e3⟩ := h.dirac y hy _ fun k => rfl
  simp only [(covAxis_spinor hd _ y).1, (covAxis_spinor hd _ y).2]
  constructor <;> apply Complex.ext <;> simp <;> linarith

/-- The curvature equation on the connection. -/
theorem curl_eq {y : Fin 3 → ℝ} (hy : |y 2| < ℓ) :
    axisCurl (halfForm a) 1 2 y =
      ((normSq (spinorAlpha (ψ y)) - normSq (spinorBeta (ψ y))) / 4 - r) / 2 ∧
    axisCurl (halfForm a) 2 0 y = (spinorAlpha (ψ y) * conj (spinorBeta (ψ y))).im / 4 ∧
    axisCurl (halfForm a) 0 1 y = -(spinorAlpha (ψ y) * conj (spinorBeta (ψ y))).re / 4 := by
  obtain ⟨h0, h1, h2⟩ := h.curvature y hy
  have had : Differentiable ℝ a := h.smooth_form.differentiable (by simp)
  have hh : ∀ l k, axisDeriv l (fun z => halfForm a z k) y = axisDeriv l a y k / 2 := fun l k => by
    have e := congrFun (axisDeriv_clm
      ((1 / 2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k) had l) y
    simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul] at e
    rw [show (fun z => halfForm a z k) = fun z => 1 / 2 * a z k from
      funext fun z => by rw [halfForm]; ring, e]
    ring
  simp only [axisCurl, hh, normSq_spinorAlpha, normSq_spinorBeta]
  refine ⟨by linarith, ?_, ?_⟩ <;> simp <;> linarith

omit h in
/-- Near a point of the neck every point is on the neck. -/
theorem eventually_mem_neck {y : Fin 3 → ℝ} (hy : |y 2| < ℓ) :
    ∀ᶠ z : Fin 3 → ℝ in 𝓝 y, |z 2| < ℓ :=
  ((continuous_apply 2).abs.tendsto y).eventually (gt_mem_nhds hy)

omit h in
/-- The derivative of a combination with constant coefficients. -/
theorem covAxis_combination {A : (Fin 3 → ℝ) → Fin 3 → ℝ} {u v : (Fin 3 → ℝ) → ℂ}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (c d : ℂ) (k : Fin 3) :
    covAxis A k (fun z => c * u z + d * v z) =
      fun z => c * covAxis A k u z + d * covAxis A k v z := by
  rw [covAxis_add (hu.const_mul c) (hv.const_mul d), covAxis_mul (differentiable_const c) hu,
    covAxis_mul (differentiable_const d) hv, axisDeriv_const, axisDeriv_const]
  simp

/-- **The second order equations.** -/
theorem covLap_parts {y : Fin 3 → ℝ} (hy : |y 2| < ℓ) :
    covLap (halfForm a) (fun z => spinorAlpha (ψ z)) y =
      (((alphaSq (ψ y) + betaSq (ψ y)) / 8 - r / 2 : ℝ) : ℂ) * spinorAlpha (ψ y) ∧
    covLap (halfForm a) (fun z => spinorBeta (ψ z)) y =
      (((alphaSq (ψ y) + betaSq (ψ y)) / 8 + r / 2 : ℝ) : ℂ) * spinorBeta (ψ y) := by
  set A := halfForm a
  set u : (Fin 3 → ℝ) → ℂ := fun z => spinorAlpha (ψ z)
  set v : (Fin 3 → ℝ) → ℂ := fun z => spinorBeta (ψ z)
  have hA := h.smooth_halfForm
  have du := fun k => (contDiff_covAxis hA h.smooth_alpha k).differentiable
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have dv := fun k => (contDiff_covAxis hA h.smooth_beta k).differentiable
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hev : ∀ᶠ z in 𝓝 y, covAxis A 0 u z = 1 * covAxis A 2 v z + -I * covAxis A 1 v z ∧
      covAxis A 1 u z = I * covAxis A 2 u z + I * covAxis A 0 v z :=
    (eventually_mem_neck hy).mono fun z hz => h.dirac_parts hz
  -- the three second derivatives of each part
  have a0 : covAxis A 0 (covAxis A 0 u) y =
      1 * covAxis A 0 (covAxis A 2 v) y + -I * covAxis A 0 (covAxis A 1 v) y := by
    rw [covAxis_congr (v := fun z => 1 * covAxis A 2 v z + -I * covAxis A 1 v z)
      (hev.mono fun z hz => hz.1), covAxis_combination (dv 2) (dv 1)]
  have a1 : covAxis A 1 (covAxis A 1 u) y =
      I * covAxis A 1 (covAxis A 2 u) y + I * covAxis A 1 (covAxis A 0 v) y := by
    rw [covAxis_congr (v := fun z => I * covAxis A 2 u z + I * covAxis A 0 v z)
      (hev.mono fun z hz => hz.2), covAxis_combination (du 2) (dv 0)]
  have a2 : covAxis A 2 (covAxis A 2 u) y =
      -I * covAxis A 2 (covAxis A 1 u) y + -1 * covAxis A 2 (covAxis A 0 v) y := by
    rw [covAxis_congr (v := fun z => -I * covAxis A 1 u z + -1 * covAxis A 0 v z)
      (hev.mono fun z hz => by
        linear_combination I * hz.2 + (covAxis A 2 u z + covAxis A 0 v z) * Complex.I_mul_I),
      covAxis_combination (du 1) (dv 0)]
  have b0 : covAxis A 0 (covAxis A 0 v) y =
      -I * covAxis A 0 (covAxis A 1 u) y + -1 * covAxis A 0 (covAxis A 2 u) y := by
    rw [covAxis_congr (v := fun z => -I * covAxis A 1 u z + -1 * covAxis A 2 u z)
      (hev.mono fun z hz => by
        linear_combination I * hz.2 + (covAxis A 2 u z + covAxis A 0 v z) * Complex.I_mul_I),
      covAxis_combination (du 1) (du 2)]
  have b1 : covAxis A 1 (covAxis A 1 v) y =
      I * covAxis A 1 (covAxis A 0 u) y + -I * covAxis A 1 (covAxis A 2 v) y := by
    rw [covAxis_congr (v := fun z => I * covAxis A 0 u z + -I * covAxis A 2 v z)
      (hev.mono fun z hz => by
        linear_combination (-I) * hz.1 + covAxis A 1 v z * Complex.I_mul_I),
      covAxis_combination (du 0) (dv 2)]
  have b2 : covAxis A 2 (covAxis A 2 v) y =
      1 * covAxis A 2 (covAxis A 0 u) y + I * covAxis A 2 (covAxis A 1 v) y := by
    rw [covAxis_congr (v := fun z => 1 * covAxis A 0 u z + I * covAxis A 1 v z)
      (hev.mono fun z hz => by linear_combination -hz.1),
      covAxis_combination (du 0) (dv 1)]
  have cu := fun l k => congrFun (covAxis_comm hA h.smooth_alpha l k) y
  have cv := fun l k => congrFun (covAxis_comm hA h.smooth_beta l k) y
  obtain ⟨f12, f20, f01⟩ := h.curl_eq hy
  simp only [covLap, Fin.sum_univ_three]
  rw [a0, a1, a2, b0, b1, b2]
  constructor
  · rw [cv 0 2, cv 0 1, cu 1 2]
    simp only [congrFun (axisCurl_swap (A := A) 2 0) y, A]
    rw [f12, f20, f01]
    apply Complex.ext <;> simp [u, v, normSq_apply, alphaSq, betaSq, pow_two] <;> ring
  · rw [cu 0 1, cu 0 2, cv 1 2]
    simp only [congrFun (axisCurl_swap (A := A) 2 0) y, A]
    rw [f12, f20, f01]
    apply Complex.ext <;> simp [u, v, normSq_apply, alphaSq, betaSq, pow_two] <;> ring

/-- The Laplacian of `|α|²`. -/
theorem laplacian_alphaSq {y : Fin 3 → ℝ} (hy : |y 2| < ℓ) :
    ∑ k, axisDeriv k (axisDeriv k fun z => alphaSq (ψ z)) y =
      2 * (covSq (halfForm a) (fun z => spinorAlpha (ψ z)) y +
        ((alphaSq (ψ y) + betaSq (ψ y)) / 8 - r / 2) * alphaSq (ψ y)) := by
  simp only [← normSq_spinorAlpha]
  rw [sum_axisDeriv_normSq h.smooth_halfForm h.smooth_alpha, (h.covLap_parts hy).1]
  simp [normSq_apply, alphaSq, pow_two]
  ring

/-- The Laplacian of `|β|²`. -/
theorem laplacian_betaSq {y : Fin 3 → ℝ} (hy : |y 2| < ℓ) :
    ∑ k, axisDeriv k (axisDeriv k fun z => betaSq (ψ z)) y =
      2 * (covSq (halfForm a) (fun z => spinorBeta (ψ z)) y +
        ((alphaSq (ψ y) + betaSq (ψ y)) / 8 + r / 2) * betaSq (ψ y)) := by
  simp only [← normSq_spinorBeta]
  rw [sum_axisDeriv_normSq h.smooth_halfForm h.smooth_beta, (h.covLap_parts hy).2]
  simp [normSq_apply, betaSq, pow_two]
  ring

/-- The squares of the parts are smooth. -/
theorem smooth_squares :
    ContDiff ℝ ∞ (fun z => alphaSq (ψ z)) ∧ ContDiff ℝ ∞ (fun z => betaSq (ψ z)) := by
  have hu := h.smooth_alpha
  have hv := h.smooth_beta
  simp only [← normSq_spinorAlpha, ← normSq_spinorBeta, normSq_apply]
  exact ⟨((reCLM.contDiff.comp hu).mul (reCLM.contDiff.comp hu)).add
      ((imCLM.contDiff.comp hu).mul (imCLM.contDiff.comp hu)),
    ((reCLM.contDiff.comp hv).mul (reCLM.contDiff.comp hv)).add
      ((imCLM.contDiff.comp hv).mul (imCLM.contDiff.comp hv))⟩

/-- The squares of the derivatives are periodic on the neck. -/
theorem covSq_periodic {l : Fin 3 → ℝ} (hl : l ∈ Lat) (hl2 : l 2 = 0) {y : Fin 3 → ℝ}
    (hy : |y 2| < ℓ) :
    covSq (halfForm a) (fun z => spinorAlpha (ψ z)) (y + l) =
        covSq (halfForm a) (fun z => spinorAlpha (ψ z)) y ∧
      covSq (halfForm a) (fun z => spinorBeta (ψ z)) (y + l) =
        covSq (halfForm a) (fun z => spinorBeta (ψ z)) y := by
  have hy' : |(y + l) 2| < ℓ := by simpa [hl2] using hy
  obtain ⟨ea, eb⟩ := h.periodic l hl hl2 y
  have hp : ∀ f : (Fin 3 → ℝ) → ℝ, (∀ z, f (z + l) = f z) →
      ∑ k, axisDeriv k (axisDeriv k f) (y + l) = ∑ k, axisDeriv k (axisDeriv k f) y := by
    intro f hf
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← axisDeriv_add_right]
    congr 1
    funext z
    rw [← axisDeriv_add_right]
    simp only [hf]
  have h1 := hp (fun z => alphaSq (ψ z)) fun z => (h.periodic l hl hl2 z).1
  have h2 := hp (fun z => betaSq (ψ z)) fun z => (h.periodic l hl hl2 z).2
  rw [h.laplacian_alphaSq hy, h.laplacian_alphaSq hy', ea, eb] at h1
  rw [h.laplacian_betaSq hy, h.laplacian_betaSq hy', ea, eb] at h2
  constructor <;> linarith

variable {y : Fin 3 → ℝ}

/-- The derivatives of the coefficients are bounded by the spinor and its derivatives. -/
theorem abs_deriv_coeff_le (hy : |y 2| < ℓ) (hM : alphaSq (ψ y) + betaSq (ψ y) ≤ M) (j : Fin 3) :
    |axisDeriv j (fun z => (alphaSq (ψ z) + betaSq (ψ z)) / 8) y| ≤
        Real.sqrt M * Real.sqrt (covSq (halfForm a) (fun z => spinorAlpha (ψ z)) y +
          covSq (halfForm a) (fun z => spinorBeta (ψ z)) y) ∧
    ∀ l k, |axisDeriv j (axisCurl (halfForm a) l k) y| ≤
        Real.sqrt M * Real.sqrt (covSq (halfForm a) (fun z => spinorAlpha (ψ z)) y +
          covSq (halfForm a) (fun z => spinorBeta (ψ z)) y) := by
  set A := halfForm a
  set u : (Fin 3 → ℝ) → ℂ := fun z => spinorAlpha (ψ z)
  set v : (Fin 3 → ℝ) → ℂ := fun z => spinorBeta (ψ z)
  set G := covSq A u y + covSq A v y
  have hud : Differentiable ℝ u := h.smooth_alpha.differentiable (by simp)
  have hvd : Differentiable ℝ v := h.smooth_beta.differentiable (by simp)
  have hcvd : Differentiable ℝ fun z => conj (v z) := Complex.conjCLE.differentiable.comp hvd
  set S := Real.sqrt M * Real.sqrt G
  have hS0 : 0 ≤ S := by positivity
  have hun : ‖u y‖ ≤ Real.sqrt M := by
    rw [Complex.norm_def, normSq_spinorAlpha]
    exact Real.sqrt_le_sqrt (le_trans (le_add_of_nonneg_right (by unfold betaSq; positivity)) hM)
  have hvn : ‖v y‖ ≤ Real.sqrt M := by
    rw [Complex.norm_def, normSq_spinorBeta]
    exact Real.sqrt_le_sqrt (le_trans (le_add_of_nonneg_left (by unfold alphaSq; positivity)) hM)
  have hdu : ‖covAxis A j u y‖ ≤ Real.sqrt G := (norm_covAxis_le j y).trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (covSq_nonneg y)))
  have hdv : ‖covAxis A j v y‖ ≤ Real.sqrt G := (norm_covAxis_le j y).trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (covSq_nonneg y)))
  have hsq : ∀ {f : (Fin 3 → ℝ) → ℂ}, Differentiable ℝ f → ‖f y‖ ≤ Real.sqrt M →
      ‖covAxis A j f y‖ ≤ Real.sqrt G → |axisDeriv j (fun z => normSq (f z)) y| ≤ 2 * S := by
    intro f hf h1 h2
    rw [congrFun (axisDeriv_normSq (A := A) hf j) y, abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) two_pos.le
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul h1 h2 (norm_nonneg _) (Real.sqrt_nonneg _)
  have hprod : ‖axisDeriv j (fun z => u z * conj (v z)) y‖ ≤ 2 * S := by
    have he : axisDeriv j (fun z => u z * conj (v z)) y =
        covAxis A j u y * conj (v y) + u y * conj (covAxis A j v y) := by
      rw [axisDeriv_mul hud hcvd, show axisDeriv j (fun z => conj (v z)) = _ from
        axisDeriv_clm (Complex.conjCLE : ℂ →L[ℝ] ℂ) hvd j]
      simp only [covAxis, map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
      simp
      ring
    rw [he, two_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul, Complex.norm_conj]
    · rw [mul_comm]
      exact mul_le_mul hvn hdu (norm_nonneg _) (Real.sqrt_nonneg _)
    · exact mul_le_mul hun hdv (norm_nonneg _) (Real.sqrt_nonneg _)
  have hw := hsq hud hun hdu
  have hb := hsq hvd hvn hdv
  obtain ⟨hwd, hbd⟩ : Differentiable ℝ (fun z => normSq (u z)) ∧
      Differentiable ℝ fun z => normSq (v z) := by
    obtain ⟨h1, h2⟩ := h.smooth_squares
    simp only [u, v, normSq_spinorAlpha, normSq_spinorBeta]
    exact ⟨h1.differentiable (by simp), h2.differentiable (by simp)⟩
  constructor
  · rw [show (fun z => (alphaSq (ψ z) + betaSq (ψ z)) / 8) =
        fun z => 1 / 8 * (normSq (u z) + normSq (v z)) from funext fun z => by
      simp only [u, v, normSq_spinorAlpha, normSq_spinorBeta]; ring,
      axisDeriv_mul (differentiable_const _) (hwd.fun_add hbd), axisDeriv_const,
      axisDeriv_add hwd hbd]
    rw [abs_le] at hw hb ⊢
    constructor <;> linarith
  have hbase : |axisDeriv j (axisCurl A 1 2) y| ≤ S ∧ |axisDeriv j (axisCurl A 2 0) y| ≤ S ∧
      |axisDeriv j (axisCurl A 0 1) y| ≤ S := by
    have hev := eventually_mem_neck hy
    refine ⟨?_, ?_, ?_⟩
    · rw [axisDeriv_congr (g := fun z => 1 / 8 * (normSq (u z) + -1 * normSq (v z)) + -(r / 2))
        (hev.mono fun z hz => (h.curl_eq hz).1.trans (by ring)),
        axisDeriv_add ((hwd.fun_add (hbd.const_mul (-1))).const_mul _) (differentiable_const _),
        axisDeriv_mul (differentiable_const _) (hwd.fun_add (hbd.const_mul (-1))),
        axisDeriv_add hwd (hbd.const_mul (-1)),
        axisDeriv_mul (differentiable_const _) hbd, axisDeriv_const, axisDeriv_const,
        axisDeriv_const]
      rw [abs_le] at hw hb ⊢
      constructor <;> linarith
    · rw [axisDeriv_congr (g := fun z => ((1 / 4 : ℝ) • imCLM) (u z * conj (v z)))
        (hev.mono fun z hz => (h.curl_eq hz).2.1.trans (by simp [u, v]; ring)),
        axisDeriv_clm _ (hud.fun_mul hcvd)]
      have h' := abs_le.1 ((Complex.abs_im_le_norm _).trans hprod)
      rw [abs_le]
      simp only [smul_apply, imCLM_apply, smul_eq_mul]
      constructor <;> linarith
    · rw [axisDeriv_congr (g := fun z => ((-(1 / 4) : ℝ) • reCLM) (u z * conj (v z)))
        (hev.mono fun z hz => (h.curl_eq hz).2.2.trans (by simp [u, v]; ring)),
        axisDeriv_clm _ (hud.fun_mul hcvd)]
      have h' := abs_le.1 ((Complex.abs_re_le_norm _).trans hprod)
      rw [abs_le]
      simp only [smul_apply, reCLM_apply, smul_eq_mul]
      constructor <;> linarith
  have hneg : ∀ l k, axisDeriv j (axisCurl A k l) y = -axisDeriv j (axisCurl A l k) y := by
    intro l k
    rw [axisCurl_swap l k, axisDeriv, axisDeriv, fderiv_fun_neg]
    rfl
  have hdiag : ∀ l, axisDeriv j (axisCurl A l l) y = 0 := fun l => by
    have := hneg l l
    linarith
  obtain ⟨h12, h20, h01⟩ := hbase
  intro l k
  fin_cases l <;> fin_cases k <;>
    first
    | assumption
    | (show |axisDeriv j (axisCurl A _ _) y| ≤ S; rw [hdiag, abs_zero]; exact hS0)
    | (show |axisDeriv j (axisCurl A _ _) y| ≤ S; rw [hneg, abs_neg]; assumption)

/-- The curl is bounded by the spinor. -/
theorem abs_curl_le (hr : 0 < r) (hy : |y 2| < ℓ) (hM : alphaSq (ψ y) + betaSq (ψ y) ≤ M)
    (l k : Fin 3) : |axisCurl (halfForm a) l k y| ≤ M / 4 + r := by
  obtain ⟨f12, f20, f01⟩ := h.curl_eq hy
  rw [normSq_spinorAlpha, normSq_spinorBeta] at f12
  have ha : 0 ≤ alphaSq (ψ y) := by unfold alphaSq; positivity
  have hb : 0 ≤ betaSq (ψ y) := by unfold betaSq; positivity
  have hp : ‖spinorAlpha (ψ y) * conj (spinorBeta (ψ y))‖ ≤ M := by
    rw [norm_mul, Complex.norm_conj]
    have e1 := normSq_eq_norm_sq (spinorAlpha (ψ y))
    have e2 := normSq_eq_norm_sq (spinorBeta (ψ y))
    rw [normSq_spinorAlpha] at e1
    rw [normSq_spinorBeta] at e2
    nlinarith [sq_nonneg (‖spinorAlpha (ψ y)‖ - ‖spinorBeta (ψ y)‖),
      norm_nonneg (spinorAlpha (ψ y)), norm_nonneg (spinorBeta (ψ y))]
  have hre := abs_le.1 ((Complex.abs_re_le_norm _).trans hp)
  have him := abs_le.1 ((Complex.abs_im_le_norm _).trans hp)
  have hbase : |axisCurl (halfForm a) 1 2 y| ≤ M / 4 + r ∧
      |axisCurl (halfForm a) 2 0 y| ≤ M / 4 + r ∧ |axisCurl (halfForm a) 0 1 y| ≤ M / 4 + r := by
    rw [f12, f20, f01, abs_le, abs_le, abs_le]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  obtain ⟨h12, h20, h01⟩ := hbase
  have hneg : ∀ l k, axisCurl (halfForm a) k l y = -axisCurl (halfForm a) l k y := fun l k =>
    congrFun (axisCurl_swap l k) y
  have hdiag : ∀ l, axisCurl (halfForm a) l l y = 0 := fun l => by simp [axisCurl]
  fin_cases l <;> fin_cases k <;>
    first
    | assumption
    | (show |axisCurl (halfForm a) _ _ y| ≤ M / 4 + r; rw [hdiag, abs_zero]; linarith)
    | (show |axisCurl (halfForm a) _ _ y| ≤ M / 4 + r; rw [hneg, abs_neg]; assumption)

/-- The Laplacian of the square of the derivative of `α`. -/
theorem covSq_alpha_ge (hr : 0 < r) (hy : |y 2| < ℓ) (hM : alphaSq (ψ y) + betaSq (ψ y) ≤ M) :
    2 * (∑ k, covSq (halfForm a) (covAxis (halfForm a) k fun z => spinorAlpha (ψ z)) y -
        21 * (M / 4 + r) * covSq (halfForm a) (fun z => spinorAlpha (ψ z)) y -
        12 * (Real.sqrt M * Real.sqrt (covSq (halfForm a) (fun z => spinorAlpha (ψ z)) y +
          covSq (halfForm a) (fun z => spinorBeta (ψ z)) y)) * ‖spinorAlpha (ψ y)‖ *
          Real.sqrt (covSq (halfForm a) (fun z => spinorAlpha (ψ z)) y)) ≤
      ∑ l, axisDeriv l (axisDeriv l (covSq (halfForm a) fun z => spinorAlpha (ψ z))) y := by
  have hN := h.smooth_squares
  refine covSq_laplacian_ge h.smooth_halfForm h.smooth_alpha
    (p := fun z => (alphaSq (ψ z) + betaSq (ψ z)) / 8 + -(r / 2))
    (((hN.1.add hN.2).div_const _).add contDiff_const)
    ((eventually_mem_neck hy).mono fun z hz => (h.covLap_parts hz).1.trans (by push_cast; ring))
    ?_ (h.abs_curl_le hr hy hM) (fun k => ?_) fun l k => (h.abs_deriv_coeff_le hy hM l).2 l k
  · have ha : 0 ≤ alphaSq (ψ y) := by unfold alphaSq; positivity
    have hb : 0 ≤ betaSq (ψ y) := by unfold betaSq; positivity
    rw [abs_le]
    constructor <;> linarith
  · rw [axisDeriv_add (((hN.1.add hN.2).div_const _).differentiable (by simp))
      (differentiable_const _), axisDeriv_const]
    simpa using (h.abs_deriv_coeff_le hy hM k).1

/-- The Laplacian of the square of the derivative of `β`. -/
theorem covSq_beta_ge (hr : 0 < r) (hy : |y 2| < ℓ) (hM : alphaSq (ψ y) + betaSq (ψ y) ≤ M) :
    2 * (∑ k, covSq (halfForm a) (covAxis (halfForm a) k fun z => spinorBeta (ψ z)) y -
        21 * (M / 4 + r) * covSq (halfForm a) (fun z => spinorBeta (ψ z)) y -
        12 * (Real.sqrt M * Real.sqrt (covSq (halfForm a) (fun z => spinorAlpha (ψ z)) y +
          covSq (halfForm a) (fun z => spinorBeta (ψ z)) y)) * ‖spinorBeta (ψ y)‖ *
          Real.sqrt (covSq (halfForm a) (fun z => spinorBeta (ψ z)) y)) ≤
      ∑ l, axisDeriv l (axisDeriv l (covSq (halfForm a) fun z => spinorBeta (ψ z))) y := by
  have hN := h.smooth_squares
  refine covSq_laplacian_ge h.smooth_halfForm h.smooth_beta
    (p := fun z => (alphaSq (ψ z) + betaSq (ψ z)) / 8 + r / 2)
    (((hN.1.add hN.2).div_const _).add contDiff_const)
    ((eventually_mem_neck hy).mono fun z hz => (h.covLap_parts hz).2)
    ?_ (h.abs_curl_le hr hy hM) (fun k => ?_) fun l k => (h.abs_deriv_coeff_le hy hM l).2 l k
  · have ha : 0 ≤ alphaSq (ψ y) := by unfold alphaSq; positivity
    have hb : 0 ≤ betaSq (ψ y) := by unfold betaSq; positivity
    rw [abs_le]
    constructor <;> linarith
  · rw [axisDeriv_add (((hN.1.add hN.2).div_const _).differentiable (by simp))
      (differentiable_const _), axisDeriv_const]
    simpa using (h.abs_deriv_coeff_le hy hM k).1

end IsNeckMonopole

end SeibergWitten.Cylinder
