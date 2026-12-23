/-
The derivatives of the field of a section in a linear tube.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.TubeCoordinates
import Canon.Lemmas.SeibergWitten.VortexEnd.TubeForm
import Canon.Lemmas.SeibergWitten.VortexSurface.PathDeriv

/-!
# The derivatives of the field of a section in a tube

In the flat coordinates of a linear tube the one-form of the section `P exp g` is the gradient of
`g`, turned by a right angle. We express its derivatives by the second derivative of `g`, and those
of the spinor by the derivative of the section.

## Main results

* `SeibergWitten.VortexEnd.inner_tubeForm`: the one-form.
* `SeibergWitten.VortexEnd.abs_inner_pathDeriv_form_le`: its derivatives.
* `SeibergWitten.VortexEnd.pathDeriv_spinor_eq`: the derivatives of the spinor.
-/

open Complex Filter Manifold MonopoleFloer Polynomial FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface Topology
open scoped ComplexConjugate ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexEnd

variable {κ ν ς s ρ k : ℝ} {p : ℝ × ℂ} {g : ℂ → ℂ → ℝ}

/-- **The one-form of a section in a tube** is a rotated gradient. -/
theorem inner_tubeForm (hρ : ρ ≠ 0)
    (hg : DifferentiableAt ℝ (fun c : ℂ × ℂ => g c.1 (ρ * c.2)) (endPoint ν ς s p)) (h : ℍ[ℝ]) :
    ⟪tubeForm ν k ρ (fun b => g (ς * b)) s p, h⟫ =
      -(2 * fderiv ℝ (fun c : ℂ × ℂ => g c.1 (ρ * c.2)) (endPoint ν ς s p)
        (endVector ν ς p.1 (imQ ![1, 0, 0] * h))) - (2 * k + ν) * h.imI := by
  set D := fderiv ℝ (fun c : ℂ × ℂ => g c.1 (ρ * c.2)) (endPoint ν ς s p) with hD
  have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ
  have h1 : HasFDerivAt (fun c : ℂ × ℂ => ((ς * c.1, (ρ : ℂ)⁻¹ * c.2) : ℂ × ℂ))
      (((ς : ℂ) • ContinuousLinearMap.fst ℝ ℂ ℂ).prod
        ((ρ : ℂ)⁻¹ • ContinuousLinearMap.snd ℝ ℂ ℂ)) (flatPoint ν ρ s p) :=
    (hasFDerivAt_fst.const_mul (ς : ℂ)).prodMk (hasFDerivAt_snd.const_mul (ρ : ℂ)⁻¹)
  have h2 : ((ς * (flatPoint ν ρ s p).1, (ρ : ℂ)⁻¹ * (flatPoint ν ρ s p).2) : ℂ × ℂ) =
      endPoint ν ς s p := by
    rw [flatPoint, endPoint, mul_assoc, inv_mul_cancel_left₀ hρ']
  have h3 := (HasFDerivAt.comp (flatPoint ν ρ s p)
    (f := fun c : ℂ × ℂ => ((ς * c.1, (ρ : ℂ)⁻¹ * c.2) : ℂ × ℂ)) (h2 ▸ hg.hasFDerivAt)
      h1).congr_of_eventuallyEq (f₁ := fun c : ℂ × ℂ => g (ς * c.1) c.2) (.of_forall fun c => by
        simp only [Function.comp_apply, mul_inv_cancel_left₀ hρ'])
  have h4 := tubeForm_eq (k := k) (g := fun b => g (ς * b)) h3.differentiableAt
  obtain ⟨L, hL⟩ : ∃ L : Fin 4 → ℝ, ∀ z w : ℂ, D (z, w) =
      z.re * L 0 + z.im * L 1 + (w.re * L 2 + w.im * L 3) := by
    refine ⟨![D (1, 0), D (I, 0), D (0, 1), D (0, I)], fun z w => ?_⟩
    have h7 : (z, w) = z.re • ((1, 0) : ℂ × ℂ) + z.im • ((I, 0) : ℂ × ℂ) +
        (w.re • ((0, 1) : ℂ × ℂ) + w.im • ((0, I) : ℂ × ℂ)) := Prod.ext (by simp) (by simp)
    rw [h7]
    simp only [map_add, map_smul, smul_eq_mul]
    rfl
  have h5 (z w : ℂ) : fderiv ℝ (fun c : ℂ × ℂ => g (ς * c.1) c.2) (flatPoint ν ρ s p) (z, w) =
      (ς * z).re * L 0 + (ς * z).im * L 1 + (ρ⁻¹ * w.re * L 2 + ρ⁻¹ * w.im * L 3) := by
    rw [h3.fderiv, ContinuousLinearMap.comp_apply, h2]
    refine (hL _ _).trans ?_
    simp [← ofReal_inv]
  have h6 : exp (-(ν * p.1 * I)) = conj (exp (ν * p.1 * I)) := by
    rw [← exp_conj]
    simp
  simp only [h5] at h4
  rw [h4, endVector, hL, h6]
  generalize exp (ν * p.1 * I) = F
  have h8 (x : ℍ[ℝ]) : ⟪x, h⟫ = x.re * h.re + x.imI * h.imI + x.imJ * h.imJ + x.imK * h.imK := by
    rw [Quaternion.inner_def]
    simp
  refine (h8 _).trans ?_
  simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  field_simp
  ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
  (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) (hp : ‖p.2‖ < T.radius)

include he hν hp

/-- **The derivative of the one-form** of a section in a tube. -/
theorem abs_inner_pathDeriv_form_le (hς : ς = 1 ∨ ς = -1) (hρ : ρ ≠ 0) {A : ℝ → Y → ℍ[ℝ]}
    {G : ℂ × ℂ → ℝ} (hG : G = fun c => g c.1 (ρ * c.2)) (hGd : ContDiffAt ℝ 2 G (endPoint ν ς s p))
    (hA : ∀ᶠ q in 𝓝 (s, p), A q.1 (T q.2) = tubeForm ν k ρ (fun b => g (ς * b)) q.1 q.2)
    (hAd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun q : ℝ × Y => A q.1 q.2) (s, T p))
    (h h' : ℍ[ℝ]) : |⟪VortexSurface.pathDeriv e A s (T p) h, h'⟫| ≤
      2 * |fderiv ℝ (fderiv ℝ G) (endPoint ν ς s p) (endVector ν ς p.1 h)
        (endVector ν ς p.1 (imQ ![1, 0, 0] * h'))| +
      2 * |ν| * ‖fderiv ℝ G (endPoint ν ς s p)‖ * ‖h‖ * ‖h'‖ := by
  have hς1 : |ς| = 1 := by rcases hς with rfl | rfl <;> simp
  have h1 := pathDeriv_comp (e := e) (t := s) (y := T p) (g := innerSL ℝ h') hAd
    (ContinuousLinearMap.differentiableAt _) h
  rw [ContinuousLinearMap.fderiv, innerSL_apply_apply, real_inner_comm] at h1
  obtain ⟨h2, h3⟩ := norm_fderiv_endVector_sub_le (ν := ν) hς1 hGd (imQ ![1, 0, 0] * h')
  set M : ℂ × ℂ → ℝ := fun c =>
    fderiv ℝ G c (endVector ν ς (ς * c.1.im) (imQ ![1, 0, 0] * h')) with hM
  have h4 (q : ℝ × ℝ × ℂ) : ς * (endPoint ν ς q.1 q.2).1.im = q.2.1 := by
    rcases hς with rfl | rfl <;> simp [endPoint]
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = (2 * k + ν) * h'.imI := ⟨_, rfl⟩
  have h5 : ∀ᶠ q in 𝓝 (s, p), innerSL ℝ h' (A q.1 (T q.2)) =
      -(2 * M (endPoint ν ς q.1 q.2)) - c₀ := by
    have h6 : ∀ᶠ c in 𝓝 (endPoint ν ς s p), DifferentiableAt ℝ G c :=
      (hGd.eventually (by simp)).mono fun c h => h.differentiableAt (by simp)
    filter_upwards [hA, (fderiv_comp_endPoint (N := id)
      differentiableAt_id).1.continuousAt.eventually h6] with q q1 q2
    rw [hG] at q2
    rw [innerSL_apply_apply, real_inner_comm, q1, inner_tubeForm hρ q2, ← hc₀]
    simp only [hM, h4, hG]
  have h6 := pathDeriv_tube_eq (F := fun t y => innerSL ℝ h' (A t y))
    (N := fun c => -(2 * M c) - c₀) he hν hp h5 ((h2.const_mul 2).fun_neg.sub_const _) h
  have h7 := h3 (endVector ν ς p.1 h)
  have h8 : ‖endVector ν ς p.1 h‖ ≤ ‖h‖ :=
    max_le (norm_endVector_le hς1 h).1 (norm_endVector_le hς1 h).2
  have h9 : ‖imQ ![1, 0, 0] * h'‖ = ‖h'‖ := by
    rw [norm_mul, norm_imQ (by simp [dotProduct, Fin.sum_univ_three]), one_mul]
  rw [h9, h4 (s, p)] at h7
  have h10 := h7.trans (mul_le_mul_of_nonneg_left h8 (by positivity))
  rw [← h1, h6, fderiv_sub_const, fderiv_fun_neg, fderiv_const_mul h2]
  change |-(2 * fderiv ℝ M (endPoint ν ς s p) (endVector ν ς p.1 h))| ≤ _
  have h11 := (norm_le_norm_add_norm_sub' (fderiv ℝ M (endPoint ν ς s p) (endVector ν ς p.1 h))
    (fderiv ℝ (fderiv ℝ G) (endPoint ν ς s p) (endVector ν ς p.1 h)
      (endVector ν ς p.1 (imQ ![1, 0, 0] * h')))).trans (add_le_add_right h10 _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h11
  rw [abs_neg, abs_mul, abs_two]
  linarith

/-- **The derivatives of the spinor** of a section in a tube. -/
theorem pathDeriv_spinor_eq (hς : ς = 1 ∨ ς = -1) {φ : ℝ → Y → ℍ[ℝ]} {P : ℂ → ℂ[X]}
    {E : ℂ × ℂ → ℂ} (hE : E = fun c => endSection P g c.1 (ρ * c.2))
    (hEd : DifferentiableAt ℝ E (endPoint ν ς s p)) (hφ : ∀ᶠ q in 𝓝 (s, p), φ q.1 (T q.2) =
      tubeSpinor κ ν k ρ (fun b => P (ς * b)) (fun b => g (ς * b)) q.1 q.2) (h : ℍ[ℝ]) :
    VortexSurface.pathDeriv e φ s (T p) h = (ρ * √(2 * κ)) • orbitSpinor (exp (k * p.1 * I) *
      (fderiv ℝ E (endPoint ν ς s p) (endVector ν ς p.1 h) +
        k * h.imI * I * E (endPoint ν ς s p))) := by
  have h1 (q : ℝ × ℝ × ℂ) : ς * (endPoint ν ς q.1 q.2).1.im = q.2.1 := by
    rcases hς with rfl | rfl <;> simp [endPoint]
  set L : ℂ × ℂ →L[ℝ] ℂ := ofRealCLM ∘L (ς • (imCLM ∘L ContinuousLinearMap.fst ℝ ℂ ℂ))
  have hL (c : ℂ × ℂ) : L c = (ς * c.1.im : ℝ) := rfl
  have h2 := (((L.hasFDerivAt (x := endPoint ν ς s p)).const_mul (k : ℂ)).mul_const I).cexp.fun_mul
    hEd.hasFDerivAt
  obtain ⟨h3, h4⟩ := fderiv_orbitSpinor h2.differentiableAt
  have h5 : ∀ᶠ q in 𝓝 (s, p), φ q.1 (T q.2) = (ρ * √(2 * κ)) • orbitSpinor
      (exp (k * L (endPoint ν ς q.1 q.2) * I) * E (endPoint ν ς q.1 q.2)) := by
    filter_upwards [hφ] with q hq
    rw [hq, hL, h1, tubeSpinor, hE]
    simp only [endPoint, flatPoint, endSection, mul_assoc]
  have h6 := pathDeriv_tube_eq he hν hp
    (N := fun c => (ρ * √(2 * κ)) • orbitSpinor (exp (k * L c * I) * E c)) h5
      (h3.fun_const_smul _) h
  rw [h6, fderiv_fun_const_smul h3]
  refine congrArg ((ρ * √(2 * κ)) • ·) ((h4 _).trans (congrArg orbitSpinor ?_))
  have h7 : L (endVector ν ς p.1 h) = h.imI := by
    rw [hL]
    rcases hς with rfl | rfl <;> simp [endVector]
  rw [h2.fderiv]
  simp [h7, hL, h1 (s, p)]
  ring

end SeibergWitten.VortexEnd
