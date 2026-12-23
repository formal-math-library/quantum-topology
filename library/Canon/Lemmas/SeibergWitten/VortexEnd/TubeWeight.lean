/-
The spinor near an end of a holomorphic curve is large and nearly parallel far from the sheets.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.NearlyParallel
import Canon.Lemmas.SeibergWitten.VortexEnd.TubeSlow
import Canon.Lemmas.SeibergWitten.VortexSurface.Derivative

/-!
# The weight of the sheets

The solutions of the Seiberg-Witten equations in a tube are nearly parallel at points whose distance
from the sheets is large in comparison with the width of the vortices.

## Main results

* `SeibergWitten.VortexEnd.IsSheets.exists_norm_fderiv_sub_le`: the section is nearly parallel.
* `SeibergWitten.VortexEnd.IsSheets.exists_isMassiveWeight`: the distance from the sheets is a
  weight for the spinor.
-/

open Complex Filter Laplacian Manifold MonopoleFloer Polynomial FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface Topology
open SeibergWitten.PlaneVortex
open scoped ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexEnd

variable {κ τ θ ν ς t ρ k S S₀ ε η : ℝ} {p : ℝ × ℂ} {g : ℂ → ℂ → ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ}

/-- The smooth distance from the sheets is not larger than the distance from one of them. -/
theorem sheetDistance_sq_le (hρ : ρ ≠ 0) (b z : ℂ) (i : Fin m) :
    sheetDistance ρ a b z ^ 2 ≤ ‖z - a i b‖ ^ 2 + (ρ ^ 2)⁻¹ := by
  have h1 (j : Fin m) : 0 < sheetWeight ρ a b z j := by
    rw [sheetWeight]
    positivity
  rw [sheetDistance, inv_pow, Real.sq_sqrt (Finset.sum_nonneg fun j _ => (h1 j).le)]
  exact inv_le_of_inv_le₀ (by positivity)
    (Finset.single_le_sum (f := sheetWeight ρ a b z) (fun j _ => (h1 j).le) (Finset.mem_univ i))

/-- The section along the fibres of a tube, far from its zeros. -/
theorem IsSheets.norm_fibre_le (ha : IsSheets τ θ S a) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hg : IsNearPotential κ ρ τ θ S ε (sheetPolynomial ρ a) g) {x : ℂ × ℂ} (hx : S < x.1.re)
    {G : ℂ × ℂ → ℝ} {E : ℂ × ℂ → ℂ} (hG : G = fun c => g c.1 (ρ * c.2))
    (hE : E = fun c => endSection (sheetPolynomial ρ a) g c.1 (ρ * c.2)) :
    let P := sheetPolynomial ρ a x.1
    let D := fderiv ℝ (potential κ P) (ρ * x.2)
    let q := Real.exp (potential κ P (ρ * x.2))
    ‖P.eval (ρ * x.2) * q‖ ≤ Real.exp ε * ‖E x‖ ∧ ∀ v : ℂ,
      ‖fderiv ℝ E x (0, v) - I * fderiv ℝ G x (I • (0, v)) * E x‖ ≤
        ρ * ‖v‖ * (Real.exp ε * ‖(P.derivative.eval (ρ * x.2) + P.eval (ρ * x.2) *
          (D 1 - I * D I)) * q‖ + 2 * ε * ‖E x‖) := by
  intro P D q
  have hP : P.Monic := (monic_sheetPolynomial ρ a x.1).1
  have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  obtain ⟨r, hr⟩ : ∃ r : ℂ → ℝ, r = fun z => g x.1 z - potential κ P z := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℂ × ℂ → ℝ, N = fun p => g (p.1 / ρ) p.2 -
    potential κ (sheetPolynomial ρ a (p.1 / ρ)) p.2 := ⟨_, rfl⟩
  have h1 (z : ℂ) : N (ρ * x.1, z) = r z := by
    rw [hN, hr]
    simp only [mul_div_cancel_left₀ _ hρ', P]
  obtain ⟨a1, a2, -⟩ := norm_fderiv_sub_potential_le hκ ha hρ hg hx (ρ * x.2)
  have a0 := hg.norm_le 0 x.1 (ρ * x.2) zero_le_two hx
  rw [← hN] at a0 a1 a2
  rw [norm_iteratedFDeriv_zero, h1, Real.norm_eq_abs] at a0
  have h2 : HasFDerivAt r (fderiv ℝ N (ρ * x.1, ρ * x.2) ∘L
      ContinuousLinearMap.inr ℝ ℂ ℂ) (ρ * x.2) :=
    (((a1.differentiableAt (by simp)).hasFDerivAt.comp (ρ * x.2)
      ((hasFDerivAt_const (ρ * x.1 : ℂ) _).prodMk (hasFDerivAt_id _)))).congr_of_eventuallyEq
        (.of_forall fun z => (h1 z).symm)
  obtain ⟨R, hR⟩ : ∃ R : ℂ →L[ℝ] ℝ, R = fderiv ℝ N (ρ * x.1, ρ * x.2) ∘L
    ContinuousLinearMap.inr ℝ ℂ ℂ := ⟨_, rfl⟩
  have h3 (v : ℂ) : |R v| ≤ ε * ‖v‖ := by
    rw [hR]
    refine (ContinuousLinearMap.le_of_opNorm_le _ a2 (0, v)).trans_eq ?_
    simp
  rw [← hR] at h2
  have h4 : HasFDerivAt (g x.1) (D + R) (ρ * x.2) := by
    refine ((((potential_spec hκ hP).1.differentiable (by simp) _).hasFDerivAt).fun_add
      h2).congr_of_eventuallyEq (.of_forall fun z => ?_)
    rw [hr]
    ring
  have h5 : HasFDerivAt (fun y : ℂ => (x.1, y)) (ContinuousLinearMap.inr ℝ ℂ ℂ) x.2 :=
    (hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id x.2)
  have h6 : HasFDerivAt (fun y : ℂ => ρ * y) ((ρ : ℂ) • ContinuousLinearMap.id ℝ ℂ) x.2 :=
    (hasFDerivAt_id x.2).const_mul (ρ : ℂ)
  have h7 : HasFDerivAt (fun y : ℂ => g x.1 (ρ * y)) _ x.2 := h4.comp x.2 h6
  have hGd : DifferentiableAt ℝ G x := by
    rw [hG]
    exact (hg.contDiffAt hx).differentiableAt (by simp)
  have hEd : DifferentiableAt ℝ E x := by
    rw [hE]
    exact (ha.contDiffAt_section hg hx hx).differentiableAt (by simp)
  have h8 (v : ℂ) : fderiv ℝ G x (0, v) = D (ρ * v) + R (ρ * v) := by
    have h9 : HasFDerivAt (fun y => G (x.1, y)) _ x.2 := hGd.hasFDerivAt.comp x.2 h5
    rw [hG] at h9 ⊢
    exact congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (h9.unique h7)
  have h9 (v : ℂ) : fderiv ℝ E x (0, v) = (P.derivative.eval (ρ * x.2) * (ρ * v) +
      P.eval (ρ * x.2) * (D (ρ * v) + R (ρ * v) : ℝ)) * Real.exp (g x.1 (ρ * x.2)) := by
    have h10 : HasFDerivAt (fun y => E (x.1, y)) _ x.2 := hEd.hasFDerivAt.comp x.2 h5
    have h11 : HasFDerivAt (fun y : ℂ => P.eval (ρ * y)) _ x.2 :=
      ((P.hasDerivAt (ρ * x.2)).hasFDerivAt.restrictScalars ℝ).comp x.2 h6
    have h12 := h11.fun_mul (ofRealCLM.hasFDerivAt.comp x.2 h7.exp)
    rw [hE] at h10 ⊢
    refine (congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (h10.unique h12)).trans ?_
    simp
    ring
  have hg1 : Real.exp (g x.1 (ρ * x.2)) = q * Real.exp (r (ρ * x.2)) := by
    rw [← Real.exp_add, hr]
    congr 1
    ring
  have hEx : E x = P.eval (ρ * x.2) * Real.exp (g x.1 (ρ * x.2)) := by
    rw [hE]
    rfl
  have hlin (L : ℂ →L[ℝ] ℝ) (z : ℂ) : L z - I * L (I * z) = z * (L 1 - I * L I) := by
    have h10 (z : ℂ) : L z = z.re * L 1 + z.im * L I := by
      have h11 : z = z.re • (1 : ℂ) + z.im • I := by simp
      conv_lhs => rw [h11, map_add, map_smul, map_smul]
      rfl
    rw [h10 z, h10 (I * z)]
    apply Complex.ext <;> simp
  refine ⟨?_, fun v => ?_⟩
  · have h10 : P.eval (ρ * x.2) * q = Real.exp (-r (ρ * x.2)) * E x := by
      rw [hEx, hg1, Real.exp_neg]
      have h11 := (Real.exp_pos (r (ρ * x.2))).ne'
      push_cast
      field_simp
    rw [h10, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    gcongr
    exact (neg_le_abs _).trans a0
  · have h10 : fderiv ℝ E x (0, v) - I * fderiv ℝ G x (I • (0, v)) * E x = ρ * v *
        (Real.exp (r (ρ * x.2)) * ((P.derivative.eval (ρ * x.2) + P.eval (ρ * x.2) *
          (D 1 - I * D I)) * q) + (R 1 - I * R I) * E x) := by
      have h11 := hlin D (ρ * v)
      have h12 := hlin R (ρ * v)
      rw [Prod.smul_mk, smul_zero, smul_eq_mul, h9, h8, hEx, hg1, mul_left_comm (ρ : ℂ) I]
      push_cast
      linear_combination q * exp (r (ρ * x.2)) * P.eval (ρ * x.2) * (h11 + h12)
    have h11 : ‖(R 1 : ℂ) - I * R I‖ ≤ 2 * ε := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_I, one_mul, norm_real, norm_real]
      have h12 := h3 1
      have h13 := h3 I
      rw [norm_one, mul_one] at h12
      rw [norm_I, mul_one] at h13
      simp only [Real.norm_eq_abs]
      linarith
    rw [h10, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hρ.le]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (by positivity)
    · rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      gcongr
      exact (le_abs_self _).trans a0
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right h11 (norm_nonneg _)

/-- **Far from the sheets** the section is nearly parallel. -/
theorem IsSheets.exists_norm_fderiv_sub_le (ha : IsSheets τ θ S₀ a) (hτ : 0 < τ) (hκ : 0 < κ)
    (hη : 0 < η) : ∃ ε S₁ R ρ₀ : ℝ, 0 < ε ∧ S₀ ≤ S₁ ∧ ∀ (ρ S : ℝ) (g : ℂ → ℂ → ℝ), ρ₀ ≤ ρ → S₁ ≤ S →
      IsNearPotential κ ρ τ θ S ε (sheetPolynomial ρ a) g →
      IsEndVortex κ ρ S (sheetPolynomial ρ a) g → ∀ x : ℂ × ℂ, S + 1 < x.1.re →
      R ≤ ρ * |sheetDistance ρ a x.1 x.2| →
        let G (c : ℂ × ℂ) : ℝ := g c.1 (ρ * c.2)
        let E (c : ℂ × ℂ) : ℂ := endSection (sheetPolynomial ρ a) g c.1 (ρ * c.2)
        1 / 2 ≤ ‖E x‖ ∧ ‖E x‖ ≤ 2 ∧ ∀ y : ℂ × ℂ,
          ‖fderiv ℝ E x y - I * fderiv ℝ G x (I • y) * E x‖ ≤ η * ρ * ‖y‖ := by
  obtain ⟨B, ε₁, S₁, ρ₁, hB, hε₁, hS₁, hρ₁, h1⟩ := ha.exists_norm_fderiv_along_le hτ hκ
  obtain ⟨B₂, S₂, hS₂, h2⟩ := ha.exists_norm_sheetSlope_le hτ
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (1 / 4) (η / 24) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    positivity
  have hδ1 : δ ≤ 1 / 4 := hδ.trans_le (min_le_left _ _)
  have hδ2 : δ ≤ η / 24 := hδ.trans_le (min_le_right _ _)
  obtain ⟨R, h4⟩ := exists_norm_derivative_add_le hκ m hδ0
  refine ⟨min ε₁ δ, max S₁ S₂, |R| + 1, max (max ρ₁ B) (6 * B / η), by positivity,
    hS₁.trans (le_max_left _ _), fun ρ S g hρ hS hg hgv x hx hw => ?_⟩
  intro G E
  simp only [max_le_iff] at hρ hS
  obtain ⟨⟨hρ1, hρ2⟩, hρ3⟩ := hρ
  have hρ4 : 1 ≤ ρ := hρ₁.trans hρ1
  have hρ0 : 0 < ρ := one_pos.trans_le hρ4
  have hε0 : 0 < min ε₁ δ := by positivity
  have hε1 : min ε₁ δ ≤ δ := min_le_right _ _
  obtain ⟨a1, -, a3⟩ := h1 ρ S g hρ1 hS.1 (hg.mono (min_le_left _ _)) hgv x hx
  obtain ⟨b1, -, -, -, -, -⟩ := h2 ρ x _ hρ4 (by linarith) rfl
  obtain ⟨f1, f2⟩ := (ha.mono (by linarith : S₀ ≤ S)).norm_fibre_le hκ hρ0 hg
    (by linarith : S < x.1.re) (rfl : G = _) (rfl : E = _)
  change ‖E x‖ ^ 2 ≤ _ at a1
  have hR (i : Fin m) : R ≤ ‖ρ * x.2 - ρ * a i x.1‖ := by
    have h5 := pow_le_pow_left₀ (by positivity : 0 ≤ |R| + 1) hw 2
    have h6 := mul_le_mul_of_nonneg_left (sheetDistance_sq_le (a := a) hρ0.ne' x.1 x.2 i)
      (sq_nonneg ρ)
    have h7 : ‖ρ * x.2 - ρ * a i x.1‖ ^ 2 = ρ ^ 2 * ‖x.2 - a i x.1‖ ^ 2 := by
      rw [← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg hρ0.le, mul_pow]
    rw [mul_pow, sq_abs] at h5
    rw [mul_add, mul_inv_cancel₀ (by positivity), ← h7] at h6
    have h8 : |R| ^ 2 ≤ ‖ρ * x.2 - ρ * a i x.1‖ ^ 2 := by
      nlinarith [abs_nonneg R]
    exact (le_abs_self R).trans (le_of_sq_le_sq h8 (norm_nonneg _))
  obtain ⟨c1, c2⟩ := h4 (fun i => ρ * a i x.1) (ρ * x.2) hR
  have hP : ∏ i, (X - C ((fun i => (ρ * a i x.1 : ℂ)) i)) = sheetPolynomial ρ a x.1 := rfl
  rw [hP] at c1 c2
  have hexp : Real.exp (min ε₁ δ) ≤ 4 / 3 := by
    have h5 := Real.add_one_le_exp (-min ε₁ δ)
    rw [Real.exp_neg] at h5
    have h6 := (le_inv_comm₀ (by linarith) (Real.exp_pos _)).1 h5
    refine h6.trans (inv_le_of_inv_le₀ (by norm_num) ?_)
    norm_num
    linarith
  have hEl : 1 / 2 ≤ ‖E x‖ := by
    have h5 := c1.trans f1
    nlinarith [norm_nonneg (E x)]
  have hEu : ‖E x‖ ≤ 2 := by
    have h5 : B / ρ ≤ 1 := (div_le_one hρ0).2 hρ2
    nlinarith [norm_nonneg (E x)]
  refine ⟨hEl, hEu, fun y => ?_⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = sheetSlope ρ a x.1 x.2 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = y.2 - y.1 * σ := ⟨_, rfl⟩
  have d1 : ‖fderiv ℝ E x (y.1, y.1 * σ)‖ ≤ B * ‖y.1‖ := hσ ▸ (a3 y.1).2.1
  have d2 : |fderiv ℝ G x (I * y.1, I * y.1 * σ)| ≤ B * ‖I * y.1‖ := hσ ▸ (a3 (I * y.1)).1
  have hy : y = (y.1, y.1 * σ) + (0, v) := Prod.ext (by simp) (by simp [hv])
  have hy' : I • y = (I * y.1, I * y.1 * σ) + I • (0, v) :=
    Prod.ext (by simp) (by simp [hv]; ring)
  have hy1 : ‖y.1‖ ≤ ‖y‖ := norm_fst_le y
  have hv1 : ‖v‖ ≤ 2 * ‖y‖ := by
    have h5 : ‖y.1 * σ‖ ≤ ‖y‖ := by
      rw [norm_mul, hσ]
      exact (mul_le_of_le_one_right (norm_nonneg _) b1).trans hy1
    rw [hv]
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_snd_le y]
  have d3 : ‖fderiv ℝ E x (0, v) - I * fderiv ℝ G x (I • (0, v)) * E x‖ ≤
      ρ * (2 * ‖y‖) * (6 * δ) := by
    refine (f2 v).trans (mul_le_mul (mul_le_mul_of_nonneg_left hv1 hρ0.le) ?_ (by positivity)
      (by positivity))
    have h5 := mul_le_mul hexp c2 (norm_nonneg _) (by norm_num)
    have h6 := mul_le_mul (mul_le_mul_of_nonneg_left hε1 zero_le_two) hEu (norm_nonneg _)
      (by positivity)
    refine (add_le_add h5 h6).trans ?_
    linarith
  have h5 : fderiv ℝ E x y - I * fderiv ℝ G x (I • y) * E x = fderiv ℝ E x (y.1, y.1 * σ) -
      I * fderiv ℝ G x (I * y.1, I * y.1 * σ) * E x +
        (fderiv ℝ E x (0, v) - I * fderiv ℝ G x (I • (0, v)) * E x) := by
    rw [(congrArg (fderiv ℝ E x) hy).trans (map_add _ _ _), hy', map_add]
    push_cast
    ring
  have h6 : ‖I * fderiv ℝ G x (I * y.1, I * y.1 * σ) * E x‖ ≤ B * ‖y.1‖ * 2 := by
    rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
    rw [norm_mul, norm_I, one_mul] at d2
    exact mul_le_mul d2 hEu (norm_nonneg _) (by positivity)
  rw [h5]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add d1 h6))
    d3).trans ?_)
  have h7 : 6 * B ≤ ρ * η := (div_le_iff₀ hη).1 hρ3
  have h8 := mul_le_mul_of_nonneg_left hy1 hB
  have h9 := mul_le_mul_of_nonneg_right h7 (norm_nonneg y)
  have h10 := mul_le_mul_of_nonneg_right hδ2 (by positivity : 0 ≤ ρ * ‖y‖)
  linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {n : ℝ → Y → Fin 3 → ℝ}
  {A φ : ℝ → Y → ℍ[ℝ]} {w : ℝ → Y → ℝ}

/-- Multiplication with a unit quaternion in the flat coordinates. -/
theorem endVector_I_mul (ν ς t : ℝ) (h : ℍ[ℝ]) :
    endVector ν ς t (imQ ![1, 0, 0] * h) = I • endVector ν ς t h := by
  refine Prod.ext ?_ ?_
  · simp only [endVector, Prod.smul_fst, smul_eq_mul]
    rw [mul_left_comm]
    congr 1
    apply Complex.ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  · simp only [endVector, Prod.smul_snd, smul_eq_mul]
    rw [mul_left_comm]
    congr 1
    apply Complex.ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- **The covariant derivative of the spinor** of a section in a tube. -/
theorem IsSheetField.spinorDeriv_eq (hf : IsSheetField T κ ν ς k ρ a g n A φ w t p)
    (hT : T.IsAdapted he u v b₀) (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0)
    (hς : ς = 1 ∨ ς = -1) (hρ : ρ ≠ 0) (hp : ‖p.2‖ < T.radius) {G : ℂ × ℂ → ℝ} {E : ℂ × ℂ → ℂ}
    (hG : G = fun c => g c.1 (ρ * c.2))
    (hE : E = fun c => endSection (sheetPolynomial ρ a) g c.1 (ρ * c.2))
    (hGd : DifferentiableAt ℝ G (endPoint ν ς t p)) (hEd : DifferentiableAt ℝ E (endPoint ν ς t p))
    (h : ℍ[ℝ]) : VortexSurface.spinorDeriv he u A φ t (T p) h =
      (ρ * √(2 * κ)) • orbitSpinor (exp (k * p.1 * I) *
        (fderiv ℝ E (endPoint ν ς t p) (endVector ν ς p.1 h) -
          I * fderiv ℝ G (endPoint ν ς t p) (I • endVector ν ς p.1 h) * E (endPoint ν ς t p) -
            ν / 2 * h.imI * I * E (endPoint ν ς t p))) := by
  have h1 : φ t (T p) = (ρ * √(2 * κ)) •
      orbitSpinor (exp (k * p.1 * I) * E (endPoint ν ς t p)) := by
    rw [hf.self_of_nhds.2.1, tubeSpinor, hE]
    simp only [endPoint, flatPoint, endSection, mul_assoc]
  have h2 (z : ℂ) : orbitSpinor z * imQ ![-1, 0, 0] = orbitSpinor (-(I * z)) := by
    ext <;> simp [orbitSpinor_components, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  rw [hG] at hGd
  rw [VortexSurface.spinorDeriv, pathDeriv_spinor_eq he hν hp hς hE hEd
    (hf.mono fun q hq => hq.2.1), h1, hT.direction_eq _ hp, hf.self_of_nhds.1,
    inner_tubeForm hρ hGd, ← hG, smul_mul_assoc, h2, smul_comm, ← smul_sub]
  have h3 (z w : ℂ) : orbitSpinor z - orbitSpinor w = orbitSpinor (z - w) := by
    ext <;> simp [orbitSpinor_components]
    ring
  rw [smul_orbitSpinor, h3, endVector_I_mul]
  congr 2
  push_cast
  ring

/-- The smooth distance from the sheets is bounded in a tube. -/
theorem IsSheets.exists_abs_sheetDistance_le (ha : IsSheets τ θ S₀ a) : ∃ S₁, S₀ ≤ S₁ ∧
    ∀ (ρ : ℝ) (b z : ℂ), 1 ≤ ρ → S₁ < b.re → |sheetDistance ρ a b z| ≤ ‖z‖ + 2 := by
  obtain ⟨S₁, hS₁, h1⟩ := ha.exists_norm_iteratedDeriv_le 0 one_pos
  refine ⟨S₁, hS₁, fun ρ b z hρ hb => ?_⟩
  rcases isEmpty_or_nonempty (Fin m) with h | ⟨⟨i⟩⟩
  · have h2 : sheetDistance ρ a b z = 0 := by simp [sheetDistance]
    rw [h2, abs_zero]
    positivity
  · refine abs_le_of_sq_le_sq ((sheetDistance_sq_le (by positivity) b z i).trans ?_)
      (by positivity)
    have h2 := h1 i b hb
    rw [iteratedDeriv_zero] at h2
    have h3 : ‖z - a i b‖ ≤ ‖z‖ + 1 := (norm_sub_le _ _).trans (by linarith)
    have h4 : (ρ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hρ)
    nlinarith [norm_nonneg z, norm_nonneg (z - a i b)]

/-- The distance from the sheets on a tube, and its derivatives. -/
theorem IsSheets.exists_abs_weight_le (ha : IsSheets τ θ S₀ a) (hτ : 0 < τ)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) (hς : ς = 1 ∨ ς = -1) :
    ∃ K S₁ : ℝ, S₀ ≤ S₁ ∧ ∀ {ρ k t : ℝ} {p : ℝ × ℂ} {g : ℂ → ℂ → ℝ} {n : ℝ → Y → Fin 3 → ℝ}
      {A φ : ℝ → Y → ℍ[ℝ]} {w : ℝ → Y → ℝ}, 1 ≤ ρ → ‖p.2‖ < T.radius → S₁ < ς * t →
      IsSheetField T κ ν ς k ρ a g n A φ w t p →
      |w t (T p)| ≤ K ∧ ∀ i, |VortexSurface.pathDeriv e w t (T p) (unit i)| ≤ K := by
  obtain ⟨S₁, hS₁, h1⟩ := ha.exists_abs_sheetDistance_le
  obtain ⟨B, S₂, hS₂, h2⟩ := ha.exists_norm_sheetSlope_le hτ
  refine ⟨max (T.radius + 2) B, max S₁ S₂, hS₁.trans (le_max_left _ _),
    fun {ρ k t p g n A φ w} hρ hp ht hf => ?_⟩
  rw [max_lt_iff] at ht
  have hre : (endPoint ν ς t p).1.re = ς * t := by
    simp [endPoint]
  have hn2 : ‖(endPoint ν ς t p).2‖ = ‖p.2‖ := by
    rw [endPoint, norm_mul, exp_neg, norm_inv, ← ofReal_mul, norm_exp_ofReal_mul_I, inv_one,
      one_mul]
  constructor
  · rw [hf.self_of_nhds.2.2.2]
    refine (h1 ρ _ _ hρ (by rw [hre]; exact ht.1)).trans (le_max_of_le_left ?_)
    rw [hn2]
    linarith
  · intro i
    have h3 : DifferentiableAt ℝ (fun q : ℂ × ℂ => sheetDistance ρ a q.1 q.2)
        (endPoint ν ς t p) :=
      ((ha.contDiffOn_sheetDistance (one_pos.trans_le hρ)).1.contDiffAt
        ((isOpen_end S₀).mem_nhds (by
          show S₀ < _
          rw [hre]
          exact hS₂.trans_lt ht.2))).differentiableAt (by simp)
    rw [pathDeriv_tube_eq (N := fun q : ℂ × ℂ => sheetDistance ρ a q.1 q.2) he hν hp
      (hf.mono fun q hq => hq.2.2.2) h3]
    have h4 := (h2 ρ (endPoint ν ς t p) _ hρ (by rw [hre]; exact ht.2) rfl).2.2.2.2.2
    have h5 := norm_endVector_le (ν := ν) (t := p.1)
      (by rcases hς with rfl | rfl <;> simp : |ς| = 1) (unit i)
    rw [norm_unit] at h5
    refine (ContinuousLinearMap.le_of_opNorm_le_of_le _ h4 (max_le h5.1 h5.2)).trans ?_
    rw [mul_one]
    exact le_max_right _ _

/-- **The distance from the sheets is a weight for the spinor** in a tube. -/
theorem IsSheets.exists_isMassiveWeight (ha : IsSheets T.period (ς * ν * T.period) S₀ a)
    (hT : T.IsAdapted he u v b₀) (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0)
    (hς : ς = 1 ∨ ς = -1) (hκ : 0 < κ) :
    ∃ ε S₁ K ρ₀ : ℝ, 0 < ε ∧ S₀ ≤ S₁ ∧ ∀ (ρ k S : ℝ) (g : ℂ → ℂ → ℝ) (n : ℝ → Y → Fin 3 → ℝ)
      (A φ : ℝ → Y → ℍ[ℝ]) (w : ℝ → Y → ℝ) (Ω : Set (ℝ × Y)), ρ₀ ≤ ρ → S₁ ≤ S →
      IsNearPotential κ ρ T.period (ς * ν * T.period) S ε (sheetPolynomial ρ a) g →
      IsEndVortex κ ρ S (sheetPolynomial ρ a) g →
      (∀ t y, (t, y) ∈ Ω → ∃ p, T p = y ∧ ‖p.2‖ < T.radius ∧ S + 1 < ς * t ∧
        IsSheetField T κ ν ς k ρ a g n A φ w t p) →
      IsMassiveWeight he u Ω K ρ A φ w := by
  obtain ⟨q, hq⟩ : ∃ q, q = √(2 * κ) := ⟨_, rfl⟩
  have hq0 : 0 < q := hq ▸ Real.sqrt_pos.2 (by positivity)
  have hq2 : q ^ 2 = 2 * κ := hq ▸ Real.sq_sqrt (by positivity)
  obtain ⟨η, hη⟩ : ∃ η, η = q / 64 := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    positivity
  obtain ⟨ε, S₁, R, ρ₁, hε, hS₁, h1⟩ := ha.exists_norm_fderiv_sub_le T.period_pos hκ hη0
  obtain ⟨B, S₂, hS₂, h2⟩ := ha.exists_abs_weight_le (κ := κ) T.period_pos he hν hς
  refine ⟨ε, max S₁ S₂, max (max R B) (2 / q), max (max ρ₁ 1) (|ν| / η), hε,
    hS₁.trans (le_max_left _ _), fun ρ k S g n A φ w Ω hρ hS hg hgv hΩ => ?_⟩
  simp only [max_le_iff] at hρ hS
  obtain ⟨⟨hρ1, hρ2⟩, hρ3⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ2
  refine ⟨fun t y i hp => ?_, fun t y hp hw => ?_⟩
  · obtain ⟨p, rfl, hp1, hp2, hf⟩ := hΩ t y hp
    obtain ⟨h3, h4⟩ := h2 hρ2 hp1 (by linarith) hf
    have h5 : B ≤ max (max R B) (2 / q) := (le_max_right _ _).trans (le_max_left _ _)
    exact ⟨h3.trans h5, (h4 i).trans h5⟩
  · obtain ⟨p, rfl, hp1, hp2, hf⟩ := hΩ t y hp
    have hre : (endPoint ν ς t p).1.re = ς * t := by
      simp [endPoint]
    obtain ⟨G, hG⟩ : ∃ G : ℂ × ℂ → ℝ, G = fun c => g c.1 (ρ * c.2) := ⟨_, rfl⟩
    obtain ⟨E, hE⟩ : ∃ E : ℂ × ℂ → ℂ, E = fun c => endSection (sheetPolynomial ρ a) g c.1
      (ρ * c.2) := ⟨_, rfl⟩
    obtain ⟨e1, e2, e3⟩ : 1 / 2 ≤ ‖E (endPoint ν ς t p)‖ ∧ ‖E (endPoint ν ς t p)‖ ≤ 2 ∧
        ∀ y : ℂ × ℂ, ‖fderiv ℝ E (endPoint ν ς t p) y -
          I * fderiv ℝ G (endPoint ν ς t p) (I • y) * E (endPoint ν ς t p)‖ ≤ η * ρ * ‖y‖ := by
      rw [hG, hE]
      refine h1 ρ S g hρ1 hS.1 hg hgv (endPoint ν ς t p) (by rwa [hre]) ?_
      rw [← hf.self_of_nhds.2.2.2]
      exact ((le_max_left _ _).trans (le_max_left _ _)).trans hw
    have hx : S < (endPoint ν ς t p).1.re := by
      rw [hre]
      linarith
    have hGd : DifferentiableAt ℝ G (endPoint ν ς t p) := by
      rw [hG]
      exact (hg.contDiffAt hx).differentiableAt (by simp)
    have hEd : DifferentiableAt ℝ E (endPoint ν ς t p) := by
      rw [hE]
      exact ((ha.mono (hS₁.trans hS.1)).contDiffAt_section hg hx hx).differentiableAt (by simp)
    have hφ : ‖φ t (T p)‖ = ρ * q * ‖E (endPoint ν ς t p)‖ := by
      rw [(hf.norm_spinor hT hκ hρ0 hp1).1, hE, hq]
    have h4 : ρ * q / 2 ≤ ‖φ t (T p)‖ := by
      have h5 := mul_le_mul_of_nonneg_left e1 (mul_pos hρ0 hq0).le
      rw [hφ]
      linarith
    have h5 (i : Fin 4) :
        ‖VortexSurface.spinorDeriv he u A φ t (T p) (unit i)‖ ≤ ρ ^ 2 * q ^ 2 / 32 := by
      have h6 := norm_endVector_le (ν := ν) (t := p.1)
        (by rcases hς with rfl | rfl <;> simp : |ς| = 1) (unit i)
      rw [norm_unit] at h6
      have h7 := (e3 (endVector ν ς p.1 (unit i))).trans (mul_le_mul_of_nonneg_left
        (max_le h6.1 h6.2) (by positivity))
      have h8 : |(unit i).imI| ≤ 1 := by
        fin_cases i <;> simp [components_unit]
      have h9 : ‖(ν / 2 * (unit i).imI * I * E (endPoint ν ς t p) : ℂ)‖ ≤ |ν| := by
        rw [norm_mul, norm_mul, norm_mul, norm_div, norm_I, norm_real, norm_real, Complex.norm_two,
          Real.norm_eq_abs, Real.norm_eq_abs]
        have h10 := mul_le_mul h8 e2 (norm_nonneg _) zero_le_one
        have h11 := mul_le_mul_of_nonneg_left h10 (by positivity : 0 ≤ |ν| / 2)
        refine le_trans (le_of_eq ?_) (h11.trans_eq (by ring))
        ring
      have h10 : |ν| ≤ ρ * η := (div_le_iff₀ hη0).1 hρ3
      rw [hf.spinorDeriv_eq hT hν hς hρ0.ne' hp1 hG hE hGd hEd, norm_smul, norm_orbitSpinor,
        norm_mul (exp _), ← ofReal_mul, norm_exp_ofReal_mul_I, one_mul, ← hq,
        Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h7 (h9.trans h10)))
        (by positivity)).trans_eq ?_
      rw [hη]
      ring
    refine ⟨?_, ?_⟩
    · have h6 : 2 / q * (ρ * q / 2) = ρ := by field_simp
      calc ρ = 2 / q * (ρ * q / 2) := h6.symm
        _ ≤ _ := mul_le_mul (le_max_right _ _) h4 (by positivity) (le_max_of_le_right
          (by positivity))
    · refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h5 i) zero_le_two).trans ?_
      refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) h4 2)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

end SeibergWitten.VortexEnd
