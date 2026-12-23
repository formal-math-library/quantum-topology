/-
The section of a solution along the sheets of a curve.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.PotentialSize
import Canon.Lemmas.SeibergWitten.VortexEnd.SlowChange
import Canon.Lemmas.SeibergWitten.VortexEnd.SlowSolution
import Canon.Lemmas.SeibergWitten.VortexEnd.Start

/-!
# The section of a solution along the sheets

We bound the section `P exp g` of a solution of the curvature equation near an end with many sheets,
and the derivatives of `g`, along the sheets.

## Main result

* `SeibergWitten.VortexEnd.IsSheets.exists_norm_fderiv_along_le`: the bounds.
-/

open Complex Filter Polynomial SeibergWitten.PlaneVortex Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexEnd

variable {κ τ θ S₀ : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ}

/-- The derivative of the product over the sheets. -/
private theorem fderiv_eval_sheets {ρ : ℝ} {q : ℂ × ℂ} (ha : ∀ i, DifferentiableAt ℂ (a i) q.1) :
    DifferentiableAt ℝ (fun q : ℂ × ℂ => ∏ i, (ρ * q.2 - ρ * a i q.1)) q ∧ ∀ x : ℂ × ℂ,
      fderiv ℝ (fun q : ℂ × ℂ => ∏ i, (ρ * q.2 - ρ * a i q.1)) q x =
        ∑ i, (∏ j ∈ Finset.univ.erase i, (ρ * q.2 - ρ * a j q.1)) *
          (ρ * (x.2 - x.1 * deriv (a i) q.1)) := by
  have h1 (i : Fin m) := (hasFDerivAt_snd (𝕜 := ℝ) (p := q).const_mul (ρ : ℂ)).fun_sub
    (((ha i).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp q hasFDerivAt_fst |>.const_mul (ρ : ℂ))
  have h2 := HasFDerivAt.finsetProd (u := Finset.univ) fun i _ => h1 i
  refine ⟨h2.differentiableAt, fun x =>
    (congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ => L x) h2.fderiv).trans ?_⟩
  rw [sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_sub]

/-- Functions near potentials are smooth in the coordinates of the cylinder. -/
theorem IsNearPotential.contDiffAt {ρ S ε : ℝ} {P : ℂ → ℂ[X]} {g : ℂ → ℂ → ℝ}
    (hg : IsNearPotential κ ρ τ θ S ε P g) {p : ℂ × ℂ} (hp : S < p.1.re) :
    ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => g q.1 (ρ * q.2)) p :=
  ContDiffAt.comp (g := fun q : ℂ × ℂ => g q.1 q.2) p
    (hg.contDiffOn.contDiffAt ((isOpen_lt continuous_const
      (continuous_re.comp continuous_fst)).mem_nhds hp))
    (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)).contDiffAt

/-- The section is smooth in the coordinates of the cylinder. -/
theorem IsSheets.contDiffAt_section (ha : IsSheets τ θ S₀ a) {ρ S ε : ℝ} {g : ℂ → ℂ → ℝ}
    (hg : IsNearPotential κ ρ τ θ S ε (sheetPolynomial ρ a) g) {p : ℂ × ℂ} (hp₀ : S₀ < p.1.re)
    (hp : S < p.1.re) : ContDiffAt ℝ ∞
      (fun q : ℂ × ℂ => endSection (sheetPolynomial ρ a) g q.1 (ρ * q.2)) p := by
  have h1 : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => (sheetPolynomial ρ a q.1).eval (ρ * q.2)) p :=
    ContDiffAt.comp (g := fun q : ℂ × ℂ => (sheetPolynomial ρ a q.1).eval q.2) p
      ((ha.eval_sheetPolynomial ρ).1.contDiffAt ((isOpen_lt continuous_const
        (continuous_re.comp continuous_fst)).mem_nhds hp₀))
      (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)).contDiffAt
  exact h1.mul (ofRealCLM.contDiff.contDiffAt.comp p (hg.contDiffAt hp).exp)

/-- **The section along the sheets**: it changes slowly. -/
theorem IsSheets.exists_norm_fderiv_along_le (ha : IsSheets τ θ S₀ a) (hτ : 0 < τ) (hκ : 0 < κ) :
    ∃ C ε S₁ ρ₀ : ℝ, 0 ≤ C ∧ 0 < ε ∧ S₀ ≤ S₁ ∧ 1 ≤ ρ₀ ∧ ∀ (ρ S : ℝ) (g : ℂ → ℂ → ℝ), ρ₀ ≤ ρ →
      S₁ ≤ S → IsNearPotential κ ρ τ θ S ε (sheetPolynomial ρ a) g →
      IsEndVortex κ ρ S (sheetPolynomial ρ a) g → ∀ p : ℂ × ℂ, S + 1 < p.1.re →
        let G (q : ℂ × ℂ) : ℝ := g q.1 (ρ * q.2)
        let E (q : ℂ × ℂ) : ℂ := endSection (sheetPolynomial ρ a) g q.1 (ρ * q.2)
        let σ := sheetSlope ρ a p.1 p.2
        ‖E p‖ ^ 2 ≤ 1 + C / ρ ∧ ‖fderiv ℝ G p‖ ≤ C * ρ ∧ ∀ β : ℂ,
          |fderiv ℝ G p (β, β * σ)| ≤ C * ‖β‖ ∧ ‖fderiv ℝ E p (β, β * σ)‖ ≤ C * ‖β‖ ∧
          ∀ x, |fderiv ℝ (fderiv ℝ G) p x (β, β * σ)| ≤ C * ρ * ‖β‖ * ‖x‖ := by
  obtain ⟨C₁, ε, S₁, ρ₁, hε, hS₁, h1⟩ := ha.exists_abs_along_le hτ hκ
  obtain ⟨C₂, S₂, hS₂, h2⟩ := ha.exists_norm_sheetSlope_le hτ
  obtain ⟨K, hK⟩ := exists_exp_potential_le hκ m
  refine ⟨|C₁| + |C₁| * (1 + |C₂|) + (1 + |C₁|) * |C₁| + m * |C₂| * |K| * Real.exp ε, ε,
    max S₁ S₂, max ρ₁ 1, by positivity, hε, hS₁.trans (le_max_left _ _), le_max_right _ _,
    fun ρ S g hρ hS hg hgv p hp => ?_⟩
  intro G E σ
  rw [max_le_iff] at hρ hS
  have hρ0 : 0 < ρ := one_pos.trans_le hρ.2
  have hp0 : S < p.1.re := (lt_add_one S).trans hp
  obtain ⟨a1, a2, a3, a4⟩ := h1 ρ S g G hρ.1 hS.1 hg hgv rfl p hp
  obtain ⟨-, b1, b2, -, -, -⟩ := h2 ρ p _ hρ.2 (hS.2.trans_lt hp0) rfl
  have hG : ContDiffAt ℝ ∞ G p := hg.contDiffAt hp0
  have hG1 := hG.differentiableAt (by simp)
  have hG2 : DifferentiableAt ℝ (fderiv ℝ G) p :=
    (hG.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hp1 : S₀ < p.1.re := by linarith
  have hσ : DifferentiableAt ℝ (fun q : ℂ × ℂ => sheetSlope ρ a q.1 q.2) p :=
    ((ha.contDiffOn_sheetSlope hρ0).contDiffAt ((isOpen_lt continuous_const
      (continuous_re.comp continuous_fst)).mem_nhds hp1)).differentiableAt (by simp)
  have ha' (i : Fin m) : DifferentiableAt ℂ (a i) p.1 :=
    (ha.differentiableOn i).differentiableAt ((isOpen_lt continuous_const
      continuous_re).mem_nhds hp1)
  -- the sheets
  obtain ⟨Q, hQ⟩ : ∃ Q : ℂ × ℂ → ℂ, Q = fun q => ∏ i, (ρ * q.2 - ρ * a i q.1) := ⟨_, rfl⟩
  have hE : E = fun q => Q q * Real.exp (G q) := funext fun q => by
    simp only [E, G, endSection, sheetPolynomial, eval_prod, eval_sub, eval_X, eval_C, hQ]
  have hQd : DifferentiableAt ℝ Q p := by
    rw [hQ]
    exact (fderiv_eval_sheets ha').1
  have a1' : ‖E p‖ ≤ 1 + |C₁| := by
    have h3 : C₁ / ρ ≤ |C₁| := (le_abs_self _).trans (by
      rw [abs_div, abs_of_pos hρ0]
      exact div_le_self (abs_nonneg _) hρ.2)
    nlinarith [norm_nonneg (E p), abs_nonneg C₁]
  have hβ (β : ℂ) : ∃ u : ℂ, ‖u‖ ≤ 1 ∧ β = ‖β‖ * u := by
    refine ⟨β / ‖β‖, ?_, ?_⟩
    · rw [norm_div, norm_real, norm_norm]
      exact div_self_le_one _
    · rcases eq_or_ne β 0 with rfl | h0
      · simp
      · rw [mul_div_cancel₀ _ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0))]
  have c1 (β : ℂ) : |fderiv ℝ G p (β, β * σ)| ≤ |C₁| * ‖β‖ := by
    obtain ⟨u, hu, hu'⟩ := hβ β
    have h3 : (β, β * σ) = ‖β‖ • (u, u * σ) := Prod.ext (by simpa using hu') (by
      rw [Prod.smul_snd, real_smul, ← mul_assoc, ← hu'])
    rw [h3, map_smul, smul_eq_mul, abs_mul, abs_norm, mul_comm]
    exact mul_le_mul_of_nonneg_right ((a4 u hu).1.trans (le_abs_self _)) (norm_nonneg _)
  have c2 (β : ℂ) (x : ℂ × ℂ) :
      |fderiv ℝ (fderiv ℝ G) p x (β, β * σ)| ≤ |C₁| * (1 + |C₂|) * ρ * ‖β‖ * ‖x‖ := by
    obtain ⟨u, hu, hu'⟩ := hβ β
    have h3 : (β, β * σ) = ‖β‖ • (u, u * σ) := Prod.ext (by simpa using hu') (by
      rw [Prod.smul_snd, real_smul, ← mul_assoc, ← hu'])
    have h4 := (a4 u hu).2
    have h5 := hG2.hasFDerivAt.clm_apply ((hasFDerivAt_const u p).prodMk
      (hσ.hasFDerivAt.const_mul u))
    rw [h5.fderiv] at h4
    have h6 := ContinuousLinearMap.le_of_opNorm_le _ h4 x
    have h8 : |fderiv ℝ G p (0, u * fderiv ℝ (fun q : ℂ × ℂ => sheetSlope ρ a q.1 q.2) p x)| ≤
        |C₁| * ρ * (|C₂| * ‖x‖) := by
      refine ((fderiv ℝ G p).le_opNorm _).trans (mul_le_mul (a2.trans (mul_le_mul_of_nonneg_right
        (le_abs_self _) hρ0.le)) ?_ (norm_nonneg _) (by positivity))
      rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans
        (ContinuousLinearMap.le_of_opNorm_le _ (b2.trans (le_abs_self _)) x)
    change |fderiv ℝ G p (0, u * fderiv ℝ (fun q : ℂ × ℂ => sheetSlope ρ a q.1 q.2) p x) +
      fderiv ℝ (fderiv ℝ G) p x (u, u * σ)| ≤ _ at h6
    have h9 : |fderiv ℝ (fderiv ℝ G) p x (u, u * σ)| ≤ |C₁| * (1 + |C₂|) * ρ * ‖x‖ := by
      have h10 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₁) hρ0.le)
        (norm_nonneg x)
      rw [abs_le] at h6 h8 ⊢
      constructor <;> linarith
    rw [h3, map_smul, smul_eq_mul, abs_mul, abs_norm]
    exact (mul_le_mul_of_nonneg_left h9 (norm_nonneg β)).trans_eq (by ring)
  have c3 (β : ℂ) : ‖fderiv ℝ Q p (β, β * σ)‖ * Real.exp (G p) ≤
      m * |C₂| * |K| * Real.exp ε * ‖β‖ := by
    have h3 : Real.exp (G p) * ∏ i, (1 + ‖ρ * p.2 - ρ * a i p.1‖) ≤ |K| * Real.exp ε := by
      have h4 := (hK (fun i => ρ * a i p.1) (ρ * p.2)).2
      have h5 := hg.norm_le 0 p.1 (ρ * p.2) zero_le_two hp0
      rw [norm_iteratedFDeriv_zero, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 hρ0.ne'),
        Real.norm_eq_abs] at h5
      have h6 : ∏ i, (X - C ((fun i => (ρ * a i p.1 : ℂ)) i)) = sheetPolynomial ρ a p.1 := rfl
      rw [h6] at h4
      have h7 : Real.exp (G p) ≤
          Real.exp (potential κ (sheetPolynomial ρ a p.1) (ρ * p.2)) * Real.exp ε := by
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith [(abs_le.1 h5).2]
      have h8 := mul_le_mul_of_nonneg_right (h4.trans (le_abs_self K)) (Real.exp_pos ε).le
      refine (mul_le_mul_of_nonneg_right h7 (by positivity)).trans (le_trans (le_of_eq ?_) h8)
      ring
    rw [hQ, (fderiv_eval_sheets ha').2]
    have h4 (i : Fin m) : ‖(∏ j ∈ Finset.univ.erase i, (ρ * p.2 - ρ * a j p.1)) *
        (ρ * ((β, β * σ).2 - (β, β * σ).1 * deriv (a i) p.1))‖ ≤
          |C₂| * ‖β‖ * ∏ i, (1 + ‖ρ * p.2 - ρ * a i p.1‖) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), norm_mul, norm_prod, mul_comm]
      have h5 : ∏ j ∈ Finset.univ.erase i, ‖ρ * p.2 - ρ * a j p.1‖ ≤
          ∏ j ∈ Finset.univ.erase i, (1 + ‖ρ * p.2 - ρ * a j p.1‖) :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => le_add_of_nonneg_left zero_le_one
      have h6 : ‖(ρ : ℂ) * ((β, β * σ).2 - (β, β * σ).1 * deriv (a i) p.1)‖ ≤
          |C₂| * ‖β‖ * (1 + ‖ρ * p.2 - ρ * a i p.1‖) := by
        have h7 := (b1 i).trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) (by positivity))
        have h8 : ‖(ρ : ℂ) * p.2 - ρ * a i p.1‖ = ρ * ‖p.2 - a i p.1‖ := by
          rw [← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg hρ0.le]
        have h9 : (ρ : ℂ) * (β * σ - β * deriv (a i) p.1) = ρ * β * (σ - deriv (a i) p.1) := by ring
        have h10 : ρ * ‖β‖ * (|C₂| * (‖p.2 - a i p.1‖ + ρ⁻¹)) =
            |C₂| * ‖β‖ * (1 + ρ * ‖p.2 - a i p.1‖) := by
          field_simp
          ring
        rw [h8, h9, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hρ0.le, ← h10]
        exact mul_le_mul_of_nonneg_left h7 (by positivity)
      exact (mul_le_mul h6 h5 (by positivity) (by positivity)).trans_eq (by ring)
    have h5 := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h4 i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
    refine (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le).trans ?_
    have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ m * |C₂| * ‖β‖)
    linarith
  have h3 : 0 ≤ |C₁| * (1 + |C₂|) := by positivity
  have h4 : 0 ≤ (1 + |C₁|) * |C₁| := by positivity
  have h5 : 0 ≤ m * |C₂| * |K| * Real.exp ε := by positivity
  have h6 := le_abs_self C₁
  have h7 := abs_nonneg C₁
  refine ⟨a1.trans ?_, a2.trans ?_, fun β => ⟨(c1 β).trans ?_, ?_, fun x => (c2 β x).trans ?_⟩⟩
  · gcongr
    linarith
  · gcongr
    linarith
  · gcongr
    linarith
  · have h8 := congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ => L (β, β * σ))
      (hQd.hasFDerivAt.fun_mul (ofRealCLM.hasFDerivAt.comp p hG1.hasFDerivAt.exp)).fderiv
    have h9 : fderiv ℝ E p (β, β * σ) = E p * (fderiv ℝ G p (β, β * σ) : ℝ) +
        fderiv ℝ Q p (β, β * σ) * Real.exp (G p) := by
      rw [hE]
      refine h8.trans ?_
      simp
      ring
    have h10 := mul_le_mul a1' (c1 β) (abs_nonneg _) (by positivity)
    have h11 : ‖fderiv ℝ Q p (β, β * σ) * Real.exp (G p)‖ =
        ‖fderiv ℝ Q p (β, β * σ)‖ * Real.exp (G p) := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [h9]
    refine (norm_add_le _ _).trans ?_
    rw [h11, norm_mul, norm_real, Real.norm_eq_abs]
    have h12 := c3 β
    have h13 : 0 ≤ (|C₁| + |C₁| * (1 + |C₂|)) * ‖β‖ := by positivity
    linarith
  · gcongr
    linarith

end SeibergWitten.VortexEnd
