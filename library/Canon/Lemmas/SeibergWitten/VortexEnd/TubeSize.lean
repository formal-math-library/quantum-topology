/-
The size of the connections and spinors of an end with many sheets.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.NearbyEquation
import Canon.Lemmas.SeibergWitten.VortexEnd.SlowChange
import Canon.Lemmas.SeibergWitten.VortexEnd.Tube
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitSpinor
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The size of the solutions in a tube

In a linear tube the one-form and the spinor of a function near the potentials of the sheets are at
most of the size `ρ`.

## Main result

* `SeibergWitten.VortexEnd.IsSheets.exists_norm_tubeForm_le`.
-/

open Complex Polynomial SeibergWitten.PlaneVortex SeibergWitten.VortexSurface
open scoped Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {κ : ℝ}

/-- The connection of a function in terms of its derivative. -/
private theorem norm_realConnection_le {g : ℂ → ℝ} {z : ℂ} (hg : DifferentiableAt ℝ g z) :
    ‖realConnection g z‖ ≤ 2 * ‖fderiv ℝ g z‖ := by
  have h1 := norm_realConnection_sub_le (k := fun _ => 0) hg (differentiableAt_const 0)
  have h2 : realConnection (fun _ => 0) z = 0 := by
    simp [realConnection, StableMappingClass.Moduli.wirtingerBar]
  simpa only [h2, sub_zero] using h1

/-- The gradient of the potential is bounded. -/
private theorem exists_norm_fderiv_potential_le (hκ : 0 < κ) (m : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (r : Fin m → ℂ) (z : ℂ), ‖fderiv ℝ (potential κ (∏ i, (X - C (r i)))) z‖ ≤ A := by
  obtain ⟨A, hA⟩ := exists_norm_iteratedFDeriv_potential_prod_le.{0} hκ m one_ne_zero
  have h1 (r : Fin m → ℂ) (z : ℂ) : ‖fderiv ℝ (potential κ (∏ i, (X - C (r i)))) z‖ ≤ A := by
    have h2 := hA (r := fun i x => r i - x) (x := z) (D := 1)
      (fun i => contDiff_const.sub contDiff_id) zero_le_one (fun i j hj hj1 => ?_) 0
    · simp only [← potential_prod_eq hκ r, norm_iteratedFDeriv_one, one_pow, mul_one] at h2
      exact h2
    · rw [le_antisymm hj1 hj, norm_iteratedFDeriv_one, fderiv_const_sub, norm_neg, one_pow]
      exact (congrArg norm fderiv_fun_id).trans_le ContinuousLinearMap.norm_id_le
  exact ⟨A, (norm_nonneg _).trans (h1 0 0), h1⟩

/-- A quaternion with small entries is small. -/
private theorem norm_le_two_mul {x : ℍ[ℝ]} {M : ℝ} (ha : |x.re| ≤ M) (hb : |x.imI| ≤ M)
    (hc : |x.imJ| ≤ M) (hd : |x.imK| ≤ M) : ‖x‖ ≤ 2 * M := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two ((abs_nonneg _).trans ha))).1 ?_
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  have h {x : ℝ} (hx : |x| ≤ M) : x ^ 2 ≤ M ^ 2 := sq_abs x ▸ pow_le_pow_left₀ (abs_nonneg x) hx 2
  linarith [h ha, h hb, h hc, h hd, mul_pow 2 M 2]

/-- The spinor of a function near the potential. -/
theorem norm_tubeSpinor_le {ν k ρ s : ℝ} {P : ℂ → ℂ[X]} {g : ℂ → ℂ → ℝ} {p : ℝ × ℂ} {c : ℂ × ℂ}
    (hκ : 0 < κ) (hρ : 0 ≤ ρ) (hc : flatPoint ν ρ s p = c) (hP : (P c.1).Monic)
    (hg : g c.1 c.2 - potential κ (P c.1) c.2 ≤ 1) :
    ‖tubeSpinor κ ν k ρ P g s p‖ ≤ √(2 * κ) * Real.exp 1 * ρ := by
  have h1 := (potential_spec hκ hP).2.norm_le_one c.2
  rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
  have h2 : ‖endSection P g c.1 c.2‖ ≤ Real.exp 1 := by
    rw [endSection, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h3 := Real.exp_le_exp.2 (sub_le_iff_le_add.1 hg)
    rw [Real.exp_add] at h3
    refine (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (Real.exp_pos _).le h1
  rw [tubeSpinor, hc, norm_smul, Real.norm_of_nonneg (by positivity), norm_orbitSpinor, norm_mul,
    ← ofReal_mul, norm_exp_ofReal_mul_I, one_mul, mul_comm ρ, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)) hρ

/-- **The size of the solutions in a tube.** -/
theorem IsSheets.exists_norm_tubeForm_le (hκ : 0 < κ) {τ φ S : ℝ} {m : ℕ}
    {a : Fin m → ℂ → ℂ} (ha : IsSheets τ φ S a) (ν k : ℝ) {ς : ℝ} (hς : ς = 1 ∨ ς = -1) :
    ∃ C ε S₀ : ℝ, 0 < ε ∧ S ≤ S₀ ∧ ∀ (ρ S₁ : ℝ) (g : ℂ → ℂ → ℝ), 1 ≤ ρ → S₀ ≤ S₁ →
      IsNearPotential κ ρ τ φ S₁ ε (sheetPolynomial ρ a) g → ∀ (s : ℝ) (p : ℝ × ℂ), S₁ < ς * s →
        ‖tubeForm ν k ρ (fun b => g (ς * b)) s p‖ ≤ C * ρ ∧
          ‖tubeSpinor κ ν k ρ (fun b => sheetPolynomial ρ a (ς * b)) (fun b => g (ς * b)) s p‖ ≤
            C * ρ := by
  obtain ⟨A, hA0, hA⟩ := exists_norm_fderiv_potential_le hκ m
  obtain ⟨D, hD⟩ := ha.exists_forall_slow hκ
  obtain ⟨ε, S₀, hε, hS, h⟩ := hD 1 one_pos
  have hς1 : |ς| = 1 := by rcases hς with rfl | rfl <;> simp
  refine ⟨max (2 * (4 * (A + 1) + 2 * |k| + |ν|)) (√(2 * κ) * Real.exp 1), ε, S₀, hε, hS,
    fun ρ S₁ g hρ hS₁ hg s p hs => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hb : S₁ < ((ς : ℂ) * ⟨s, p.1⟩).re := by simpa using hs
  set w := (flatPoint ν ρ s p).2
  obtain ⟨⟨h1, h2⟩, -, -, h3, -⟩ := h ρ S₁ g _ w hρ hS₁ hg hb
  obtain ⟨hgw, hgb⟩ := differentiableAt_fiber_base hg.contDiffOn hb w
  constructor
  · -- the connection along the cylinder and along the plane
    have h4 : ‖realConnection (fun b => g (ς * b) w) ⟨s, p.1⟩‖ ≤ 2 * ρ := by
      have h5 := hgb.hasFDerivAt.comp (⟨s, p.1⟩ : ℂ)
        ((ContinuousLinearMap.mul ℝ ℂ (ς : ℂ)).hasFDerivAt)
      refine (norm_realConnection_le h5.differentiableAt).trans (mul_le_mul_of_nonneg_left
        ((congrArg norm h5.fderiv).trans_le ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_))
        zero_le_two)
      refine (mul_le_mul h3 (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ _) (norm_nonneg _)
        (mul_nonneg zero_le_one (zero_le_one.trans hρ))).trans_eq ?_
      rw [norm_real, Real.norm_eq_abs, hς1, one_mul, mul_one]
    have h5 : ‖realConnection (g (ς * ⟨s, p.1⟩)) w‖ ≤ 2 * (A + 1) := by
      have h6 : DifferentiableAt ℝ (potential κ (sheetPolynomial ρ a (ς * ⟨s, p.1⟩))) w :=
        (potential_spec hκ (monic_sheetPolynomial ρ a _).1).1.differentiable (by simp) w
      refine (norm_realConnection_le hgw).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
      have h7 := (norm_sub_norm_le _ _).trans ((congrArg norm (fderiv_fun_sub hgw h6)).ge.trans h2)
      have h8 : ‖fderiv ℝ (potential κ (sheetPolynomial ρ a (ς * ⟨s, p.1⟩))) w‖ ≤ A := hA _ w
      linarith
    have h6 : ‖exp (ν * p.1 * I) * realConnection (g (ς * ⟨s, p.1⟩)) w‖ ≤ 2 * (A + 1) := by
      rwa [norm_mul, ← ofReal_mul, norm_exp_ofReal_mul_I, one_mul]
    have h7 (x : ℝ) : |x| ≤ |x| * ρ := le_mul_of_one_le_right (abs_nonneg x) hρ
    have h8 {x : ℝ} (hx : |x| ≤ 2 * (A + 1)) :
        |-(2 * ρ * x)| ≤ (4 * (A + 1) + 2 * |k| + |ν|) * ρ := by
      rw [abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * ρ)]
      nlinarith [h7 k, h7 ν, abs_nonneg k, abs_nonneg ν]
    refine (norm_le_two_mul (M := (4 * (A + 1) + 2 * |k| + |ν|) * ρ) ?_ ?_
      (h8 ((abs_re_le_norm _).trans h6)) (h8 ((abs_im_le_norm _).trans h6))).trans ?_
    · change |-(2 * (realConnection (fun b => g (ς * b) w) ⟨s, p.1⟩).re)| ≤ _
      rw [abs_neg, abs_mul, abs_two]
      have h9 := (abs_re_le_norm _).trans h4
      nlinarith [h7 k, h7 ν, abs_nonneg k, abs_nonneg ν]
    · change |-(2 * ((realConnection (fun b => g (ς * b) w) ⟨s, p.1⟩).im + k) + ν)| ≤ _
      rw [abs_neg]
      have h9 := (abs_im_le_norm _).trans h4
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_two]
      nlinarith [h7 k, h7 ν, abs_nonneg k, abs_nonneg ν, abs_add_le
        (realConnection (fun b => g (ς * b) w) ⟨s, p.1⟩).im k]
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hρ0.le
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hρ0.le)
    exact norm_tubeSpinor_le hκ hρ0.le rfl (monic_sheetPolynomial ρ a _).1 (le_of_abs_le h1)

end SeibergWitten.VortexEnd
