/-
The series of differential operators of the non-perturbative kernels.
-/
import Canon.Analysis.Complex.TopologicalRecursion.NonperturbativeKernel
import Canon.Lemmas.TopologicalRecursion.ThetaOperator
import Canon.Lemmas.TopologicalRecursion.WordSum

/-!
# The operators of the non-perturbative kernels

Borot and Eynard apply a series of differential operators to a theta function.  The operators are
made of the integrals of the forms of the topological recursion.  The library takes means with the
terms of the theta function instead.

## Main definition

* `TopologicalRecursion.chainOperator`: the series of operators.

## Main results

* `TopologicalRecursion.thetaMean_eq`: the means are the values of the operators.
* `TopologicalRecursion.chainOperator_eq`: the series as it is printed.
-/

noncomputable section

open RiemannSurface PowerSeries

namespace TopologicalRecursion

variable {g : ℕ}

/-- Exponentials and changes of sign. -/
private theorem map_exp_subst {a : ℕ → MvPolynomial (Fin g) ℂ} {b : ℕ → ℂ} {q : Fin g → ℂ}
    (ha : a 0 = 0) (h : ∀ χ, MvPolynomial.eval q (a χ) = (-1) ^ χ * b χ) :
    PowerSeries.map (MvPolynomial.eval q) ((exp (MvPolynomial (Fin g) ℂ)).subst (mk a)) =
      evalNegHom ((exp ℂ).subst (mk b)) := by
  have hb : b 0 = 0 := by simpa [ha] using (h 0).symm
  have h1 : HasSubst (mk a) := HasSubst.of_constantCoeff_zero' (by simp [ha])
  have h2 : HasSubst (mk b) := HasSubst.of_constantCoeff_zero' (by simp [hb])
  have h3 : PowerSeries.map (MvPolynomial.eval q) (mk a) = rescale (-1) (mk b) := by
    ext χ
    simp [coeff_rescale, h]
  rw [evalNegHom, rescale_eq_subst, subst_comp_subst_apply h2 (HasSubst.smul_X' _),
    ← rescale_eq_subst, ← h3, ← map_exp (MvPolynomial.eval q)]
  exact map_subst h1 _

/-- The mean of a series is its value as a series of operators. -/
theorem thetaMean_eq {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : (τ.map Complex.im).PosDef)
    {μ ν : Fin g → ℂ} {D : MvPolynomial (Fin g) ℂ →ₗ[ℂ] (Fin g → ℂ) → ℂ}
    (hD : IsThetaGradient τ μ ν D) {N : PowerSeries (MvPolynomial (Fin g) ℂ)}
    {F : (Fin g → ℂ) → PowerSeries ℂ} (z : Fin g → ℂ)
    (h : ∀ q, PowerSeries.map (MvPolynomial.eval q) N = evalNegHom (F q)) :
    thetaMean τ μ ν z F =
      C (thetaWithCharacteristic τ μ ν z)⁻¹ * mk fun χ => D (coeff χ N) z := by
  ext χ
  rw [coeff_C_mul, coeff_mk, ← (hD.hasSum hτ _ _).tsum_eq, thetaMean, evalNegHom, coeff_rescale,
    coeff_mk, inv_mul_eq_div, ← mul_div_assoc, ← tsum_mul_left]
  congr 2
  ext p
  have h1 := congrArg (coeff χ) (h fun i => (p i : ℂ) + μ i)
  rw [coeff_map, evalNegHom, coeff_rescale] at h1
  rw [h1]
  ring

/-- The first term of such a series. -/
theorem gradient_coeff_zero {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : (τ.map Complex.im).PosDef)
    {μ ν : Fin g → ℂ} {D : MvPolynomial (Fin g) ℂ →ₗ[ℂ] (Fin g → ℂ) → ℂ}
    (hD : IsThetaGradient τ μ ν D) {N : PowerSeries (MvPolynomial (Fin g) ℂ)}
    {F : (Fin g → ℂ) → PowerSeries ℂ} (z : Fin g → ℂ)
    (h : ∀ q, PowerSeries.map (MvPolynomial.eval q) N = evalNegHom (F q))
    (hF : ∀ q, constantCoeff (F q) = 1) : D (coeff 0 N) z = thetaWithCharacteristic τ μ ν z := by
  rw [← (hD.hasSum hτ _ _).tsum_eq, thetaWithCharacteristic]
  congr 1
  ext p
  have h1 := congrArg (coeff 0) (h fun i => (p i : ℂ) + μ i)
  rw [coeff_map, evalNegHom, coeff_rescale, pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply,
    coeff_zero_eq_constantCoeff_apply, hF] at h1
  rw [coeff_zero_eq_constantCoeff_apply, h1, mul_one]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {A B : Fin g → ℝ → X} (S : EynardOrantin.SpectralCurve x ℓ A B)

/-- The series of operators `exp (∑ (-ħ)^(2h-2+n) / n! ∫_c ⋯ ∫_c ω^h_n)` for the forms `ω^h_n` of
the topological recursion and the chain `c = ∑ γ k + ∑ (∇_j / 2πi) B j`, where `I` takes the
integrals.  The variable `j` stands for `∇_j / 2πi`. -/
def chainOperator (I : (n : ℕ) → (Fin n → ℝ → X) → ((Fin n → X) → ℂ) → ℂ) {N : ℕ}
    (γ : Fin N → ℝ → X) : PowerSeries (MvPolynomial (Fin g) ℂ) :=
  (exp (MvPolynomial (Fin g) ℂ)).subst (mk fun χ => if χ = 0 then 0 else
    (-1) ^ χ * ∑ h ∈ Finset.range ((χ + 3) / 2), ∑ e : Fin (χ + 2 - 2 * h) → Fin N ⊕ Fin g,
      MvPolynomial.C (I _ (Sum.elim γ B ∘ e) (S.form h _) / (χ + 2 - 2 * h).factorial) *
        ∏ i, Sum.elim 1 MvPolynomial.X (e i))

/-- The values of the series of operators. -/
theorem map_chainOperator (I : (n : ℕ) → (Fin n → ℝ → X) → ((Fin n → X) → ℂ) → ℂ)
    (hI : ∀ f, I 0 Fin.elim0 f = f Fin.elim0) {N : ℕ} (γ : Fin N → ℝ → X) (q : Fin g → ℂ) :
    PowerSeries.map (MvPolynomial.eval q) (chainOperator S I γ) =
      evalNegHom ((exp ℂ).subst (mk fun χ => if χ = 0 then 0 else
        ∑ h ∈ Finset.range (χ + 2), ((χ + 2 - 2 * h).factorial : ℂ)⁻¹ *
          ∑ e : Fin (χ + 2 - 2 * h) → Fin N ⊕ Fin g, (∏ i, Sum.elim (fun _ => 1) q (e i)) *
            I (χ + 2 - 2 * h) (Sum.elim γ B ∘ e) (S.form h (χ + 2 - 2 * h)))) := by
  refine map_exp_subst (by simp) fun χ => ?_
  split_ifs with hχ
  · simp
  rw [map_mul, map_pow, map_neg, map_one, map_sum]
  refine congrArg _ (Finset.sum_subset_zero_on_sdiff (Finset.range_subset_range.2 (by omega))
    (fun h hh => ?_) fun h _ => ?_)
  · have hn : χ + 2 - 2 * h = 0 := by
      simp only [Finset.mem_sdiff, Finset.mem_range] at hh
      omega
    generalize χ + 2 - 2 * h = n at hn
    subst hn
    simp [Subsingleton.elim _ (Fin.elim0 : Fin 0 → ℝ → X), hI, EynardOrantin.SpectralCurve.form]
  · rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h3 : ∀ i, MvPolynomial.eval q (Sum.elim 1 MvPolynomial.X (e i)) =
        Sum.elim (fun _ => 1) q (e i) := fun i => by
      rcases e i with j | j <;> simp
    rw [map_mul, MvPolynomial.eval_C, map_prod]
    simp only [h3]
    ring

/-- The series of operators through integrals over the paths first and then over the cycles. -/
theorem chainOperator_eq (I : (n : ℕ) → (Fin n → ℝ → X) → ((Fin n → X) → ℂ) → ℂ) {N : ℕ}
    (γ : Fin N → ℝ → X) (hI : ∀ h n, 2 < 2 * h + n → ∀ (e : Fin n → Fin N ⊕ Fin g)
      (p : Equiv.Perm (Fin n)), I n (Sum.elim γ B ∘ e ∘ p) (S.form h n) =
        I n (Sum.elim γ B ∘ e) (S.form h n)) :
    chainOperator S I γ =
      (exp (MvPolynomial (Fin g) ℂ)).subst (mk fun χ => if χ = 0 then 0 else
        (-1) ^ χ * ∑ h ∈ Finset.range ((χ + 3) / 2),
          ∑ m ∈ Finset.HasAntidiagonal.antidiagonal (χ + 2 - 2 * h),
            ∑ a : Fin m.1 → Fin N, ∑ b : Fin m.2 → Fin g,
              MvPolynomial.C (I _ (Fin.append (γ ∘ a) (B ∘ b)) (S.form h _) /
                (m.1.factorial * m.2.factorial)) * ∏ i, MvPolynomial.X (b i)) := by
  rw [chainOperator]
  congr 2
  funext χ
  split_ifs with hχ
  · rfl
  refine congrArg _ (Finset.sum_congr rfl fun h hh => ?_)
  have h1 := sum_words (K := ℂ) (n := χ + 2 - 2 * h) (F := fun n (e : Fin n → Fin N ⊕ Fin g) =>
    MvPolynomial.C (I n (Sum.elim γ B ∘ e) (S.form h n)) *
      ∏ i, (Sum.elim 1 MvPolynomial.X (e i) : MvPolynomial (Fin g) ℂ)) fun p e => by
    have h2 := hI h (χ + 2 - 2 * h) (by rw [Finset.mem_range] at hh; omega) e p
    refine congrArg₂ (fun u v => MvPolynomial.C u * v) h2 ?_
    exact Equiv.prod_comp p fun i => (Sum.elim 1 MvPolynomial.X (e i) : MvPolynomial (Fin g) ℂ)
  have h2 (c : ℂ) (u : ℂ) (P : MvPolynomial (Fin g) ℂ) :
      MvPolynomial.C (u / c) * P = c⁻¹ • (MvPolynomial.C u * P) := by
    rw [MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul, div_eq_inv_mul]
  simp only [h2]
  refine h1.trans (Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => congrArg _ (congrArg₂ (fun u v => MvPolynomial.C u * v) ?_ ?_))
  · refine congrArg (fun c => I _ c _) (funext fun k => ?_)
    exact k.addCases (by simp) (by simp)
  · rw [Fin.prod_univ_add]
    simp

end TopologicalRecursion

end
