/-
The explicit formula for the non-perturbative root.
-/
import Canon.Lemmas.FurtherTheory.RamifiedRoot.Cases
import Canon.Lemmas.FurtherTheory.RamifiedRoot.Exists
import Canon.Lemmas.TopologicalRecursion.BranchPrimitive.Integrable
import Canon.Lemmas.TopologicalRecursion.ChainOperator
import Canon.Lemmas.TopologicalRecursion.PermutedIntegrals

/-!
# The explicit formula for the non-perturbative root

The kernels of Borot and Eynard are products of an exponential, of prime forms and of a quotient of
theta functions to which a series of differential operators is applied.  The operators are made of
the integrals of the forms of the topological recursion.

## Main results

* `TopologicalRecursion.isRamifiedRoot_iff`: the root of the kernel that is compared with the
  coloured Jones polynomials, through this formula.
-/

noncomputable section

open Filter Set RiemannSurface FurtherTheory PowerSeries
open scoped Topology Manifold ContDiff Real

namespace TopologicalRecursion

variable {g : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [CompactSpace X] [ConnectedSpace X] {x ℓ : X → ℂ} {A B : Fin g → ℝ → X}
  (S : EynardOrantin.SpectralCurve x ℓ A B) {η : Fin g → X → ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}
  {σ : X → X} {vA vB : Fin g → ℝ → ℂ} {μ ν : Fin g → ℂ} {γ : ℝ → X} {v z : ℝ → ℂ} {ħ r : ℂ}
  {T : PowerSeries ℂ}

/-- The exponential and the theta function of the explicit formula, for the parts of the paths. -/
theorem tendsto_exp_mul_theta (hη : IsPeriodData A B η τ) (hσ : IsInversion x ℓ σ)
    (hv : IsLogBranch ℓ γ v) (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ γ)
    (hdu : IntervalIntegrable (formAlong S.du γ) MeasureTheory.volume 0 1) (ζ : Fin g → ℂ) :
    Tendsto (fun s => Complex.exp (((∫ t in (0 : ℝ)..1, cut s v t * formAlong S.du (cut s γ) t) +
      ∫ t in (0 : ℝ)..1, (-cut s v) t * formAlong S.du (σ ∘ cut s γ) t) / ħ) *
        thetaWithCharacteristic τ μ ν
          (ζ + fun i => integralAlong (η i) (cut s γ) + integralAlong (η i) (σ ∘ cut s γ)))
      (𝓝[>] 0) (𝓝 (Complex.exp (((∫ t in (0 : ℝ)..1, v t * formAlong S.du γ t) +
        ∫ t in (0 : ℝ)..1, (-v) t * formAlong S.du (σ ∘ γ) t) / ħ) * thetaWithCharacteristic τ μ ν
          (ζ + fun i => integralAlong (η i) γ + integralAlong (η i) (σ ∘ γ)))) := by
  have hγ1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ := hγ.of_le (by simp)
  have hσγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (σ ∘ γ) :=
    ((Supplements.RamifiedRoot.contMDiff_real hσ.contMDiff).of_le le_top).comp hγ1
  have h1 : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have h2 := Supplements.RamifiedRoot.formAlong_du_comp (S := S) hσ hγ1
  have h3 := (tendsto_integral (hdu.continuousOn_mul (h1 ▸ hv.1))).add
    (tendsto_integral ((h2 ▸ hdu.neg).continuousOn_mul (h1 ▸ hv.1.neg)))
  have h4 : Tendsto (fun s i => (∫ t in s..1, formAlong (η i) γ t) +
      ∫ t in s..1, formAlong (η i) (σ ∘ γ) t) (𝓝[>] (0 : ℝ))
        (𝓝 fun i => integralAlong (η i) γ + integralAlong (η i) (σ ∘ γ)) :=
    tendsto_pi_nhds.2 fun i => (tendsto_integral_right
      (Supplements.RamifiedRoot.continuousOn_formAlong hγ1 fun t _ => hη.holomorphic i _)).add
        (tendsto_integral_right
          (Supplements.RamifiedRoot.continuousOn_formAlong hσγ fun t _ => hη.holomorphic i _))
  have h5 := ((Checks.RiemannTheta.differentiable_thetaWithCharacteristic
    (Marking.isSymm_and_posDef hη).2 μ ν).continuous.tendsto _).comp (h4.const_add ζ)
  refine ((h3.div_const ħ).cexp.mul h5).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  have h6 := integral_mul_formAlong_cut hs' v S.du γ
  have h7 := integral_mul_formAlong_cut hs' (-v) S.du (σ ∘ γ)
  simp only [Function.comp_apply, ← integralAlong_cut hs', ← h6, ← h7]
  rfl

/-- The root of the kernel through the series of operators. -/
private theorem isRamifiedRoot_iff_chainOperator {hη : IsPeriodData A B η τ}
    {hσ : IsInversion x ℓ σ} (h0 : γ 0 ∈ S.ramification)
    (hdu : IntervalIntegrable (formAlong S.du γ) MeasureTheory.volume 0 1) :
    let action (γ : ℝ → X) (v : ℝ → ℂ) : ℂ := ∫ t in (0 : ℝ)..1, v t * formAlong S.du γ t
    let ζ := thetaArgument τ (fun i => action (A i) (vA i)) (fun i => action (B i) (vB i)) ħ
    let a : Fin g → ℂ := fun i => integralAlong (η i) γ + integralAlong (η i) (σ ∘ γ)
    IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ r T ↔
      (∀ i, IsLogBranch ℓ (A i) (vA i) ∧ IsLogBranch ℓ (B i) (vB i)) ∧ IsLogBranch ℓ γ v ∧
        ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ γ ∧ (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ S.ramification ↔ s = 0) ∧
        ContinuousOn z (Icc 0 1) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t) ∧
        r ≠ 0 ∧ constantCoeff T = 1 ∧ ∃ D E, IsThetaGradient τ μ ν D ∧
          Tendsto (fun s => z s * primeFactor S ![cut s γ, σ ∘ cut s γ]) (𝓝[>] 0) (𝓝 E) ∧
          (C r * T) ^ 2 = C (Complex.exp ((action γ v + action (σ ∘ γ) (-v)) / ħ) * E) *
            (mk fun χ => D (coeff χ (chainOperator S (iteratedFinitePart z) ![γ, σ ∘ γ])) (ζ + a)) *
              (mk fun χ => D (coeff χ (chainOperator S iteratedIntegral ![])) ζ)⁻¹ := by
  intro action ζ a
  have hτ := (Marking.isSymm_and_posDef hη).2
  have key := Supplements.RamifiedRoot.isRamifiedRoot_and_mem_iff (S := S) (hη := hη) (hσ := hσ)
    (vA := vA) (vB := vB) (μ := μ) (ν := ν) (γ := γ) (v := v) (z := z) (ħ := ħ) (r := r) (T := T)
  rw [and_iff_left h0] at key
  rw [key]
  set ϑ := thetaWithCharacteristic τ μ ν with hϑ
  set F : (Fin g → ℂ) → PowerSeries ℂ := fun p =>
    finitePartSeries S z (Sum.elim (fun _ => 1) p) (Sum.elim ![γ, σ ∘ γ] B) with hF
  set G : (Fin g → ℂ) → PowerSeries ℂ := fun p => chainSeries S p B with hG
  have hN1 (q : Fin g → ℂ) : PowerSeries.map (MvPolynomial.eval q)
      (chainOperator S (iteratedFinitePart z) ![γ, σ ∘ γ]) = evalNegHom (F q) :=
    map_chainOperator S (iteratedFinitePart z) (fun _ => rfl) ![γ, σ ∘ γ] q
  have hN2 (q : Fin g → ℂ) : PowerSeries.map (MvPolynomial.eval q)
      (chainOperator S iteratedIntegral ![]) = evalNegHom (G q) := by
    refine (map_chainOperator S iteratedIntegral (fun _ => rfl) ![] q).trans (congrArg _ ?_)
    refine Eq.trans ?_ (chainSeries_comp_equiv S q B (Equiv.emptySum (Fin 0) (Fin g)))
    refine Eq.trans (rfl : _ = chainSeries S (Sum.elim (fun _ : Fin 0 => 1) q) (Sum.elim ![] B)) ?_
    congr 1 <;> ext (i | i) <;> first | exact i.elim0 | rfl
  have hF1 (q) : constantCoeff (F q) = 1 := constantCoeff_finitePartSeries S z _ _
  have hG1 (q) : constantCoeff (G q) = 1 := constantCoeff_chainSeries S _ _
  have hkernel (h : ∀ i, IsLogBranch ℓ (A i) (vA i) ∧ IsLogBranch ℓ (B i) (vB i))
      (hv : IsLogBranch ℓ γ v) (s : ℝ) : (nonperturbativeKernel S (γ := ![cut s γ, σ ∘ cut s γ])
        (v := ![cut s v, -cut s v]) h (Fin.forall_fin_two.2
          ⟨isLogBranch_cut hv s, (isLogBranch_cut hv s).neg hσ⟩) μ ν ħ).1 =
      Complex.exp ((action (cut s γ) (cut s v) + action (σ ∘ cut s γ) (-cut s v)) / ħ) *
        ϑ (ζ + fun i => integralAlong (η i) (cut s γ) + integralAlong (η i) (σ ∘ cut s γ)) *
          primeFactor S ![cut s γ, σ ∘ cut s γ] / ϑ ζ := by
    rw [nonperturbativeKernel_eq S μ ν ħ h _ hη]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hmean {D} (hD : IsThetaGradient τ μ ν D) : IsRamifiedRoot.thetaQuotient τ μ ν ζ a F G =
      C ((ϑ (ζ + a))⁻¹ * ϑ ζ) *
        (mk fun χ => D (coeff χ (chainOperator S (iteratedFinitePart z) ![γ, σ ∘ γ])) (ζ + a)) *
          (mk fun χ => D (coeff χ (chainOperator S iteratedIntegral ![])) ζ)⁻¹ := by
    rw [IsRamifiedRoot.thetaQuotient, thetaMean_eq hτ hD _ hN1, thetaMean_eq hτ hD _ hN2,
      PowerSeries.mul_inv_rev, PowerSeries.C_inv, inv_inv, map_mul]
    ring
  constructor
  · rintro ⟨h, hv, h1, h2, h3, h4, hr, h5, h6, h7⟩
    obtain ⟨D, hD, -⟩ := existsUnique_isThetaGradient hτ μ ν
    obtain ⟨hϑa, hϑ0⟩ := (exists_sq_eq_thetaMean_iff hF1 hG1).1 ⟨T, h6, h7⟩
    have hnum := tendsto_exp_mul_theta (τ := τ) (μ := μ) (ν := ν) (ħ := ħ) S hη hσ hv h1 hdu ζ
    have hL : Complex.exp ((action γ v + action (σ ∘ γ) (-v)) / ħ) * ϑ (ζ + a) ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) hϑa
    refine ⟨h, hv, h1, h2, h3, h4, hr, h7, D,
      r ^ 2 * ϑ ζ / (Complex.exp ((action γ v + action (σ ∘ γ) (-v)) / ħ) * ϑ (ζ + a)), hD, ?_, ?_⟩
    · refine ((h5.mul_const (ϑ ζ)).div hnum hL).congr' ?_
      filter_upwards [hnum.eventually_ne hL] with s hs
      rw [Pi.div_apply, hkernel h hv s, div_eq_iff hs, mul_assoc, div_mul_cancel₀ _ hϑ0]
      ring
    · have h8 : T ^ 2 = IsRamifiedRoot.thetaQuotient τ μ ν ζ a F G := h6
      rw [mul_pow, h8, hmean hD, ← map_pow, ← mul_assoc, ← mul_assoc, ← map_mul]
      congr 3
      field_simp
  · rintro ⟨h, hv, h1, h2, h3, h4, hr, h7, D, E, hD, hE, h5⟩
    have hnum := tendsto_exp_mul_theta (τ := τ) (μ := μ) (ν := ν) (ħ := ħ) S hη hσ hv h1 hdu ζ
    have h6 := congrArg constantCoeff h5
    rw [map_pow, map_mul, map_mul, map_mul, constantCoeff_C, constantCoeff_C, h7, mul_one,
      PowerSeries.constantCoeff_inv, ← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply, coeff_mk, coeff_mk, gradient_coeff_zero hτ hD _ hN1 hF1,
      gradient_coeff_zero hτ hD _ hN2 hG1, ← hϑ] at h6
    have h8 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
    have hϑ0 : ϑ ζ ≠ 0 := fun h => h8 (by rw [h6, h, inv_zero, mul_zero])
    have hϑa : ϑ (ζ + a) ≠ 0 := fun h => h8 (by rw [h6, h, mul_zero, zero_mul])
    refine ⟨h, hv, h1, h2, h3, h4, hr, ?_, ?_, h7⟩
    · have h9 := (hE.mul hnum).div_const (ϑ ζ)
      rw [show r ^ 2 = E * (Complex.exp ((action γ v + action (σ ∘ γ) (-v)) / ħ) * ϑ (ζ + a)) / ϑ ζ
        by rw [h6]; ring]
      refine h9.congr fun s => ?_
      rw [hkernel h hv s]
      ring
    · refine Eq.trans ?_ (hmean hD).symm
      refine mul_left_cancel₀ (a := C (r ^ 2)) (by simpa using hr) ?_
      rw [map_pow, ← mul_pow, h5, ← map_pow, ← mul_assoc, ← mul_assoc, ← map_mul]
      congr 3
      rw [h6]
      field_simp

/-- **The explicit formula.**  Let the path `γ` lead from a ramification point `o` to the point `p`,
and let it meet no other.  The square root `J^np(p) = r T` of `ψ^[2|2](p, o; σ p, σ o)` is given by
`(r T)² = exp (ħ⁻¹ ∫ v du) · E · {N} ϑ(ζ + a) / {N₀} ϑ(ζ)`, integrated over `γ` and its image under
the involution `σ`. -/
theorem isRamifiedRoot_iff {hη : IsPeriodData A B η τ} {hσ : IsInversion x ℓ σ}
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ γ) (h0 : γ 0 ∈ S.ramification)
    (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification) (hB : ∀ i s, B i s ∉ S.ramification)
    {action : (ℝ → X) → (ℝ → ℂ) → ℂ}
    (haction : ∀ γ v, action γ v = ∫ t in (0 : ℝ)..1, v t * formAlong S.du γ t) {ζ a : Fin g → ℂ}
    (hζ : ζ = thetaArgument τ (fun i => action (A i) (vA i)) (fun i => action (B i) (vB i)) ħ)
    (ha : ∀ i, a i = integralAlong (η i) γ + integralAlong (η i) (σ ∘ γ))
    {N : ((n : ℕ) → (Fin n → ℝ → X) → ((Fin n → X) → ℂ) → ℂ) → (k : ℕ) → (Fin k → ℝ → X) →
      PowerSeries (MvPolynomial (Fin g) ℂ)}
    (hN : ∀ I k Γ, N I k Γ = (exp (MvPolynomial (Fin g) ℂ)).subst (mk fun χ => if χ = 0 then 0 else
      (-1) ^ χ * ∑ h ∈ Finset.range ((χ + 3) / 2),
        ∑ m ∈ Finset.HasAntidiagonal.antidiagonal (χ + 2 - 2 * h),
          ∑ e : Fin m.1 → Fin k, ∑ j : Fin m.2 → Fin g,
            MvPolynomial.C (I _ (Fin.append (Γ ∘ e) (B ∘ j)) (S.form h _) /
              (m.1.factorial * m.2.factorial)) * ∏ i, MvPolynomial.X (j i))) :
    IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ r T ↔
      (∀ i, IsLogBranch ℓ (A i) (vA i) ∧ IsLogBranch ℓ (B i) (vB i)) ∧ IsLogBranch ℓ γ v ∧
        ContinuousOn z (Icc 0 1) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t) ∧
        r ≠ 0 ∧ constantCoeff T = 1 ∧
        ∃ (D : MvPolynomial (Fin g) ℂ →ₗ[ℂ] (Fin g → ℂ) → ℂ) (E : ℂ),
          (∀ (d : ℕ) (j : Fin d → Fin g) (w : Fin g → ℂ), D (∏ i, MvPolynomial.X (j i)) w =
            (2 * π * Complex.I)⁻¹ ^ d *
              iteratedFDeriv ℂ d (thetaWithCharacteristic τ μ ν) w fun i => Pi.single (j i) 1) ∧
          Tendsto (fun s => z s * primeFactor S ![cut s γ, σ ∘ cut s γ]) (𝓝[>] 0) (𝓝 E) ∧
          (C r * T) ^ 2 = C (Complex.exp ((action γ v + action (σ ∘ γ) (-v)) / ħ) * E) *
            (mk fun χ => D (coeff χ (N (iteratedFinitePart z) 2 ![γ, σ ∘ γ])) (ζ + a)) *
              (mk fun χ => D (coeff χ (N iteratedIntegral 0 ![])) ζ)⁻¹ := by
  obtain rfl := funext₂ haction
  obtain rfl := funext ha
  obtain rfl := funext₃ hN
  subst hζ
  have h2 : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ S.ramification ↔ s = 0 := fun s hs =>
    ⟨fun h => by_contra fun h2 => h1 s ⟨hs.1.lt_of_ne' h2, hs.2⟩ h, fun h => h ▸ h0⟩
  have hγ1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ := hγ.of_le (by simp)
  have hN1 (hz : ContinuousOn z (Icc 0 1))
      (hz2 : ∀ s ∈ Icc (0 : ℝ) 1, z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t) :=
    chainOperator_eq S (iteratedFinitePart z) ![γ, σ ∘ γ] fun h n hn e p => by
      obtain ⟨h3, h4⟩ := Supplements.RamifiedRoot.exists_hasFinitePart_of_mem_ramification hσ hγ1
        h0 h1 (fun i s _ => hB i s) hz hz2
      exact iteratedFinitePart_comp_perm hn h3 (fun i => (h4 (e i)).1) (fun i => (h4 (e i)).2) p
  have hN2 := chainOperator_eq S iteratedIntegral ![] fun h n hn e p => by
    refine iteratedIntegral_comp_perm hn (γ := Sum.elim ![] B ∘ e) (fun i => ?_) (fun i s _ => ?_) p
    · rcases h3 : e i with j | j
      · exact j.elim0
      · simpa [h3] using (S.isMarking.contMDiff j).2
    · rcases h3 : e i with j | j
      · exact j.elim0
      · simpa [h3] using hB j s
  constructor
  · intro h
    obtain ⟨-, -, -, -, -, hz, hz2, -⟩ := id h
    obtain ⟨h3, h4, -, -, -, -, h5, h6, D, E, hD, hE, h7⟩ := (isRamifiedRoot_iff_chainOperator S h0
      (intervalIntegrable_formAlong_du_of_sq hγ1 h0 hz hz2)).1 h
    rw [hN1 hz hz2, hN2] at h7
    exact ⟨h3, h4, hz, hz2, h5, h6, D, E, hD, hE, h7⟩
  · rintro ⟨h3, h4, hz, hz2, h5, h6, D, E, hD, hE, h7⟩
    refine (isRamifiedRoot_iff_chainOperator S h0
      (intervalIntegrable_formAlong_du_of_sq hγ1 h0 hz hz2)).2
        ⟨h3, h4, hγ, h2, hz, hz2, h5, h6, D, E, hD, hE, ?_⟩
    rw [hN1 hz hz2, hN2]
    exact h7

end TopologicalRecursion

end
