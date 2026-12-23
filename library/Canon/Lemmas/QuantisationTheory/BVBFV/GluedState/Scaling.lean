/-
Pairings along a seam and fibre integrals of series times monomials.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Product
import Canon.Lemmas.FieldTheory.BVBFV.VectorField
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.GaussianStokes
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Expansion
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Linear
import Canon.FieldTheoryResults.BVBFV.FibreIntegral

/-!
# Monomial factors of states under gluing

The normalised state is a monomial times the sum over graphs.  The contraction and the pairing
along a seam of two such series are the product of the monomials times those of the sums, and a
fibre integral commutes with a monomial factor without change of its Gaussian factor.

## Main results

* `QuantisationTheory.BVBFV.GluedState.seamContractible_smul`
* `QuantisationTheory.BVBFV.GluedState.isCompositeSeamPairing_smul`
* `FieldTheoryResults.BVBFV.IsFibreIntegral.smul`
-/

open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedState

/-- A monomial times its inverse is one. -/
theorem constantCoefficient_inv_mul {z : ℂ} (hz : z ≠ 0) (e : ℤ) :
    constantCoefficient z⁻¹ (-e) * constantCoefficient z e = 1 := by
  simp only [constantCoefficient, hbarMonomial, ← map_mul]
  rw [mul_mul_mul_comm, ← map_mul, ← LaurentPolynomial.T_add, inv_mul_cancel₀ hz,
    neg_add_cancel, LaurentPolynomial.T_zero, map_one, mul_one, map_one]

section Seam

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂}
  {ι : Type}

/-- A kernel times a number. -/
theorem exists_scaledKernel {k : ℕ} (z : ℂ) (κ : SeamKernel G k) (deg : Fin k → ℕ) :
    ∃ κ' : SeamKernel G k, IsBlockHomogeneous G κ deg → IsBlockHomogeneous G κ' deg ∧
      (∀ fs, kernelIntegrand G fs κ' = fun x y w => z * kernelIntegrand G fs κ x y w) ∧
      ∀ μ x y w, kernelProduct G κ' μ x y w = z * kernelProduct G κ μ x y w ∧
        kernelProduct G μ κ' x y w = z * kernelProduct G μ κ x y w := by
  by_cases h : IsBlockHomogeneous G κ deg
  · obtain ⟨κ', h₁, h₂, h₃⟩ := exists_kernel_sum ({()} : Finset Unit) (fun _ => z) (fun _ => κ)
      fun _ _ => h
    exact ⟨κ', fun _ => ⟨h₁, fun fs => by simpa using h₂ fs, fun μ x y w => by
      simpa using h₃ μ x y w⟩⟩
  · exact ⟨κ, fun h' => absurd h' h⟩

/-- An integrand times a number. -/
theorem isConfigurationIntegrable_const_mul {k : ℕ} (z : ℂ)
    {F : (Fin 0 → P.M) → (Fin k → G.S) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ}
    (h : IsConfigurationIntegrable P.orientation G.seamOrientation F) :
    IsConfigurationIntegrable P.orientation G.seamOrientation fun x y w => z * F x y w :=
  h.mul_left z

variable {f₁ : List (c₁.gaugeData.variables ι).Point → StateRing}
  {f₂ : List (c₂.gaugeData.variables ι).Point → StateRing}
  {a : List (c₁.gaugeData.variables ι).Point} {b : List (c₂.gaugeData.variables ι).Point}

section Kernels

variable {k : ℕ} {i : Fin k → ι} {q : Fin k → Fin (n + 1)} {K : ℕ} {e : ℤ} {κ : SeamKernel G k}

/-- A monomial multiple of the first functional has multiples of its kernels. -/
theorem exists_isSeamKernelB_smul (h : IsSeamKernelB G f₁ a i q K e κ) (z : ℂ) (d : ℤ) :
    ∃ κ', IsSeamKernelB G (constantCoefficient z d • f₁) a i q K (e + d) κ' ∧
      ∀ μ x y w, kernelProduct G κ' μ x y w = z * kernelProduct G κ μ x y w := by
  obtain ⟨κ', h'⟩ := exists_scaledKernel G z κ fun r => n - (q r : ℕ)
  obtain ⟨h₁, h₂, h₃⟩ := h' h.1
  refine ⟨κ', ⟨h₁, fun β => ?_⟩, fun μ x y w => (h₃ μ x y w).1⟩
  obtain ⟨hi, hv⟩ := h.2 β
  rw [h₂]
  refine ⟨isConfigurationIntegrable_const_mul G z hi, ?_⟩
  show (PowerSeries.coeff K (constantCoefficient z d * f₁ _)).coeff (e + d) = _
  rw [coeff_constantCoefficient_mul_stateRing, add_sub_cancel_right, hv,
    configurationIntegral_mul_left]

/-- So has one of the second functional. -/
theorem exists_isSeamKernelA_smul (h : IsSeamKernelA G f₂ b i q K e κ) (z : ℂ) (d : ℤ) :
    ∃ κ', IsSeamKernelA G (constantCoefficient z d • f₂) b i q K (e + d) κ' ∧
      ∀ μ x y w, kernelProduct G μ κ' x y w = z * kernelProduct G μ κ x y w := by
  obtain ⟨κ', h'⟩ := exists_scaledKernel G z κ fun r => (q r : ℕ)
  obtain ⟨h₁, h₂, h₃⟩ := h' h.1
  refine ⟨κ', ⟨h₁, fun α => ?_⟩, fun μ x y w => (h₃ μ x y w).2⟩
  obtain ⟨hi, hv⟩ := h.2 α
  rw [h₂]
  refine ⟨isConfigurationIntegrable_const_mul G z hi, ?_⟩
  show (PowerSeries.coeff K (constantCoefficient z d * f₂ _)).coeff (e + d) = _
  rw [coeff_constantCoefficient_mul_stateRing, add_sub_cancel_right, hv,
    configurationIntegral_mul_left]

end Kernels

/-- **Monomial multiples of functionals that can be contracted can be contracted.** -/
theorem seamContractible_smul (h : SeamContractible G f₁ f₂) {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0)
    (hz₂ : z₂ ≠ 0) (d₁ d₂ : ℤ) :
    SeamContractible G (constantCoefficient z₁ d₁ • f₁) (constantCoefficient z₂ d₂ • f₂) := by
  have h0 : ∀ {G' : GradedSpace.{0}} {f : List G'.Point → StateRing} {l K} (z : ℂ) (d e : ℤ),
      (PowerSeries.coeff K (f l)).coeff (e - d) = 0 →
        (PowerSeries.coeff K ((constantCoefficient z d • f) l)).coeff e = 0 :=
    fun {_ f l K} z d e he => by
      show (PowerSeries.coeff K (constantCoefficient z d * f l)).coeff e = _
      rw [coeff_constantCoefficient_mul_stateRing, he, mul_zero]
  have hinv : ∀ {G' : GradedSpace.{0}} {f : List G'.Point → StateRing} {z : ℂ} (d : ℤ), z ≠ 0 →
      constantCoefficient z⁻¹ (-d) • constantCoefficient z d • f = f := fun d hz => by
    rw [smul_smul, constantCoefficient_inv_mul hz, one_smul]
  refine ⟨fun a K => ?_, fun a k i q K e => ?_, fun b k i q K e => ?_, fun a k i K => ?_,
    fun b k i K => ?_, fun a b k i K₁ K₂ e₁ e₂ κ μ hκ hμ => ?_⟩
  · obtain ⟨m, hm⟩ := h.vanish a K
    exact ⟨m, fun k hk K' hK' i q β => AddMonoidAlgebra.ext (Finsupp.ext fun e =>
      h0 z₁ d₁ e (by rw [hm k hk K' hK' i q β]; rfl))⟩
  · obtain ⟨κ, hκ⟩ := h.kernelB a i q K (e - d₁)
    obtain ⟨κ', hκ', -⟩ := exists_isSeamKernelB_smul G hκ z₁ d₁
    exact ⟨κ', by rwa [sub_add_cancel] at hκ'⟩
  · obtain ⟨κ, hκ⟩ := h.kernelA b i q K (e - d₂)
    obtain ⟨κ', hκ', -⟩ := exists_isSeamKernelA_smul G hκ z₂ d₂
    exact ⟨κ', by rwa [sub_add_cancel] at hκ'⟩
  · obtain ⟨S, hS⟩ := h.finiteB a i K
    exact ⟨S.image (· + d₁), fun e he q β => h0 z₁ d₁ e (hS _ (fun hs => he
      (Finset.mem_image.2 ⟨_, hs, sub_add_cancel _ _⟩)) q β)⟩
  · obtain ⟨S, hS⟩ := h.finiteA b i K
    exact ⟨S.image (· + d₂), fun e he q α => h0 z₂ d₂ e (hS _ (fun hs => he
      (Finset.mem_image.2 ⟨_, hs, sub_add_cancel _ _⟩)) q α)⟩
  · choose κ' hκ' hκp using fun q => exists_isSeamKernelB_smul G (hκ q) z₁⁻¹ (-d₁)
    choose μ' hμ' hμp using fun q => exists_isSeamKernelA_smul G (hμ q) z₂⁻¹ (-d₂)
    rw [hinv d₁ hz₁] at hκ'
    rw [hinv d₂ hz₂] at hμ'
    have hi := isConfigurationIntegrable_const_mul G (z₁ * z₂)
      (h.integrable a b i K₁ K₂ _ _ κ' μ' hκ' hμ')
    refine (congrArg _ (funext fun x => funext fun y => funext fun v => ?_)).mp hi
    simp only [signedKernelSum, Finset.mul_sum, hκp, hμp]
    refine Finset.sum_congr rfl fun q _ => ?_
    field_simp

variable [Fintype ι]

/-- **The contraction of monomial multiples** is the multiple of the contraction. -/
theorem isCompositeSeamContraction_smul {a : List (c₁.gaugeData.variables ι).Point}
    {c : List (c₂.gaugeData.variables ι).Point} {w : StateRing}
    (h : IsCompositeSeamContraction G f₁ f₂ a c w) (z₁ z₂ : ℂ) (d₁ d₂ : ℤ) :
    IsCompositeSeamContraction G (constantCoefficient z₁ d₁ • f₁) (constantCoefficient z₂ d₂ • f₂)
      a c (constantCoefficient z₁ d₁ * constantCoefficient z₂ d₂ * w) := by
  intro K
  obtain ⟨m, κ₁, κ₂, h0, hk, hint, hval⟩ := h K
  choose κ₁' hκ₁' using fun k (i : Fin k → ι) (q : Fin k → Fin (n + 1)) (K' : ℕ) (e : ℤ) =>
    exists_scaledKernel G z₁ (κ₁ k i q K' (e - d₁)) fun r => n - (q r : ℕ)
  choose κ₂' hκ₂' using fun k (i : Fin k → ι) (q : Fin k → Fin (n + 1)) (K' : ℕ) (e : ℤ) =>
    exists_scaledKernel G z₂ (κ₂ k i q K' (e - d₂)) fun r => (q r : ℕ)
  have hsum : ∀ k ≤ m, ∀ (i : Fin k → ι), ∀ K₁ ≤ K, ∀ K₂ ≤ K, ∀ e e',
      signedKernelSum G ((c₁.gaugeData.variables ι).listDegree a) (fun q => κ₁' k i q K₁ e)
          (fun q => κ₂' k i q K₂ e') = fun x y v =>
        z₁ * z₂ * signedKernelSum G ((c₁.gaugeData.variables ι).listDegree a)
          (fun q => κ₁ k i q K₁ (e - d₁)) (fun q => κ₂ k i q K₂ (e' - d₂)) x y v := by
    intro k hkm i K₁ hK₁ K₂ hK₂ e e'
    funext x y v
    simp only [signedKernelSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [((hκ₁' k i q K₁ e (hk k hkm i q K₁ hK₁ _).1.1).2.2 _ x y v).1,
      ((hκ₂' k i q K₂ e' (hk k hkm i q K₂ hK₂ _).2.1).2.2 _ x y v).2]
    ring
  refine ⟨m, κ₁', κ₂', fun k hkm K' hK' i q β => ?_, fun k hkm i q K' hK' e => ?_,
    fun k hkm i K' hK' e e' => ?_, fun e => ?_⟩
  · refine AddMonoidAlgebra.ext (Finsupp.ext fun e => ?_)
    show (PowerSeries.coeff K' (constantCoefficient z₁ d₁ * f₁ _)).coeff e = _
    rw [coeff_constantCoefficient_mul_stateRing, h0 k hkm K' hK' i q β]
    simp
  · obtain ⟨hB, hA⟩ := hk k hkm i q K' hK' (e - d₁), hk k hkm i q K' hK' (e - d₂)
    obtain ⟨h₁, h₁i, -⟩ := hκ₁' k i q K' e hB.1.1
    obtain ⟨h₂, h₂i, -⟩ := hκ₂' k i q K' e hA.2.1
    refine ⟨⟨h₁, fun β => ?_⟩, ⟨h₂, fun α => ?_⟩⟩
    · obtain ⟨hi, hv⟩ := hB.1.2 β
      rw [h₁i]
      refine ⟨isConfigurationIntegrable_const_mul G z₁ hi, ?_⟩
      show (PowerSeries.coeff K' (constantCoefficient z₁ d₁ * f₁ _)).coeff e = _
      rw [coeff_constantCoefficient_mul_stateRing, hv, configurationIntegral_mul_left]
    · obtain ⟨hi, hv⟩ := hA.2.2 α
      rw [h₂i]
      refine ⟨isConfigurationIntegrable_const_mul G z₂ hi, ?_⟩
      show (PowerSeries.coeff K' (constantCoefficient z₂ d₂ * f₂ _)).coeff e = _
      rw [coeff_constantCoefficient_mul_stateRing, hv, configurationIntegral_mul_left]
  · rw [hsum k hkm i K' hK' (K - K') (Nat.sub_le _ _)]
    exact isConfigurationIntegrable_const_mul G _ (hint k hkm i K' hK' _ _)
  · rw [mul_assoc, coeff_constantCoefficient_mul_stateRing, coeff_constantCoefficient_mul_stateRing,
      hval, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hkm => ?_
    simp only [Finset.mul_sum, mul_finsum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun K' hK' => ?_
    refine (finsum_comp_equiv (Equiv.subRight d₁)).symm.trans (finsum_congr fun e₁ => ?_)
    rw [hsum k (Nat.le_of_lt_succ (Finset.mem_range.1 hkm)) i K'
        (Nat.le_of_lt_succ (Finset.mem_range.1 hK')) (K - K') (Nat.sub_le _ _),
      configurationIntegral_mul_left]
    simp only [Equiv.subRight_apply]
    rw [show e - d₁ - d₂ - (e₁ - d₁) - (k : ℤ) = e - e₁ - k - d₂ by ring]
    ring

/-- **The pairing of monomial multiples** is the multiple of the pairing. -/
theorem isCompositeSeamPairing_smul {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (h : IsCompositeSeamPairing G f₁ f₂ F) (z₁ z₂ : ℂ) (d₁ d₂ : ℤ) :
    IsCompositeSeamPairing G (constantCoefficient z₁ d₁ • f₁) (constantCoefficient z₂ d₂ • f₂)
      ((constantCoefficient z₁ d₁ * constantCoefficient z₂ d₂) • F) := by
  obtain ⟨hF, r₁, r₂, hr, hl⟩ := h
  refine ⟨Submodule.smul_mem _ _ hF, r₁, r₂, hr, fun l => ?_⟩
  obtain ⟨w, hw, hw0, hsum⟩ := hl l
  set C := constantCoefficient z₁ d₁ * constantCoefficient z₂ d₂
  refine ⟨fun a b => C * w a b,
    fun s hs hsp => isCompositeSeamContraction_smul G (hw s hs hsp) z₁ z₂ d₁ d₂,
    fun s hs hsp => by simp [hw0 s hs hsp], ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, hsum, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun s _ => mul_left_comm _ _ _)

end Seam

section Integral

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {aPart : Set N} {ι ρ ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ρ']
  {deg : ρ → ℕ} {deg' : ρ' → ℕ} {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ}
  {F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing}
  {Ψ₀ : List (compositeSpace n N ι ρ' aPart deg').Point → StateRing} {κ : LaurentSeries ℂ}

/-- **A fibre integral of a multiple**, over the same subspace and with the same Gaussian factor. -/
theorem _root_.FieldTheoryResults.BVBFV.IsFibreIntegral.smul {L : Submodule ℝ (Bool × ι × ρ → ℝ)}
    (h : IsFibreIntegral n aPart deg deg' M L F Ψ₀ κ) (b : LaurentPolynomial ℂ) :
    IsFibreIntegral n aPart deg deg' M L ((PowerSeries.C b : StateRing) • F)
      ((PowerSeries.C b : StateRing) • Ψ₀) κ := by
  obtain ⟨m, de, e, f, σ, q, g, hL, h1, h2, h3, h4, h5, h6, h7, h8, hg, hg0, hF, hΨ, hκ⟩ := h
  refine ⟨m, de, e, f, σ, q, (PowerSeries.C b : StateRing) • g, hL, h1, h2, h3, h4, h5, h6, h7,
    h8, Submodule.smul_mem _ _ hg, fun r s => ?_, ?_, fun l K => ?_, hκ⟩
  · rw [Pi.smul_apply, smul_eq_mul, PowerSeries.coeff_C_mul, hg0, mul_zero]
  · rw [comap_smul, hF, mul_smul']
  · obtain ⟨hfin, hval⟩ := hΨ l K
    simp only [iterate_seriesContraction_smul, Pi.smul_apply, smul_eq_mul, PowerSeries.coeff_C_mul]
    refine ⟨hfin.subset fun j hj => right_ne_zero_of_mul hj, ?_⟩
    rw [hval, mul_finsum]
    exact finsum_congr fun j => mul_left_comm _ _ _

/-- A fibre integral of a multiple over some subspace. -/
theorem isFibreIntegral_smul (h : ∃ L, IsFibreIntegral n aPart deg deg' M L F Ψ₀ κ)
    (b : LaurentPolynomial ℂ) :
    ∃ L, IsFibreIntegral n aPart deg deg' M L ((PowerSeries.C b : StateRing) • F)
      ((PowerSeries.C b : StateRing) • Ψ₀) κ :=
  h.imp fun _ h => h.smul b

end Integral

end QuantisationTheory.BVBFV.GluedState

end
