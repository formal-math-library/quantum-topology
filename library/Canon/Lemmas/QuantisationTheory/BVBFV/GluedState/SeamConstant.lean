/-
The constant of a fibre integral of the pairing of two sums over graphs along a seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedPushforward
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.CancelledBounds
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.NoPoints
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.TorsionConstant
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Existence
import Canon.Lemmas.FieldTheoryResults.BVBFV.EmptyGraph

/-!
# The constant along a seam

The pairing of two sums over graphs is the exponential of the seam times a factor that is one on no
variables at order zero, so the exponent of any fibre integral of it is the form of the seam on the
lines.  Its constant times the torsion factors of the pieces is that of the glued manifold.

## Main results

* `QuantisationTheory.BVBFV.GluedState.torsionFactor_mul_of_factor`: factorised functionals.
* `QuantisationTheory.BVBFV.GluedState.coeff_zero_seamPairing_nil`: the pairing on no variables.
* `QuantisationTheory.BVBFV.GluedState.torsionFactor_mul_of_seamPairing`: **the constant.**
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedState

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {gf : GaugeFixing P}
  {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂} {c : ResidualBases gf} {ι : Type} [Fintype ι]

/-- **On no variables the pairing of two sums over graphs is one at order zero.** -/
theorem coeff_zero_seamPairing_nil {V₁ : Interaction n P₁.M ι} {V₂ : Interaction n P₂.M ι}
    {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (hF : IsCompositeSeamPairing G
      (feynmanState V₁ c₁.gaugeData P₁.orientation P₁.boundaryOrientation)
      (feynmanState V₂ c₂.gaugeData P₂.orientation P₂.boundaryOrientation) F) :
    PowerSeries.coeff 0 (F []) = 1 := by
  set f₁ := feynmanState V₁ c₁.gaugeData P₁.orientation P₁.boundaryOrientation with hf₁
  set f₂ := feynmanState V₂ c₂.gaugeData P₂.orientation P₂.boundaryOrientation with hf₂
  have hcon : SeamContractible G f₁ f₂ := by
    have h := markedContractible G c₁ c₂ V₁ V₂ [] []
    rwa [markedSum_nil_eq_feynmanState, markedSum_nil_eq_feynmanState] at h
  obtain ⟨-, r₁, r₂, -, hl⟩ := hF
  obtain ⟨w, hw, -, he⟩ := hl []
  have hc := hw ([], [], 1) (by simp [splits]) ⟨by simp, by simp⟩
  rw [he]
  simp only [splits, List.map_singleton, List.sum_singleton, one_mul]
  have hvanish : VanishesBeyond G f₁ [] 0 0 := fun k hk K' hK' i q β => by
    obtain rfl := Nat.le_zero.1 hK'
    rw [hf₁, ← markedSum_nil_eq_feynmanState]
    refine coeff_markedSum_eq_zero_of_manyLetters false [] _ ?_
    simp only [List.nil_append, List.append_nil]
    have hmem : ∀ x ∈ List.ofFn fun r => seamVariableB G (c₁ := c₁) (i r) (β r),
        isResidualVariable x = false ∧ isLetterVariable false x = true ∧ sideWeight true x = 0 := by
      intro x hx
      obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hx
      exact ⟨rfl, rfl, rfl⟩
    rw [Nat.zero_mul, List.countP_eq_zero.2 fun x hx => by simp [(hmem x hx).1],
      List.countP_eq_length.2 fun x hx => (hmem x hx).2.1, List.length_ofFn,
      List.sum_eq_zero fun y hy => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        exact (hmem x hx).2.2]
    omega
  refine AddMonoidAlgebra.ext (Finsupp.ext fun e => ?_)
  rw [coeff_eq_contractionCoeff hcon hc hvanish e, contractionCoeff, Finset.sum_range_one,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Fintype.sum_unique,
    Finset.sum_range_one]
  choose κ hκ using fun (q : Fin 0 → Fin (n + 1)) e₁ => hcon.kernelB [] default q 0 e₁
  choose μ hμ using fun (q : Fin 0 → Fin (n + 1)) e₂ => hcon.kernelA [] default q 0 e₂
  have hv : ∀ e₁ e₂, seamTerm G f₁ f₂ [] [] (default : Fin 0 → ι) 0 0 e₁ e₂ =
      (PowerSeries.coeff 0 (f₁ [])).coeff e₁ * (PowerSeries.coeff 0 (f₂ [])).coeff e₂ := by
    intro e₁ e₂
    have h₁ := ((hκ default e₁).2 fun r => r.elim0).2
    have h₂ := ((hμ default e₂).2 fun r => r.elim0).2
    simp only [List.ofFn_zero, List.append_nil] at h₁ h₂
    rw [configurationIntegral_empty] at h₁ h₂
    rw [seamTerm_eq (fun q => hκ q e₁) (fun q => hμ q e₂), configurationIntegral_empty,
      signedKernelSum, Fintype.sum_unique, h₁, h₂,
      kernelProduct_noPoints _ _ (fun _ => []) (fun _ => rfl)]
    simp [contractionSign, interleavingSign]
    congr 1 <;> congr 1 <;> congr 1 <;> exact Subsingleton.elim _ _
  simp only [List.filterMap_nil, Nat.sub_zero, Nat.cast_zero, sub_zero, hv]
  simp only [hf₁, hf₂, coeff_zero_feynmanState_empty]
  rw [show (1 : LaurentPolynomial ℂ) = hbarMonomial 1 0 by simp [hbarMonomial]]
  simp only [coeff_hbarMonomial]
  rw [finsum_eq_single _ 0 fun e₁ h => by simp [h]]
  simp

variable {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
  {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
  {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
  {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g}

/-- **The constant of a fibre integral of a factorised functional.** -/
theorem torsionFactor_mul_of_factor (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) (hb : IsResidualPairing P b)
    (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ)
    {R : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (hR₂ : ∀ y y', PowerSeries.coeff 0
      (R [residualEntry G c₁ c₂ y, residualEntry G c₁ c₂ y']) = 0)
    (hR₀ : PowerSeries.coeff 0 (R []) ≠ 0)
    {Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing} {κ₀ : LaurentSeries ℂ}
    (h : ∃ L, IsFibreIntegral n P.aPart (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) c.gaugeData.deg
      (identificationMatrix c₁ c₂ c ι Φ) L (mul (exp (seamQuadratic G c₁ c₂)) R) Ψ₀ κ₀)
    {κ₁ κ₂ κ : LaurentSeries ℂ} (hκ₁ : IsTorsionFactor c₁ (Fintype.card ι) κ₁)
    (hκ₂ : IsTorsionFactor c₂ (Fintype.card ι) κ₂) (hκ : IsTorsionFactor c (Fintype.card ι) κ) :
    κ₁ * κ₂ * κ₀ = κ := by
  obtain ⟨_, m, de, e, f, σ, q, g, -, hdeg, horth, hdual, hspan, hσ, -, hsymm, hdet, -, hg₂, hFg, -,
    rfl⟩ := h
  have hL : fibreMap n P.aPart (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) c.gaugeData.deg de e
      (identificationMatrix c₁ c₂ c ι Φ) =
        reductionMap G c₁ c₂ c ι de e (identificationMatrix c₁ c₂ c ι Φ) := by
    simp only [fibreMap, reductionMap]
    congr 1
    funext i
    rcases i with (x | a) | r <;> rfl
  rw [hL] at hFg
  obtain ⟨hq, -⟩ := eq_seamMatrix_of_factor G c₁ c₂ c hb₁ hb₂ hΦ (fun r y => (hdeg r y).1)
    (fun r s => (hsymm r s).2) hg₂ hR₂ hR₀ hFg
  refine torsionFactor_mul_gaussianFactor G hb₁ hb₂ hb hΦ hdeg (fun r x => (horth r x).1) hdual
    hspan hσ hsymm hdet (fun r s => ?_) hκ₁ hκ₂ hκ
  rw [hq, Matrix.toBilin'_apply]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by
    rw [Matrix.of_apply]; ring

/-- **The constant of a fibre integral of the pairing of two sums over graphs**: with the torsion
factors of the pieces it gives that of the glued manifold. -/
theorem torsionFactor_mul_of_seamPairing (hn : n ≠ 0) {V₁ : Interaction n P₁.M ι}
    {V₂ : Interaction n P₂.M ι} (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) (hb : IsResidualPairing P b)
    (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ)
    {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (hF : IsCompositeSeamPairing G
      (feynmanState V₁ c₁.gaugeData P₁.orientation P₁.boundaryOrientation)
      (feynmanState V₂ c₂.gaugeData P₂.orientation P₂.boundaryOrientation) F)
    {Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing} {κ₀ : LaurentSeries ℂ}
    (h : ∃ L, IsFibreIntegral n P.aPart (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) c.gaugeData.deg
      (identificationMatrix c₁ c₂ c ι Φ) L F Ψ₀ κ₀)
    {κ₁ κ₂ κ : LaurentSeries ℂ} (hκ₁ : IsTorsionFactor c₁ (Fintype.card ι) κ₁)
    (hκ₂ : IsTorsionFactor c₂ (Fintype.card ι) κ₂) (hκ : IsTorsionFactor c (Fintype.card ι) κ) :
    κ₁ * κ₂ * κ₀ = κ := by
  set f₁ := feynmanState V₁ c₁.gaugeData P₁.orientation P₁.boundaryOrientation
  set f₂ := feynmanState V₂ c₂.gaugeData P₂.orientation P₂.boundaryOrientation
  have hcon : SeamContractible G f₁ f₂ := by
    have h := markedContractible G c₁ c₂ V₁ V₂ [] []
    rwa [markedSum_nil_eq_feynmanState, markedSum_nil_eq_feynmanState] at h
  obtain ⟨w, hw, hwc⟩ := exists_isBiformal_contraction G hcon
    (feynmanState_mem_formalFunctionals (fun r => Nat.le_of_lt_succ r.1.2)
      (feynmanStateConverges (ResidualSpace.ofBases c₁) V₁))
    (feynmanState_mem_formalFunctionals (fun r => Nat.le_of_lt_succ r.1.2)
      (feynmanStateConverges (ResidualSpace.ofBases c₂) V₂))
  obtain ⟨htwo, hlong⟩ :=
    hasCancelledBounds_of_staysInFamily (staysInFamily hn G c₁ c₂ V₁ V₂) hwc
  obtain ⟨R, -, hFR, hR₂, -⟩ := exists_factor_of_stripped G c₁ c₂ hw hwc htwo hlong hF
  have hR₀ : PowerSeries.coeff 0 (R []) = 1 := by
    rw [← coeff_zero_seamPairing_nil hF, hFR, mul_nil, exp_nil, one_mul]
  subst hFR
  exact torsionFactor_mul_of_factor hb₁ hb₂ hb hΦ hR₂ (by simp [hR₀]) h hκ₁ hκ₂ hκ

end QuantisationTheory.BVBFV.GluedState

end
