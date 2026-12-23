/-
The constant of a fibre integral in a standard frame.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Independence

/-!
# The constant of a fibre integral in a standard frame

A standard frame is a basis.  The constant of every fibre integral of the exponential of the
residual action along its image is the Gaussian factor of the frame.

## Main results

* `QuantisationTheory.BVBFV.IsStandardFrame.exists_frameIndex`: the frame matched with the
coordinates.
* `QuantisationTheory.BVBFV.IsStandardFrame.fibreConstant_eq`: the constant.
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {W : ResidualSpace P} {ι : Type} [Fintype ι]

/-- A standard frame is independent, so it has as many members as there are coordinates. -/
theorem IsStandardFrame.card_eq {X : Type} [Fintype X] {m : ℕ} {d : X → ℤ} {de : Fin m → ℤ}
    {M : X → Bool × ι × W.Res → ℝ} {e f : Fin m → Bool × ι × W.Res → ℝ} {fl : X → X}
    {sg : X → ℝ} (h : IsStandardFrame W d de M e f fl sg) :
    Fintype.card (X ⊕ Fin m ⊕ Fin m) = Fintype.card (Bool × ι × W.Res) := by
  let R : X ⊕ Fin m ⊕ Fin m → Bool × ι × W.Res → ℝ := Sum.elim M (Sum.elim e f)
  let co : X ⊕ Fin m ⊕ Fin m → (Bool × ι × W.Res → ℝ) →ₗ[ℝ] ℝ :=
    Sum.elim (fun x => (sg x)⁻¹ • (pairingForm W.deg n).flip (M (fl x)))
      (Sum.elim (fun r => (pairingForm W.deg n).flip (f r))
        fun r => (pairingForm W.deg n).flip (e r))
  have hflip : ∀ a w, (pairingForm (ι := ι) W.deg n).flip a w = coordinatePairing n W.deg w a :=
    fun _ _ => rfl
  have hco : ∀ z z', co z (R z') = if z' = z then 1 else 0 := by
    rintro (x | r | r) (y | s | s) <;>
      simp only [co, R, Sum.elim_inl, Sum.elim_inr, LinearMap.smul_apply, hflip,
        smul_eq_mul, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false]
    · rw [h.pairing_image]
      by_cases e : y = x
      · subst e; simp [inv_mul_cancel₀ (h.sign_ne_zero y)]
      · simp [e, h.flip_bijective.1.eq_iff, Ne.symm e]
    · simp [(h.orth s (fl x)).1]
    · simp [(h.orth s (fl x)).2]
    · rw [coordinatePairing_symm, (h.orth r y).2]
    · rw [(h.dual s r).2.1]
    · rw [(h.dual s r).2.2]
    · rw [coordinatePairing_symm, (h.orth r y).1]
    · rw [(h.dual s r).1]
    · rw [coordinatePairing_symm, (h.dual r s).2.1]
      simp [eq_comm]
  have hli : LinearIndependent ℝ R := Fintype.linearIndependent_iff.2 fun g hg z => by
    have e := congrArg (co z) hg
    rw [map_sum, map_zero, Finset.sum_eq_single z
      (fun b _ hb => by rw [map_smul, hco, if_neg hb, smul_zero]) (by simp), map_smul, hco,
      if_pos rfl] at e
    simpa using e
  have hspan : Submodule.span ℝ (Set.range R) = ⊤ := by
    simpa only [R, Set.Sum.elim_range, ← Set.union_assoc] using h.span_top
  rw [← finrank_span_eq_card hli, hspan, finrank_top, finrank_fintype_fun_eq_card]

variable {ρ' : Type} [Fintype ρ'] {deg' : ρ' → ℕ} {m m' : ℕ} {de : Fin m → ℤ}
  {de' : Fin m' → ℤ} {M : Bool × ι × ρ' → Bool × ι × W.Res → ℝ}
  {e f : Fin m → Bool × ι × W.Res → ℝ} {fl : Bool × ι × ρ' → Bool × ι × ρ'}
  {sg : Bool × ι × ρ' → ℝ}
  {Ψ₀ : List (compositeSpace n P.N ι ρ' P.aPart deg').Point → StateRing} {κ : LaurentSeries ℂ}

/-- **A fibre integral matches a standard frame with the coordinates, the parities kept, and
shows its lines to be nondegenerate.** -/
theorem IsStandardFrame.exists_frameIndex
    (hS : IsStandardFrame W (coordinateDegree deg') de M e f fl sg)
    (hF : ∃ L, IsFibreIntegral n P.aPart W.deg deg' M L (exp W.residualAction) Ψ₀ κ) :
    ∃ σ₀ : (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m ≃ Bool × ι × W.Res,
      (∀ z, Even (coordinateDegree W.deg (σ₀ z)) ↔ Even (frameDegree deg' de z)) ∧
      Even (Fintype.card {r // Even (de r)}) ∧
      (Matrix.of fun r s => actionValue W (e r) (e s)).det ≠ 0 := by
  obtain ⟨_, m', de', e', f', σ, q, g, -, hdeg, -, -, -, hpar, hev, -, hq, -, hg, heq, -, -⟩ := hF
  obtain rfl := quadraticExponent_eq (fun r y => (hdeg r y).1) hg heq
  obtain rfl : m' = m := by
    have h := hS.card_eq
    rw [← Fintype.card_congr σ] at h
    simp only [Fintype.card_sum, Fintype.card_fin] at h
    omega
  obtain ⟨⟨π, hπ⟩, hq₀, -⟩ := hS.exists_perm_degree (fun r y => (hdeg r y).1) hq
  refine ⟨((Equiv.refl _).sumCongr (π.sumCongr π)).symm.trans σ, fun z => ?_, ?_, hq₀⟩
  · obtain ⟨z, rfl⟩ := ((Equiv.refl (Bool × ι × ρ')).sumCongr (π.sumCongr π)).surjective z
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    refine (hpar z).trans ?_
    rcases z with x | r | r <;> simp [frameDegree, hπ]
  · rwa [← Fintype.card_congr (π.subtypeEquiv (p := fun r => Even (de' r))
      (q := fun r => Even (de r)) fun r => by rw [hπ])]

/-- **The constant of a fibre integral along the image of a standard frame is its Gaussian
factor.** -/
theorem IsStandardFrame.fibreConstant_eq
    (hS : IsStandardFrame W (coordinateDegree deg') de M e f fl sg)
    (σ₀ : (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m ≃ Bool × ι × W.Res)
    (hpar₀ : ∀ z, Even (coordinateDegree W.deg (σ₀ z)) ↔ Even (frameDegree deg' de z))
    (hF : ∃ L, IsFibreIntegral n P.aPart W.deg deg' M L (exp W.residualAction) Ψ₀ κ) :
    κ = gaussianFactor de (Matrix.of fun r s => actionValue W (e r) (e s))
      (frameBerezinian deg' de σ₀ M e f) := by
  obtain ⟨_, m', de', e', f', σ, q, g, -, hdeg, horth, hdual, -, hpar, -, -, hq, -, hg, heq, -,
    rfl⟩ := hF
  obtain rfl := quadraticExponent_eq (fun r y => (hdeg r y).1) hg heq
  obtain rfl : m' = m := by
    have h := Fintype.card_congr σ₀
    rw [← Fintype.card_congr σ] at h
    simp only [Fintype.card_sum, Fintype.card_fin] at h
    omega
  obtain ⟨⟨π, hπ⟩, hq₀, hA⟩ := hS.exists_perm_degree (fun r y => (hdeg r y).1) hq
  let X := Bool × ι × ρ'
  have hΘ : (Matrix.of fun x x' : X => imageCoefficient M fl sg (M x) ((Equiv.refl X) x')) = 1 := by
    ext x x'
    rw [Matrix.of_apply, imageCoefficient, hS.pairing_image, Equiv.refl_apply, Matrix.one_apply]
    by_cases h : x = x'
    · subst h; rw [if_pos rfl, if_pos rfl, div_self (hS.sign_ne_zero x)]
    · rw [if_neg h, if_neg fun e => h (hS.flip_bijective.1 e).symm, zero_div]
  have h₁ := gaussianFactor_frameChange hS hq₀ (Equiv.refl X)
    (d' := coordinateDegree deg') (fun _ => rfl) σ₀ σ π hπ hpar₀
    (fun z => (hpar z).trans Iff.rfl) hS.degree_image (fun x v => (hS.kills_image x v).1) hdeg
    horth hdual hA (by rw [hΘ]; convert (Matrix.det_one (R := ℝ) (n := X)).trans_ne one_ne_zero)
  rw [parityBerezinian_eq_one _ hΘ, Real.sqrt_one, Complex.ofReal_one, mul_one,
    parityBerezinian_eq_frameBerezinian, parityBerezinian_eq_frameBerezinian] at h₁
  have hcE : Fintype.card {r // Even (de' r)} = Fintype.card {r // Even (de r)} :=
    Fintype.card_congr (π.subtypeEquiv fun r => by rw [hπ])
  have hcO : Fintype.card {r // Odd (de' r)} = Fintype.card {r // Odd (de r)} :=
    Fintype.card_congr (π.subtypeEquiv fun r => by rw [hπ])
  rw [gaussianFactor, gaussianFactor, hcE, hcO]
  exact congrArg _ h₁

end QuantisationTheory.BVBFV
