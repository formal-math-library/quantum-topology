import Canon.Lemmas.MainEquivalence.Irregular.CovectorFields

/-!
# Locally finite fields

If each element of a module over the operators on a smooth affine scheme is killed by a monic
polynomial in a field, for instance because the field comes from the action of a group on the
module, then the field vanishes on all covectors of the module.

## Main results

* `DerivedGeometry.CoordinateSystem.IsCharacteristic.sum_eq_zero_of_forall_aeval_smul_eq_zero`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.SmoothCrystals MvPolynomial TensorProduct

attribute [local instance] functionsModule

namespace DerivedGeometry.CoordinateSystem.IsCharacteristic

variable {k R B K : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] [Algebra.Smooth k R]
  [CommRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B] [CommRing K] [Algebra k K]
  [IsNoetherianRing (K ⊗[k] B)] {L : ModuleCat.{u} (differentialOperators k R)}
  {β : K →ₐ[k] End ((inverseImage k R B).obj L)} {n : ℕ} {c : CoordinateSystem k B (Fin n)}
  {Ω : Type*} [CommRing Ω] [IsDomain Ω] {q : K ⊗[k] B →+* Ω} {η : Fin n → Ω}

/-- **Locally finite fields vanish on the covectors.** -/
theorem sum_eq_zero_of_forall_aeval_smul_eq_zero (h : c.IsCharacteristic β q η)
    {θ : Derivation k R R} {δ : Derivation k B B}
    (hδ : ∀ r, δ (algebraMap R B r) = algebraMap R B (θ r))
    (hθ : ∀ x : L, ∃ p : Polynomial k, p.Monic ∧ Polynomial.aeval θ.toOperator p • x = 0) :
    ∑ j, q (1 ⊗ₜ δ (c.coord j)) * η j = 0 := by
  by_contra hne
  let _ : Module (K ⊗[k] differentialOperators k B) ((inverseImage k R B).obj L) :=
    coefficientModule β
  let Ψ := c.differentialFrame.withCoefficients (mulOperator (k := k)).commutes K
  let σ : MvPolynomial (Fin n) (K ⊗[k] B) := ∑ j, C (1 ⊗ₜ δ (c.coord j)) * X j
  let z : PrimeSpectrum (MvPolynomial (Fin n) (K ⊗[k] B)) :=
    PrimeSpectrum.comap (eval₂Hom q η) ⊥
  have hσ : σ ∉ z.asIdeal := fun hz ↦ hne (by
    have h1 : eval₂Hom q η σ = 0 := hz
    simpa [σ] using h1)
  have hσ1 : σ.IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_C_mul_X _ _
  have hP : Ψ.nf σ = 1 ⊗ₜ δ.toOperator := c.nf_withCoefficients_eq δ
  have hP1 : Ψ.nf σ ∈ Ψ.orderLT (1 + 1) :=
    Ψ.nf_mem_orderLT (DifferentialFrame.isHomogeneous_mem_polyLT hσ1)
  obtain ⟨T, hT⟩ := Ψ.exists_submodule_off (M := (inverseImage k R B).obj L) z
  refine DifferentialFrame.notMem_characteristicPrimes_iff.2 (fun y ↦ (hT y).1 ?_) h
  have hsmul (P : differentialOperators k B) (y : (inverseImage k R B).obj L) :
      ((1 : K) ⊗ₜ[k] P : K ⊗[k] differentialOperators k B) • y = P • y :=
    (tmul_smul_coefficientModule β 1 P y).trans (by rw [map_one]; rfl)
  -- the elements of the module
  have hu (x : L) : inverseImageUnit B L x ∈ T := by
    obtain ⟨p, hp, hx⟩ := hθ x
    have h1 (p : Polynomial k) (r : R) :
        ((Polynomial.aeval δ.toOperator p : differentialOperators k B) : Module.End k B)
          (algebraMap R B r) = algebraMap R B (((Polynomial.aeval θ.toOperator p :
            differentialOperators k R) : Module.End k R) r) := by
      induction p using Polynomial.induction_on generalizing r with
      | C a =>
        rw [Polynomial.aeval_C, Polynomial.aeval_C]
        exact (map_smul (IsScalarTower.toAlgHom k R B) a r).symm
      | add p p' hp hp' =>
        rw [map_add, map_add]
        exact (congrArg₂ (· + ·) (hp r) (hp' r)).trans (map_add (algebraMap R B) _ _).symm
      | monomial n a hp =>
        rw [pow_succ, ← mul_assoc, map_mul (Polynomial.aeval δ.toOperator),
          map_mul (Polynomial.aeval θ.toOperator), Polynomial.aeval_X, Polynomial.aeval_X]
        exact (congrArg _ (hδ r)).trans (hp _)
    have h3 (i : ℕ) := DifferentialFrame.pow_mem_orderLT hP1 i
    simp only [one_mul, Ψ.symbol_nf hσ1] at h3
    have h4 : ∑ i ∈ Finset.range p.natDegree,
        Polynomial.aeval (Ψ.nf σ) (Polynomial.C (p.coeff i) * Polynomial.X ^ i) ∈
          Ψ.orderLT p.natDegree := by
      refine sum_mem fun i hi ↦ ?_
      have h6 : algebraMap k (K ⊗[k] differentialOperators k B) (p.coeff i) =
          Ψ.coeff (algebraMap k (K ⊗[k] B) (p.coeff i)) :=
        (Algebra.TensorProduct.map (AlgHom.id k K) _).commutes _ |>.symm
      rw [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, h6]
      exact Ψ.orderLT_mono (Finset.mem_range.1 hi) (Ψ.coeff_mul_mem_orderLT (h3 i).1 _)
    have h5 : Polynomial.aeval (Ψ.nf σ) p = Ψ.nf σ ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree,
        Polynomial.aeval (Ψ.nf σ) (Polynomial.C (p.coeff i) * Polynomial.X ^ i) := by
      conv_lhs => rw [hp.as_sum, map_add, map_pow, Polynomial.aeval_X,
        map_sum (Polynomial.aeval (Ψ.nf σ))]
    refine (hT _).2 ⟨p.natDegree, Polynomial.aeval (Ψ.nf σ) p, ?_, ?_, ?_⟩
    · rw [h5]
      exact add_mem (h3 _).1 (Ψ.orderLT_mono (Nat.le_succ _) h4)
    · rw [h5, map_add, (h3 _).2, Ψ.symbol_eq_zero h4, add_zero]
      exact fun hz ↦ hσ (z.isPrime.mem_of_pow_mem _ hz)
    · have h2 : Polynomial.aeval (Ψ.nf σ) p = 1 ⊗ₜ Polynomial.aeval δ.toOperator p := by
        rw [hP]
        exact (Polynomial.aeval_algHom_apply Algebra.TensorProduct.includeRight _ p)
      rw [h2, hsmul, smul_inverseImageUnit L (h1 p), hx, map_zero]
  let w : B ⊗[R] L := y
  change w ∈ T
  induction w using TensorProduct.induction_on with
  | zero => exact zero_mem T
  | add w w' hw hw' => exact add_mem hw hw'
  | tmul b x =>
    have h6 := T.smul_mem ((1 : K) ⊗ₜ[k] (mulOperator b : differentialOperators k B)) (hu x)
    have h7 : (mulOperator b : differentialOperators k B) • inverseImageUnit B L x = b ⊗ₜ[R] x :=
      (inducedAction_mulOperator L (mulOperator_smul L) b ((1 : B) ⊗ₜ[R] x)).trans (by
        rw [smul_tmul', smul_eq_mul, mul_one])
    exact h7 ▸ hsmul _ _ ▸ h6

end DerivedGeometry.CoordinateSystem.IsCharacteristic
