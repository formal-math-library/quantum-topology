/-
The quantum loop algebra of sl(2) at q = 2 for the examples.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.BorelModules
import Canon.Lemmas.QuantumGroup.QuantumAffine.Trivial
import Canon.RootSystem.Highest
import Mathlib.Tactic.NormNum

/-!
# The quantum loop algebra of `sl(2)` at `q = 2`

Beck's elements of the node `0`, their commutator, and matrix entries on the evaluation module.
-/

namespace QuantumGroup

namespace QuantumAffine

/-- The element `e_0 = x^-_1 k⁻¹` of the Borel algebra of `sl(2)`. -/
noncomputable def eTheta (q : ℂˣ) : borel CartanDatum.slTwo q :=
  ⟨toLoop CartanDatum.slTwo q (eZero CartanDatum.slTwo q [] 0),
    Algebra.subset_adjoin (Or.inr (Or.inr ⟨[], 0, isHighestRootPath_nil, rfl⟩))⟩

namespace SlTwoExample

/-- The parameter `q = 2`. -/
noncomputable abbrev two : ℂˣ := Units.mk0 2 two_ne_zero

/-- The element `f_0` of `sl(2)` at `q = 2`. -/
noncomputable abbrev fTheta : QuantumLoop CartanDatum.slTwo two :=
  toLoop CartanDatum.slTwo two (fZero CartanDatum.slTwo two [] 0)

/-- The number `q_1` is `2`. -/
theorem qPow_two : qPow CartanDatum.slTwo two 0 = two := by
  simp [qPow, CartanDatum.slTwo, CartanDatum.typeA, CartanDatum.ofSymm]

/-- The element `f_0` is `k x^+_{-1}`. -/
theorem fZero_slTwo :
    fZero CartanDatum.slTwo two [] 0 =
      QuantumAffine.k CartanDatum.slTwo two 1 0 * x CartanDatum.slTwo two 1 0 (-1) := by
  have h : (Finsupp.equivFunOnFinite.symm fun y : Fin 1 =>
      ((1 : ℤˣ) : ℤ) * pathSum [] 0 y) = Finsupp.single 0 1 := by
    refine Finsupp.ext fun y => ?_
    simp [pathSum, Fin.eq_zero y]
  rw [fZero, kTheta, h, kMonomial_single, zpow_one]
  rfl

/-- The relation `[x^+_{-1}, x^-_1] = (k - k⁻¹) / (q - q⁻¹)` in the loop algebra. -/
theorem toLoop_commutator :
    toLoop CartanDatum.slTwo two (x CartanDatum.slTwo two 1 0 (-1)) *
          toLoop CartanDatum.slTwo two (x CartanDatum.slTwo two (-1) 0 1) -
        toLoop CartanDatum.slTwo two (x CartanDatum.slTwo two (-1) 0 1) *
          toLoop CartanDatum.slTwo two (x CartanDatum.slTwo two 1 0 (-1)) =
      ((qPow CartanDatum.slTwo two 0 : ℂ) - ((qPow CartanDatum.slTwo two 0)⁻¹ : ℂˣ))⁻¹ •
        (toLoop CartanDatum.slTwo two (QuantumAffine.k CartanDatum.slTwo two 1 0) -
          toLoop CartanDatum.slTwo two (QuantumAffine.k CartanDatum.slTwo two (-1) 0)) := by
  have h := mk_eq_of_rel (C := CartanDatum.slTwo) (q := two)
    (u := freeX 1 0 (-1) * freeX (-1) 0 1 - freeX (-1) 0 1 * freeX 1 0 (-1))
    (v := ((qPow CartanDatum.slTwo two 0 : ℂ) - ((qPow CartanDatum.slTwo two 0)⁻¹ : ℂˣ))⁻¹ •
      (freeCPow (-1 - 1) * freePhi CartanDatum.slTwo two 1 0 (-1 + 1) -
        freeCPow (1 - -1) * freePhi CartanDatum.slTwo two (-1) 0 (-1 + 1)))
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
      ⟨0, -1, 1, rfl, rfl⟩)
  have hc : ∀ n : ℤ, toLoop CartanDatum.slTwo two (mk _ _ (freeCPow n)) = 1 := by
    intro n
    have h1 : toLoop CartanDatum.slTwo two (cHalf CartanDatum.slTwo two 1) = 1 := by
      rw [← map_one (toLoop CartanDatum.slTwo two)]
      exact RingQuot.mkAlgHom_rel ℂ ⟨rfl, rfl⟩
    have h2 : toLoop CartanDatum.slTwo two (cHalf CartanDatum.slTwo two (-1)) = 1 := by
      have hr := mk_eq_of_rel (C := CartanDatum.slTwo) (q := two) (u := freeC 1 * freeC (-1))
        (v := 1) (Or.inl ⟨1, rfl, rfl⟩)
      have := congrArg (toLoop CartanDatum.slTwo two) hr
      simp only [map_mul, map_one] at this
      rw [show mk CartanDatum.slTwo two (freeC 1) = cHalf CartanDatum.slTwo two 1 from rfl, h1,
        one_mul] at this
      exact this
    unfold freeCPow
    split <;> simp only [map_pow] <;>
      first
        | rw [show mk CartanDatum.slTwo two (freeC 1) = cHalf CartanDatum.slTwo two 1 from rfl,
            h1, one_pow]
        | rw [show mk CartanDatum.slTwo two (freeC (-1)) = cHalf CartanDatum.slTwo two (-1) from rfl,
            h2, one_pow]
  have := congrArg (toLoop CartanDatum.slTwo two) h
  simp only [map_sub, map_mul, map_smul, hc, one_mul] at this
  rw [show (-1 + 1 : ℤ) = 0 from rfl] at this
  simpa [x, phi_zero, freePhi, expCoeff_zero, QuantumAffine.k] using this

/-- The number `q_0` of `sl(2)` is `q`. -/
theorem nodeZero_q :
    (two ^ (CartanDatum.slTwo.rootNorm CartanDatum.slTwo.highestRoot / 2) : ℂˣ) = two := by
  have h : CartanDatum.slTwo.rootNorm CartanDatum.slTwo.highestRoot = 2 := by
    rw [CartanDatum.slTwo, CartanDatum.typeA1_highestRoot]
    decide
  rw [h]
  simp

/-- The commutator of Beck's pair. -/
theorem eTheta_fTheta_commutator :
    ((eTheta (Units.mk0 2 two_ne_zero)) : QuantumLoop CartanDatum.slTwo two) * fTheta - fTheta * (eTheta (Units.mk0 2 two_ne_zero)) =
      ((two : ℂ) - (two⁻¹ : ℂˣ))⁻¹ •
        ((Borel.kZero CartanDatum.slTwo two 1 : QuantumLoop CartanDatum.slTwo two) -
          (Borel.kZero CartanDatum.slTwo two (-1) : QuantumLoop CartanDatum.slTwo two)) := by
  set K := toLoop CartanDatum.slTwo two (QuantumAffine.k CartanDatum.slTwo two 1 0)
  set K' := toLoop CartanDatum.slTwo two (QuantumAffine.k CartanDatum.slTwo two (-1) 0)
  set P := toLoop CartanDatum.slTwo two (x CartanDatum.slTwo two 1 0 (-1))
  set M := toLoop CartanDatum.slTwo two (x CartanDatum.slTwo two (-1) 0 1)
  have hKK : K' * K = 1 := by
    rw [← map_mul, ← map_one (toLoop CartanDatum.slTwo two)]
    exact congrArg _ (k_mul_k_neg (C := CartanDatum.slTwo) (q := two) (-1) 0)
  have hKK' : K * K' = 1 := by
    rw [← map_mul, ← map_one (toLoop CartanDatum.slTwo two)]
    exact congrArg _ (k_mul_k_neg (C := CartanDatum.slTwo) (q := two) 1 0)
  have hP : K * P = (4 : ℂ) • (P * K) := by
    show toLoop CartanDatum.slTwo two (QuantumAffine.k CartanDatum.slTwo two 1 0) *
      toLoop CartanDatum.slTwo two (x CartanDatum.slTwo two 1 0 (-1)) = _
    rw [← map_mul, k_mul_x, map_smul, map_mul, qPow_two, CartanDatum.slTwo.cartan_diag]
    norm_num [P, K]
  have hM : K * M = (4 : ℂ)⁻¹ • (M * K) := by
    show toLoop CartanDatum.slTwo two (QuantumAffine.k CartanDatum.slTwo two 1 0) *
      toLoop CartanDatum.slTwo two (x CartanDatum.slTwo two (-1) 0 1) = _
    rw [← map_mul, k_mul_x, map_smul, map_mul, qPow_two, CartanDatum.slTwo.cartan_diag]
    norm_num [M, K]
  have hk : (Borel.kZero CartanDatum.slTwo two 1 : QuantumLoop CartanDatum.slTwo two) = K' := by
    rw [kZero_slTwo]; rfl
  have hk' : (Borel.kZero CartanDatum.slTwo two (-1) : QuantumLoop CartanDatum.slTwo two) = K := by
    have h : (Finsupp.equivFunOnFinite.symm fun i : Fin 1 =>
        -((-1 : ℤˣ) : ℤ) * CartanDatum.slTwo.highestRoot i) = Finsupp.single 0 1 := by
      refine Finsupp.ext fun i => ?_
      rw [CartanDatum.slTwo, CartanDatum.typeA1_highestRoot]
      simp [Fin.eq_zero i]
    show toLoop CartanDatum.slTwo two (kMonomial CartanDatum.slTwo two _ : (QuantumAffine _ two)ˣ) = K
    rw [h, kMonomial_single, zpow_one]
    rfl
  have he : ((eTheta (Units.mk0 2 two_ne_zero)) : QuantumLoop CartanDatum.slTwo two) = M * K' := by
    rw [← map_mul, ← eZero_slTwo]
    rfl
  have hf : fTheta = K * P := by rw [← map_mul, ← fZero_slTwo]
  have hswap : K * (P * M) * K' = P * M := by
    rw [← mul_assoc K, hP, smul_mul_assoc, mul_assoc P, hM, mul_smul_comm, smul_smul,
      mul_inv_cancel₀ (by norm_num), one_smul, mul_assoc P (M * K), mul_assoc M, hKK', mul_one]
  rw [he, hf, hk, hk', show M * K' * (K * P) - K * P * (M * K') = -(P * M - M * P) by
    rw [mul_assoc M, ← mul_assoc K', hKK, one_mul,
      show K * P * (M * K') = K * (P * M) * K' by noncomm_ring, hswap]
    abel, toLoop_commutator, qPow_two, ← smul_neg, neg_sub]

/-- The evaluation module at `1`, as a representation of the loop algebra. -/
noncomputable def loopEval : QuantumLoop CartanDatum.slTwo two →ₐ[ℂ] Module.End ℂ (Fin 2 → ℂ) :=
  RingQuot.liftAlgHom ℂ ⟨evalEnd CartanDatum.slTwo two 1 qPow_two_sub_inv_ne, by
    rintro _ _ ⟨rfl, rfl⟩
    refine LinearMap.ext fun w => funext fun p => ?_
    fin_cases p <;> simp [evalEnd_apply, evalRep, cHalf, freeC, evalGen]⟩

/-- A matrix entry on the evaluation module at `1`. -/
noncomputable def entry (r c : Fin 2) : QuantumLoop CartanDatum.slTwo two →ₗ[ℂ] ℂ :=
  (LinearMap.proj r).comp
    ((LinearMap.applyₗ (Pi.single c 1)).comp loopEval.toLinearMap)

/-- Its values. -/
theorem entry_toLoop (r c : Fin 2) (u : QuantumAffine CartanDatum.slTwo two) :
    entry r c (toLoop CartanDatum.slTwo two u) =
      evalRep CartanDatum.slTwo two 1 qPow_two_sub_inv_ne u r c := by
  show loopEval (toLoop CartanDatum.slTwo two u) (Pi.single c 1) r = _
  rw [show loopEval (toLoop CartanDatum.slTwo two u) =
    evalEnd CartanDatum.slTwo two 1 qPow_two_sub_inv_ne u from RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ _ u]
  simp [evalEnd_apply]

/-- The entries of `k_0` and `k_0⁻¹`. -/
theorem entry_kZero :
    entry 0 0 (Borel.kZero CartanDatum.slTwo two 1 : QuantumLoop _ two) = 2⁻¹ ∧
      entry 0 0 (Borel.kZero CartanDatum.slTwo two (-1) : QuantumLoop _ two) = 2 := by
  refine ⟨?_, ?_⟩
  · rw [kZero_slTwo]
    show entry 0 0 (toLoop CartanDatum.slTwo two (k CartanDatum.slTwo two (-1) 0)) = _
    rw [entry_toLoop]
    simp [evalRep, k, freeK, evalGen, qPow_two]
  · have h : (Finsupp.equivFunOnFinite.symm fun i : Fin 1 =>
        -((-1 : ℤˣ) : ℤ) * CartanDatum.slTwo.highestRoot i) = Finsupp.single 0 1 := by
      refine Finsupp.ext fun i => ?_
      rw [CartanDatum.slTwo, CartanDatum.typeA1_highestRoot]
      simp [Fin.eq_zero i]
    show entry 0 0 (toLoop CartanDatum.slTwo two
      (kMonomial CartanDatum.slTwo two _ : (QuantumAffine _ two)ˣ)) = _
    rw [h, kMonomial_single, zpow_one]
    show entry 0 0 (toLoop CartanDatum.slTwo two (k CartanDatum.slTwo two 1 0)) = _
    rw [entry_toLoop]
    simp [evalRep, k, freeK, evalGen, qPow_two]

end SlTwoExample

end QuantumAffine

end QuantumGroup
