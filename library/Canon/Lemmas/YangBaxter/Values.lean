import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.YangBaxter.Markov
import Canon.Lemmas.YangBaxter.SmallPowers

/-!
# Values of the braid invariant of an enhanced Yang–Baxter operator

The invariant `T` of the trivial braids, of the powers of the generator of the braid group on two
strands, and of the three-strand braid `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`, as traces on `V ⊗ V` and on
`(V ⊗ V) ⊗ V`; the invariant written with iterated partial traces.
-/

open TensorProduct

namespace YangBaxter

section Trace

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- The trace of the `n`-th tensor power of an endomorphism is the `n`-th power of its trace. -/
theorem trace_piTensorProduct_map (f : Module.End k V) (n : ℕ) :
    LinearMap.trace k (⨂[k]^n V) (PiTensorProduct.map fun _ : Fin n => f) =
      LinearMap.trace k V f ^ n := by
  induction n with
  | zero =>
    have h : (PiTensorProduct.map fun _ : Fin 0 => f) = LinearMap.id := by
      refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
      simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, LinearMap.id_apply]
      congr 1
      funext j
      exact j.elim0
    rw [h, LinearMap.trace_id, pow_zero,
      LinearEquiv.finrank_eq (PiTensorProduct.isEmptyEquiv (R := k) (s := fun _ : Fin 0 => V) _),
      Module.finrank_self, Nat.cast_one]
  | succ n ih =>
    rw [← joinLast_conj_map, LinearMap.trace_conj', LinearMap.trace_tensorProduct', ih, pow_succ]

end Trace

namespace EnhancedYangBaxterOperator

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (E : EnhancedYangBaxterOperator V)

/-- The invariant of the trivial braid on `n` strands, whose closure is the unlink with `n`
components, is the `n`-th power of `b⁻¹ Tr μ`. -/
theorem invariant_one (n : ℕ) :
    E.invariant (1 : Braid.BraidGroup n) =
      ((E.b : ℂ)⁻¹ * LinearMap.trace ℂ V E.μ.toLinearMap) ^ n := by
  have hw : Multiplicative.toAdd (Braid.BraidGroup.exponentSum n 1) = 0 := by
    rw [map_one]
    rfl
  unfold invariant
  rw [hw, map_one (E.braidRep n), neg_zero, zpow_zero, one_mul, Units.val_one,
    Module.End.one_eq_id, LinearMap.id_comp, trace_piTensorProduct_map, mul_pow, inv_pow,
    zpow_neg, zpow_natCast]

/-- The operator of the power `σ₀ ^ j` of the generator of the braid group on two strands is
the `j`-th power of the `R`-matrix, read through the isomorphism `V ⊗ V ≃ V^{⊗ 2}`. -/
theorem braidRep_two_σ_pow (j : ℕ) :
    ((E.braidRep 2 (Braid.BraidGroup.σ (n := 2) 0 ^ j) :
        LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^2 V)) : Module.End ℂ (⨂[ℂ]^2 V)) =
      (pairEquiv ℂ V).conj (E.R.toLinearMap ^ j) := by
  rw [map_pow, Units.val_pow_eq_pow_val, braidRep_σ, adjacentSite_two]
  exact (map_pow ((pairEquiv ℂ V).conjAlgEquiv ℂ) _ j).symm

/-- The operator of the power `σ₀⁻¹ ^ j` of the inverse of the generator of the braid group on
two strands is the `j`-th power of the inverse of the `R`-matrix, read through the isomorphism
`V ⊗ V ≃ V^{⊗ 2}`. -/
theorem braidRep_two_σ_inv_pow (j : ℕ) :
    ((E.braidRep 2 ((Braid.BraidGroup.σ (n := 2) 0)⁻¹ ^ j) :
        LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^2 V)) : Module.End ℂ (⨂[ℂ]^2 V)) =
      (pairEquiv ℂ V).conj (E.R.symm.toLinearMap ^ j) := by
  rw [map_pow, Units.val_pow_eq_pow_val, braidRep_σ_inv, adjacentSite_two]
  exact (map_pow ((pairEquiv ℂ V).conjAlgEquiv ℂ) _ j).symm

/-- The invariant of the two-strand braid `σ₀ ^ j`, whose closure is the torus link of type
`(2, j)`: `T (σ₀ ^ j) = a^{-j} b^{-2} Tr (R^j ∘ (μ ⊗ μ))`, a trace on `V ⊗ V`. -/
theorem invariant_two_σ_pow (j : ℕ) :
    E.invariant (Braid.BraidGroup.σ (n := 2) 0 ^ j) =
      (E.a : ℂ) ^ (-(j : ℤ)) * (E.b : ℂ) ^ (-(2 : ℤ)) *
        LinearMap.trace ℂ (V ⊗[ℂ] V)
          ((E.R.toLinearMap ^ j) ∘ₗ TensorProduct.map E.μ.toLinearMap E.μ.toLinearMap) := by
  unfold invariant
  rw [braidRep_two_σ_pow, ← pairEquiv_conj_map_map, ← LinearEquiv.conj_comp,
    LinearMap.trace_conj', Braid.BraidGroup.toAdd_exponentSum_σ_pow]
  rfl

/-- The invariant of the two-strand braid `σ₀⁻¹ ^ j`, whose closure is the mirror image of the
torus link of type `(2, j)`: `T (σ₀⁻¹ ^ j) = a^j b^{-2} Tr (R⁻¹^j ∘ (μ ⊗ μ))`. -/
theorem invariant_two_σ_inv_pow (j : ℕ) :
    E.invariant ((Braid.BraidGroup.σ (n := 2) 0)⁻¹ ^ j) =
      (E.a : ℂ) ^ (j : ℤ) * (E.b : ℂ) ^ (-(2 : ℤ)) *
        LinearMap.trace ℂ (V ⊗[ℂ] V)
          ((E.R.symm.toLinearMap ^ j) ∘ₗ TensorProduct.map E.μ.toLinearMap E.μ.toLinearMap) := by
  have hw : Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum 2 ((Braid.BraidGroup.σ (n := 2) 0)⁻¹ ^ j)) = -(j : ℤ) := by
    rw [inv_pow, Braid.BraidGroup.toAdd_exponentSum_inv, Braid.BraidGroup.toAdd_exponentSum_σ_pow]
  unfold invariant
  rw [braidRep_two_σ_inv_pow, ← pairEquiv_conj_map_map, ← LinearEquiv.conj_comp,
    LinearMap.trace_conj', hw, neg_neg]
  rfl

/-- The operator of the three-strand braid `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`, whose closure is the figure-eight
knot, is `(R ⊗ id) (id ⊗ R⁻¹) (R ⊗ id) (id ⊗ R⁻¹)`, read through the isomorphism
`(V ⊗ V) ⊗ V ≃ V^{⊗ 3}`. -/
theorem braidRep_three_figureEight :
    ((E.braidRep 3 (Braid.BraidGroup.σ (n := 3) 0 * (Braid.BraidGroup.σ (n := 3) 1)⁻¹ *
        Braid.BraidGroup.σ (n := 3) 0 * (Braid.BraidGroup.σ (n := 3) 1)⁻¹) :
        LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^3 V)) : Module.End ℂ (⨂[ℂ]^3 V)) =
      (tripleEquiv ℂ V).conj
        (LinearMap.rTensor V E.R.toLinearMap ∘ₗ lTensorAssoc ℂ V E.R.symm.toLinearMap ∘ₗ
          LinearMap.rTensor V E.R.toLinearMap ∘ₗ lTensorAssoc ℂ V E.R.symm.toLinearMap) := by
  rw [map_mul, map_mul, map_mul, Units.val_mul, Units.val_mul, Units.val_mul, braidRep_σ,
    braidRep_σ_inv, adjacentSite_three_zero, adjacentSite_three_one, Module.End.mul_eq_comp,
    Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearEquiv.conj_comp,
    ← LinearEquiv.conj_comp, ← LinearEquiv.conj_comp, LinearMap.comp_assoc, LinearMap.comp_assoc]

/-- The invariant of the three-strand braid `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`, whose exponent sum is `0`:
`T = b^{-3} Tr ((R ⊗ id) (id ⊗ R⁻¹) (R ⊗ id) (id ⊗ R⁻¹) (μ ⊗ μ ⊗ μ))`, a trace on
`(V ⊗ V) ⊗ V`. -/
theorem invariant_three_figureEight :
    E.invariant (Braid.BraidGroup.σ (n := 3) 0 * (Braid.BraidGroup.σ (n := 3) 1)⁻¹ *
        Braid.BraidGroup.σ (n := 3) 0 * (Braid.BraidGroup.σ (n := 3) 1)⁻¹) =
      (E.b : ℂ) ^ (-(3 : ℤ)) *
        LinearMap.trace ℂ ((V ⊗[ℂ] V) ⊗[ℂ] V)
          ((LinearMap.rTensor V E.R.toLinearMap ∘ₗ lTensorAssoc ℂ V E.R.symm.toLinearMap ∘ₗ
            LinearMap.rTensor V E.R.toLinearMap ∘ₗ lTensorAssoc ℂ V E.R.symm.toLinearMap) ∘ₗ
            TensorProduct.map (TensorProduct.map E.μ.toLinearMap E.μ.toLinearMap)
              E.μ.toLinearMap) := by
  have hw : Multiplicative.toAdd (Braid.BraidGroup.exponentSum 3
      (Braid.BraidGroup.σ (n := 3) 0 * (Braid.BraidGroup.σ (n := 3) 1)⁻¹ *
        Braid.BraidGroup.σ (n := 3) 0 * (Braid.BraidGroup.σ (n := 3) 1)⁻¹)) = 0 := by
    rw [Braid.BraidGroup.toAdd_exponentSum_mul, Braid.BraidGroup.toAdd_exponentSum_mul,
      Braid.BraidGroup.toAdd_exponentSum_mul, Braid.BraidGroup.toAdd_exponentSum_σ_inv,
      Braid.BraidGroup.toAdd_exponentSum_σ]
    norm_num
  unfold invariant
  rw [braidRep_three_figureEight, ← tripleEquiv_conj_map_map, ← LinearEquiv.conj_comp,
    LinearMap.trace_conj', hw, neg_zero, zpow_zero, one_mul]
  rfl

end EnhancedYangBaxterOperator

end YangBaxter
