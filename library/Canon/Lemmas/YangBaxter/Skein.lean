import Canon.Lemmas.YangBaxter.Operators
import Canon.Lemmas.YangBaxter.Values

/-!
# Skein relations and cut strands for the braid invariant

Two linear properties of the invariant `T` of an enhanced Yang–Baxter operator `(R, μ, a, b)`.

* If the `R`-matrix satisfies a quadratic relation `x R - y R⁻¹ = z id`, the invariant satisfies
  the skein relation `x a T (β σ_i γ) - y a⁻¹ T (β σ_i⁻¹ γ) = z T (β γ)`. For the operator of
  the Jones polynomial this is the skein relation of the Jones polynomial.
* Cutting the closure of a braid open along its first strand: `T (β)` is the trace of `μ`
  composed with the operator on `V` obtained by closing all strands but the first through `μ`.
  When this operator is a scalar `c`, `T (β) = c Tr μ`, which vanishes when `Tr μ = 0`.

## Main results

* `YangBaxter.EnhancedYangBaxterOperator.invariant_skein`
* `YangBaxter.jonesOperator_invariant_skein`
* `YangBaxter.EnhancedYangBaxterOperator.invariant_eq_trace_comp_partialTraceRight`
* `YangBaxter.EnhancedYangBaxterOperator.invariant_eq_mul_trace_of_eq_smul_id`
-/

open TensorProduct

namespace YangBaxter

/-! ### Skein relations -/

/-- The quadratic relation of the `R`-matrix of the Jones polynomial:
`t R - t⁻¹ R⁻¹ = (t² - t⁻²) id`. -/
theorem jonesR_skein (t : ℂˣ) :
    (t : ℂ) • (jonesR t).toLinearMap - (t : ℂ)⁻¹ • (jonesR t).symm.toLinearMap =
      ((t : ℂ) ^ 2 - (t : ℂ)⁻¹ ^ 2) • LinearMap.id := by
  have ht : (t : ℂ) ≠ 0 := t.ne_zero
  apply planeSqBasis.ext
  rintro ⟨i, j⟩
  rw [planeSqBasis_apply]
  fin_cases i <;> fin_cases j <;>
    simp [jonesR_apply, jonesR_symm_apply, jonesRFun, jonesRInvFun, smul_smul, ht] <;>
    first | ring1 | (match_scalars; field_simp; try ring1)

section Skein

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- A skein relation for the invariant of braids: if the `R`-matrix satisfies the quadratic
relation `x R - y R⁻¹ = z id`, then for braids `β`, `γ` on `n` strands and a generator `σ i`,
`x a T (β σ_i γ) - y a⁻¹ T (β σ_i⁻¹ γ) = z T (β γ)`. -/
theorem EnhancedYangBaxterOperator.invariant_skein (E : EnhancedYangBaxterOperator V)
    (x y z : ℂ)
    (hR : x • E.R.toLinearMap - y • E.R.symm.toLinearMap = z • LinearMap.id) {n : ℕ}
    (β γ : Braid.BraidGroup n) (i : Fin (n - 1)) :
    x * (E.a : ℂ) * E.invariant (β * Braid.BraidGroup.σ i * γ) -
        y * (E.a : ℂ)⁻¹ * E.invariant (β * (Braid.BraidGroup.σ i)⁻¹ * γ) =
      z * E.invariant (β * γ) := by
  have ha : (E.a : ℂ) ≠ 0 := E.a.ne_zero
  have hS : x • adjacentSite ℂ V n i E.R.toLinearMap -
      y • adjacentSite ℂ V n i E.R.symm.toLinearMap = z • (1 : Module.End ℂ (⨂[ℂ]^n V)) := by
    rw [← map_smul, ← map_smul, ← map_sub, hR, map_smul, ← Module.End.one_eq_id, map_one]
  have hΦ : x • ((E.braidRep n (β * Braid.BraidGroup.σ i * γ) :
        LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^n V)) : Module.End ℂ (⨂[ℂ]^n V)) -
      y • ((E.braidRep n (β * (Braid.BraidGroup.σ i)⁻¹ * γ) :
        LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^n V)) : Module.End ℂ (⨂[ℂ]^n V)) =
      z • ((E.braidRep n (β * γ) : LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^n V)) :
        Module.End ℂ (⨂[ℂ]^n V)) := by
    have key : ∀ A S S' B : Module.End ℂ (⨂[ℂ]^n V),
        x • (A * S * B) - y • (A * S' * B) = A * (x • S - y • S') * B := by
      intro A S S' B
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, Units.val_mul, Units.val_mul, Units.val_mul,
      Units.val_mul, Units.val_mul, E.braidRep_σ, E.braidRep_σ_inv, key, hS, mul_smul_comm,
      mul_one, smul_mul_assoc]
  have hw1 : Multiplicative.toAdd (Braid.BraidGroup.exponentSum n
      (β * Braid.BraidGroup.σ i * γ)) =
      Multiplicative.toAdd (Braid.BraidGroup.exponentSum n (β * γ)) + 1 := by
    rw [Braid.BraidGroup.toAdd_exponentSum_mul, Braid.BraidGroup.toAdd_exponentSum_mul,
      Braid.BraidGroup.toAdd_exponentSum_mul, Braid.BraidGroup.toAdd_exponentSum_σ]
    ring
  have hw2 : Multiplicative.toAdd (Braid.BraidGroup.exponentSum n
      (β * (Braid.BraidGroup.σ i)⁻¹ * γ)) =
      Multiplicative.toAdd (Braid.BraidGroup.exponentSum n (β * γ)) - 1 := by
    rw [Braid.BraidGroup.toAdd_exponentSum_mul, Braid.BraidGroup.toAdd_exponentSum_mul,
      Braid.BraidGroup.toAdd_exponentSum_mul, Braid.BraidGroup.toAdd_exponentSum_σ_inv]
    ring
  have htr := congrArg (fun F : Module.End ℂ (⨂[ℂ]^n V) => LinearMap.trace ℂ (⨂[ℂ]^n V)
    (F ∘ₗ PiTensorProduct.map fun _ : Fin n => E.μ.toLinearMap)) hΦ
  simp only [LinearMap.sub_comp, LinearMap.smul_comp, map_sub, map_smul, smul_eq_mul] at htr
  have e1 : (E.a : ℂ) ^ (-(Multiplicative.toAdd (Braid.BraidGroup.exponentSum n (β * γ)) + 1)) =
      (E.a : ℂ) ^ (-Multiplicative.toAdd (Braid.BraidGroup.exponentSum n (β * γ))) *
        (E.a : ℂ)⁻¹ := by
    rw [neg_add, zpow_add₀ ha, zpow_neg_one]
  have e2 : (E.a : ℂ) ^ (-(Multiplicative.toAdd (Braid.BraidGroup.exponentSum n (β * γ)) - 1)) =
      (E.a : ℂ) ^ (-Multiplicative.toAdd (Braid.BraidGroup.exponentSum n (β * γ))) *
        (E.a : ℂ) := by
    rw [neg_sub, sub_eq_add_neg, add_comm, zpow_add₀ ha, zpow_one]
  unfold EnhancedYangBaxterOperator.invariant
  rw [hw1, hw2, e1, e2]
  linear_combination ((E.a : ℂ) ^ (-Multiplicative.toAdd (Braid.BraidGroup.exponentSum n
      (β * γ))) * (E.b : ℂ) ^ (-(n : ℤ))) * htr +
    ((E.a : ℂ) ^ (-Multiplicative.toAdd (Braid.BraidGroup.exponentSum n (β * γ))) *
      (E.b : ℂ) ^ (-(n : ℤ))) *
      (x * LinearMap.trace ℂ (⨂[ℂ]^n V)
          (((E.braidRep n (β * Braid.BraidGroup.σ i * γ) :
            LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^n V)) : Module.End ℂ (⨂[ℂ]^n V)) ∘ₗ
            PiTensorProduct.map fun _ : Fin n => E.μ.toLinearMap) -
        y * LinearMap.trace ℂ (⨂[ℂ]^n V)
          (((E.braidRep n (β * (Braid.BraidGroup.σ i)⁻¹ * γ) :
            LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^n V)) : Module.End ℂ (⨂[ℂ]^n V)) ∘ₗ
            PiTensorProduct.map fun _ : Fin n => E.μ.toLinearMap)) * mul_inv_cancel₀ ha

end Skein

/-- The skein relation of the Jones polynomial for the invariant of braids, with `q = t⁴`:
`q T (β σ_i γ) - q⁻¹ T (β σ_i⁻¹ γ) = (q^{1/2} - q^{-1/2}) T (β γ)`. -/
theorem jonesOperator_invariant_skein (t : ℂˣ) {n : ℕ} (β γ : Braid.BraidGroup n)
    (i : Fin (n - 1)) :
    (t : ℂ) ^ 4 * (jonesOperator t).invariant (β * Braid.BraidGroup.σ i * γ) -
        (t : ℂ)⁻¹ ^ 4 * (jonesOperator t).invariant (β * (Braid.BraidGroup.σ i)⁻¹ * γ) =
      ((t : ℂ) ^ 2 - (t : ℂ)⁻¹ ^ 2) * (jonesOperator t).invariant (β * γ) := by
  have ht : (t : ℂ) ≠ 0 := t.ne_zero
  have h := (jonesOperator t).invariant_skein (t : ℂ) (t : ℂ)⁻¹ ((t : ℂ) ^ 2 - (t : ℂ)⁻¹ ^ 2)
    (jonesR_skein t) β γ i
  rw [← h, jonesOperator_a, Units.val_pow_eq_pow_val]
  field_simp

/-! ### Cutting the first strand -/

section

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V]

/-- Two linear maps out of `V ⊗ V^{⊗ n}` that agree on the tensors `x ⊗ (⨂ v)` are equal. -/
theorem hom_ext_tmul_tprod {n : ℕ} {P : Type*} [AddCommGroup P] [Module k P]
    {f g : V ⊗[k] (⨂[k]^n V) →ₗ[k] P}
    (h : ∀ (x : V) (v : Fin n → V),
      f (x ⊗ₜ[k] PiTensorProduct.tprod k v) = g (x ⊗ₜ[k] PiTensorProduct.tprod k v)) : f = g := by
  refine TensorProduct.ext (LinearMap.ext fun x =>
    PiTensorProduct.ext (MultilinearMap.ext fun v => ?_))
  exact h x v

/-- Through an identification `V ⊗ V^{⊗ n} ≃ V^{⊗ (n + 1)}` that puts a new first tensor factor,
an operator `A` acting on the first factor of `V^{⊗ (n + 1)}` is `A ⊗ id`. -/
theorem conj_oneSite_zero {n : ℕ} (φ : V ⊗[k] (⨂[k]^n V) ≃ₗ[k] ⨂[k]^(n + 1) V)
    (hφ : ∀ (x : V) (v : Fin n → V), φ (x ⊗ₜ[k] PiTensorProduct.tprod k v) =
      PiTensorProduct.tprod k (Fin.cons (α := fun _ => V) x v)) (A : Module.End k V) :
    φ.symm.conj (oneSite k V (0 : Fin (n + 1)) A) = LinearMap.rTensor (⨂[k]^n V) A := by
  apply hom_ext_tmul_tprod
  intro x v
  rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, LinearEquiv.symm_symm, hφ, oneSite_tprod, LinearMap.rTensor_tmul,
    LinearEquiv.symm_apply_eq, hφ, Fin.cons_zero, Fin.update_cons_zero]

end

section

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The invariant of a braid on `n + 1` strands through the operator of the `(1, 1)`-tangle
obtained by cutting the closure of the braid open along its first strand: with all strands but
the first closed through `μ`, `T (β) = a^{-w(β)} b^{-(n + 1)} Tr (μ ∘ Tr_{2, …, n + 1}
(Φ (β) (id ⊗ μ^{⊗ n})))`. Here `φ` is any identification `V ⊗ V^{⊗ n} ≃ V^{⊗ (n + 1)}` that puts
a new first tensor factor. -/
theorem EnhancedYangBaxterOperator.invariant_eq_trace_comp_partialTraceRight
    (E : EnhancedYangBaxterOperator V) (n : ℕ) (β : Braid.BraidGroup (n + 1))
    (φ : V ⊗[ℂ] (⨂[ℂ]^n V) ≃ₗ[ℂ] ⨂[ℂ]^(n + 1) V)
    (hφ : ∀ (x : V) (v : Fin n → V), φ (x ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (Fin.cons (α := fun _ => V) x v)) :
    E.invariant β =
      (E.a : ℂ) ^ (-Multiplicative.toAdd (Braid.BraidGroup.exponentSum (n + 1) β)) *
        (E.b : ℂ) ^ (-((n + 1 : ℕ) : ℤ)) *
        LinearMap.trace ℂ V (E.μ.toLinearMap ∘ₗ partialTraceRight ℂ V (⨂[ℂ]^n V)
          (φ.symm.conj (((E.braidRep (n + 1) β : LinearMap.GeneralLinearGroup ℂ
              (⨂[ℂ]^(n + 1) V)) : Module.End ℂ (⨂[ℂ]^(n + 1) V)) ∘ₗ
            PiTensorProduct.map (Function.update (fun _ : Fin (n + 1) => E.μ.toLinearMap) 0
              LinearMap.id)))) := by
  have hμ : PiTensorProduct.map (fun _ : Fin (n + 1) => E.μ.toLinearMap) =
      PiTensorProduct.map (Function.update (fun _ : Fin (n + 1) => E.μ.toLinearMap) 0
        LinearMap.id) ∘ₗ oneSite ℂ V (0 : Fin (n + 1)) E.μ.toLinearMap := by
    rw [oneSite_eq_map, ← PiTensorProduct.map_comp]
    congr 1
    funext j
    by_cases hj : j = 0
    · subst hj
      simp
    · simp [hj]
  unfold EnhancedYangBaxterOperator.invariant
  rw [hμ, ← LinearMap.comp_assoc, ← LinearMap.trace_conj' _ φ.symm, LinearEquiv.conj_comp,
    conj_oneSite_zero φ hφ, ← trace_partialTraceRight, ← Module.End.mul_eq_comp,
    partialTraceRight_mul_rTensor, LinearMap.trace_mul_comm]
  rfl

/-- If the operator of the `(1, 1)`-tangle obtained by cutting the closure of a braid open along
its first strand, normalised by `a^{-w(β)} b^{-(n + 1)}`, is the scalar `c`, then
`T (β) = c Tr μ`. -/
theorem EnhancedYangBaxterOperator.invariant_eq_mul_trace_of_eq_smul_id
    (E : EnhancedYangBaxterOperator V) (n : ℕ) (β : Braid.BraidGroup (n + 1))
    (φ : V ⊗[ℂ] (⨂[ℂ]^n V) ≃ₗ[ℂ] ⨂[ℂ]^(n + 1) V)
    (hφ : ∀ (x : V) (v : Fin n → V), φ (x ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (Fin.cons (α := fun _ => V) x v)) (c : ℂ)
    (hc : ((E.a : ℂ) ^ (-Multiplicative.toAdd (Braid.BraidGroup.exponentSum (n + 1) β)) *
        (E.b : ℂ) ^ (-((n + 1 : ℕ) : ℤ))) •
      partialTraceRight ℂ V (⨂[ℂ]^n V)
        (φ.symm.conj (((E.braidRep (n + 1) β : LinearMap.GeneralLinearGroup ℂ
            (⨂[ℂ]^(n + 1) V)) : Module.End ℂ (⨂[ℂ]^(n + 1) V)) ∘ₗ
          PiTensorProduct.map (Function.update (fun _ : Fin (n + 1) => E.μ.toLinearMap) 0
            LinearMap.id))) = c • LinearMap.id) :
    E.invariant β = c * LinearMap.trace ℂ V E.μ.toLinearMap := by
  rw [E.invariant_eq_trace_comp_partialTraceRight n β φ hφ, ← smul_eq_mul, ← map_smul,
    ← LinearMap.comp_smul, hc, LinearMap.comp_smul, LinearMap.comp_id, map_smul, smul_eq_mul]

end

end YangBaxter
