/-
The canonical elements of Lusztig's algebra for his form in his variable, acting on a tensor product
of integrable highest weight modules.
-/
import Canon.Lemmas.FurtherNotions.TensorBar
import Canon.Lemmas.QuantumGroup.LusztigFormV
import Canon.QuantumGroup.CanonicalAction
import Canon.QuantumGroup.StandardVector

/-!
# The operators `∑ b⁻ (b*)⁺` in Lusztig's variable `v = q`

Let `b` run over a basis of the weight space `f_ν` of Lusztig's algebra `f` and `b*` over the dual
basis for his form in his variable `v = q`, with `(θ_i, θ_i) = (1 - q_i⁻²)⁻¹`.  The quasi-R-matrix
of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` is made of the operators `∑ b⁻ (b*)⁺`, in which `b⁻` acts on the first
factors through the `F_i` and the coproduct `F_i ⊗ K_i + 1 ⊗ F_i`, and `(b*)⁺` on the next factor
through the `E_i`.  On a given vector all but finitely many of them vanish.

They are the operators `canonicalSum`, for the variable `v = q⁻¹`, conjugated by the tensor product
of the bar involutions of the factors (`canonicalSumV_apply`).

## Main definitions

* `QuantumGroup.IntegrableModule.RootForm.lowerUpToV C lam r`: the action of `f` on the first `r`
  factors through the `F_i` and the coproduct.
* `QuantumGroup.IntegrableModule.RootForm.canonicalActionV C lam m ν`: the operator `∑ b⁻ (b*)⁺` of
  weight `ν` between the first factors and the factor `m`.
* `QuantumGroup.IntegrableModule.RootForm.canonicalSumV C lam m a`: the operator
  `∑_ν a_ν ∑ b⁻ (b*)⁺`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace IntegrableModule.RootForm

open FurtherNotions.TensorBar

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-- The tensor product of the bar involutions turns a polynomial in the `F_i` on the first `r`
factors, through the coproduct `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`, into its bar-conjugate in the `F_i` through
the coproduct `F_i ⊗ K_i + 1 ⊗ F_i`. -/
theorem piTensorBar_lift_lowerGen (r : ℕ) (P : FreeAlgebra (RatFunc ℚ) I)
    (z : ⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m)) :
    piTensorBar C lam (FreeAlgebra.lift (RatFunc ℚ) (fun i => lowerGen C lam r i) P z) =
      FreeAlgebra.lift (RatFunc ℚ) (fun i => lowerGenBar C lam r i) (LusztigFree.bar P)
        (piTensorBar C lam z) := by
  induction P using LusztigFree.induction_word generalizing z with
  | hw w =>
    rw [LusztigFree.bar_word]
    induction w generalizing z with
    | nil => rw [LusztigFree.word_nil, map_one, map_one, Module.End.one_apply, Module.End.one_apply]
    | cons i w ih =>
      rw [LusztigFree.word_cons, map_mul, map_mul, FreeAlgebra.lift_ι_apply,
        FreeAlgebra.lift_ι_apply, Module.End.mul_apply, Module.End.mul_apply, ← ih]
      exact piTensorBar_lowerGen C lam r i _
  | hadd x y hx hy => rw [map_add, LinearMap.add_apply, map_add, hx, hy, map_add, map_add,
      LinearMap.add_apply]
  | hsmul a x hx => rw [map_smul, LinearMap.smul_apply, map_smulₛₗ, hx, LusztigFree.bar_smul,
      map_smul, LinearMap.smul_apply]

/-- The `F_i` on the first `r` factors, through the coproduct `F_i ⊗ K_i + 1 ⊗ F_i`, satisfy the
relations of the generators of Lusztig's algebra `f`. -/
theorem lift_lowerGenBar_eq_zero (r : ℕ) {P : FreeAlgebra (RatFunc ℚ) I}
    (hP : P ∈ LusztigFree.formRadical C) :
    FreeAlgebra.lift (RatFunc ℚ) (fun i => lowerGenBar C lam r i) P = 0 := by
  refine LinearMap.ext fun z => ?_
  have h := piTensorBar_lift_lowerGen C lam r (LusztigFree.bar P) (piTensorBar C lam z)
  rw [lift_lowerGen_eq_zero C lam r (LusztigFree.bar_mem_radical C hP), LusztigFree.bar_bar,
    piTensorBar_piTensorBar, LinearMap.zero_apply, map_zero] at h
  exact h.symm

/-- The action of Lusztig's algebra `f` on `V(λ)` through the `E_i` commutes with the bar
involutions. -/
theorem bar_raiseHom (n : I → ℕ) (x : LusztigAlgebraB C) (v : Carrier C n) :
    bar C n (raiseHom C n x v) = raiseHom C n (LusztigAlgebraB.bar C x) (bar C n v) := by
  induction x using LusztigAlgebraB.induction_on with
  | h P =>
    rw [LusztigAlgebraB.bar_mk]
    induction P using LusztigFree.induction_word generalizing v with
    | hw w =>
      rw [LusztigFree.bar_word]
      induction w generalizing v with
      | nil => rw [LusztigFree.word_nil, map_one, map_one, Module.End.one_apply,
          Module.End.one_apply]
      | cons i w ih =>
        rw [LusztigFree.word_cons, map_mul, map_mul, LusztigAlgebraB.mk_ι, raiseHom_theta,
          Module.End.mul_apply, Module.End.mul_apply, bar_opE, ih]
    | hadd x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | hsmul a x hx => rw [map_smul, map_smul, LinearMap.smul_apply, bar_smul, hx,
        LusztigFree.bar_smul, map_smul, map_smul, LinearMap.smul_apply]

/-- The action of Lusztig's algebra `f` on `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` through the operators `F_i` on the
first `r` factors: the algebra homomorphism that sends `θ_i` to `F_i` acting on the first `r`
factors through the coproduct `Δ F_i = F_i ⊗ K_i + 1 ⊗ F_i`, and as the identity on the other
factors. -/
noncomputable def lowerUpToV (r : ℕ) :
    LusztigAlgebraB C →ₐ[RatFunc ℚ]
      Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m)) :=
  Ideal.Quotient.liftₐ (LusztigFree.formRadical C)
    (FreeAlgebra.lift (RatFunc ℚ) fun i => lowerGenBar C lam r i)
    fun _ hP => lift_lowerGenBar_eq_zero C lam r hP

/-- The operator `∑ b⁻ (b*)⁺` of weight `ν` between the first factors and the factor `m` of
`V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`: here `b` runs over a basis of `f_ν` with dual basis `b*` for Lusztig's form
in his variable `v = q`, `b⁻` acts through the `F_i` and the coproduct `F_i ⊗ K_i + 1 ⊗ F_i` on the
factors before `m`, and `(b*)⁺` acts through the `E_i` on the factor `m`. -/
noncomputable def canonicalActionV (m : Fin l) (ν : I →₀ ℕ) :
    Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m)) :=
  TensorProduct.lift
    ((LinearMap.mul (RatFunc ℚ) (Module.End (RatFunc ℚ)
        (⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m)))).compl₁₂
      (lowerUpToV C lam m).toLinearMap (raiseAt C lam m))
    (LusztigAlgebraB.canonicalElementV C ν)

/-- The operator `∑ b⁻ (b*)⁺` in the variable `v = q` is the one in the variable `v = q⁻¹`,
conjugated by the tensor product of the bar involutions of the factors. -/
theorem canonicalActionV_apply (m : Fin l) (ν : I →₀ ℕ)
    (w : ⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m)) :
    canonicalActionV C lam m ν w =
      piTensorBar C lam (canonicalAction C lam m ν (piTensorBar C lam w)) := by
  obtain ⟨S, hS, hV⟩ := LusztigAlgebraB.exists_canonicalElementV_eq_sum C ν
  rw [canonicalActionV, canonicalAction, hS, hV, map_sum, map_sum, LinearMap.sum_apply,
    LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hlow : ∀ (x : LusztigAlgebraB C) (z : ⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m)),
      piTensorBar C lam (lowerUpTo C lam m x z) =
        lowerUpToV C lam m (LusztigAlgebraB.bar C x) (piTensorBar C lam z) := fun x z => by
    induction x using LusztigAlgebraB.induction_on with
    | h P => exact piTensorBar_lift_lowerGen C lam m P z
  have hraise : ∀ (x : LusztigAlgebraB C) (z : ⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m)),
      piTensorBar C lam (raiseAt C lam m x z) =
        raiseAt C lam m (LusztigAlgebraB.bar C x) (piTensorBar C lam z) := fun x z => by
    refine piTensorBar_map C lam (fun m' v => ?_) z
    by_cases h : m' = m
    · subst h
      rw [Function.update_self, Function.update_self]
      exact bar_raiseHom C (lam m') x v
    · rw [Function.update_of_ne h, Function.update_of_ne h]
      rfl
  simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    AlgHom.toLinearMap_apply, Module.End.mul_apply]
  rw [hlow, hraise, piTensorBar_piTensorBar]

/-- Each vector of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` is killed by all but finitely many of the multiples
`a_ν ∑ b⁻ (b*)⁺` of the operators between the first factors and the factor `m`. -/
theorem finite_support_smul_canonicalActionV (m : Fin l) (a : (I →₀ ℕ) → RatFunc ℚ)
    (w : ⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m)) :
    (Function.support fun ν : I →₀ ℕ => a ν • canonicalActionV C lam m ν w).Finite := by
  refine (finite_support_canonicalAction C lam m (piTensorBar C lam w)).subset fun ν hν h0 => hν ?_
  change canonicalAction C lam m ν (piTensorBar C lam w) = 0 at h0
  change a ν • canonicalActionV C lam m ν w = 0
  rw [canonicalActionV_apply, h0, map_zero, smul_zero]

/-- The operator `∑_ν a_ν ∑ b⁻ (b*)⁺` of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`, between the first factors and the
factor `m`: the sum over all weights `ν` of `f`, with coefficients `a_ν`, of the operators
`∑ b⁻ (b*)⁺` in Lusztig's variable `v = q`, of which all but finitely many kill a given vector. -/
noncomputable def canonicalSumV (m : Fin l) (a : (I →₀ ℕ) → RatFunc ℚ) :
    Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m)) where
  toFun w := ∑ᶠ ν : I →₀ ℕ, a ν • canonicalActionV C lam m ν w
  map_add' x y := by
    rw [← finsum_add_distrib (finite_support_smul_canonicalActionV C lam m a x)
      (finite_support_smul_canonicalActionV C lam m a y)]
    refine finsum_congr fun ν => ?_
    rw [map_add, smul_add]
  map_smul' c x := by
    rw [RingHom.id_apply, smul_finsum]
    refine finsum_congr fun ν => ?_
    rw [map_smul, smul_comm]

/-- The operator `∑_ν a_ν ∑ b⁻ (b*)⁺` in the variable `v = q` is the one in the variable `v = q⁻¹`,
with the coefficients `a_ν` at `q⁻¹`, conjugated by the tensor product of the bar involutions of the
factors. -/
theorem canonicalSumV_apply (m : Fin l) (a : (I →₀ ℕ) → RatFunc ℚ)
    (w : ⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m)) :
    canonicalSumV C lam m a w =
      piTensorBar C lam (canonicalSum C lam m (fun ν => ratFuncBar (a ν)) (piTensorBar C lam w)) := by
  change ∑ᶠ ν : I →₀ ℕ, a ν • canonicalActionV C lam m ν w =
    piTensorBar C lam (∑ᶠ ν : I →₀ ℕ, ratFuncBar (a ν) • canonicalAction C lam m ν _)
  rw [map_finsum _ (finite_support_smul_canonicalAction C lam m _ _)]
  refine finsum_congr fun ν => ?_
  rw [canonicalActionV_apply, map_smulₛₗ, ratFuncBar_ratFuncBar]

end IntegrableModule.RootForm

end QuantumGroup
