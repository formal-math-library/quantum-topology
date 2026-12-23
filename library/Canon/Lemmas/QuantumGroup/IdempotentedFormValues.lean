/-
A value of the form of the idempotented quantum group on words mixing two indices.
-/
import Canon.Lemmas.QuantumGroup.IdempotentedFormExists

/-!
# A value of the form of `U̇` on mixed words

For two indices `i ≠ j` of a Cartan datum with simple roots `α i` and simple coroots `h i` such
that `⟨h_i, α_j⟩ = a_ij`, the value of Lusztig's form of the idempotented quantum group on
`F_j E_i E_j F_i 1_lam` and `E_i F_i 1_lam`, computed in the tensor square of `f`. It is the
example (2.23) of Khovanov and Lauda, *A diagrammatic approach to categorification of quantum
groups III*.

## Main results

* `QuantumGroup.Udot.TensorRep.rep_FEEF_vac`: the image of `F_j E_i E_j F_i 1_ζ` in `f ⊗ f`.
* `QuantumGroup.Udot.lusztigForm_FEEF_EF`, `QuantumGroup.Udot.IsLusztigForm.FEEF_EF`: the value.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Udot

namespace TensorRep

open UdotOver LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- `(_j r τ_j⁻¹) θ_i = 0` for `i ≠ j`. -/
theorem derTw_theta_of_ne {i j : I} (hij : i ≠ j) : derTw C j (theta C i) = 0 := by
  classical
  rw [derTw_apply, twistInv_theta, map_smul, der_theta, if_neg hij, smul_zero]

/-- `(_j r τ_j⁻¹) (θ_i θ_j) = q^(j·j) θ_i` for `i ≠ j`. -/
theorem derTw_theta_mul_theta {i j : I} (hij : i ≠ j) :
    derTw C j (theta C i * theta C j) =
      ((RatFunc.X : RatFunc ℚ) ^ (C.pairing j j)) • theta C i := by
  classical
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  rw [derTw_apply, map_mul, twistInv_theta, twistInv_theta, smul_mul_smul_comm, map_smul,
    der_theta_mul, if_neg hij, zero_add, der_theta, if_pos rfl, mul_one, smul_smul, ← zpow_add₀ hX,
    ← zpow_add₀ hX]
  congr 2
  ring

/-- The image of `F_j E_i E_j F_i 1_ζ` in `f ⊗ f`, for `i ≠ j`:
`θ_i θ_j ⊗ θ_j θ_i + b_j q^(j·j - i·j) θ_i ⊗ θ_i + a_i q^(i·i - i·j) (θ_j ⊗ θ_j + b_j q^(j·j))`. -/
theorem rep_FEEF_vac (ζ : X) {i j : I} (hij : i ≠ j) :
    rep C h ζ (word (RatFunc ℚ)
        [((-1 : ℤˣ), j), ((1 : ℤˣ), i), ((1 : ℤˣ), j), ((-1 : ℤˣ), i)]) (vac C) =
      (theta C i * theta C j) ⊗ₜ[RatFunc ℚ] (theta C j * theta C i) +
        (coeffF C h ζ j * (RatFunc.X : RatFunc ℚ) ^ (C.pairing j j) *
          (RatFunc.X : RatFunc ℚ) ^ (-C.pairing j i)) • (theta C i ⊗ₜ[RatFunc ℚ] theta C i) +
        (coeffE C h ζ i * (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j) *
          (RatFunc.X : RatFunc ℚ) ^ (C.pairing i i)) •
          (theta C j ⊗ₜ[RatFunc ℚ] theta C j +
            (coeffF C h ζ j * (RatFunc.X : RatFunc ℚ) ^ (C.pairing j j)) • vac C) := by
  rw [word_cons, word_cons, word_cons, word_cons, word_nil, mul_one, map_mul, map_mul, map_mul,
    Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, rep_ι_one, rep_ι_one,
    rep_ι_neg_one, rep_ι_neg_one, vac, fOp_one_tmul, mul_one, eOp_tmul, mul_one,
    derTw_theta_of_ne C hij, TensorProduct.tmul_zero, smul_zero, add_zero, eOp_tmul,
    derTw_theta, twist_theta, map_add, map_smul, fOp_tmul, derTw_theta_mul_theta C hij,
    twist_theta]
  simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, fOp_tmul, mul_one,
    derTw_theta, map_one, smul_add, smul_smul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (congrArg (· • _) ?_))
    (congrArg₂ (· + ·) (congrArg (· • _) ?_) (congrArg (· • _) ?_)) <;> ring

/-- `(θ_i θ_j, θ_i) = 0` in `f`. -/
theorem form_theta_mul_theta_theta (i j : I) :
    LusztigAlgebraB.form C (theta C i * theta C j) (theta C i) = 0 := by
  classical
  rw [form_theta_mul, der_theta, if_pos rfl, form_theta_one, mul_zero]

/-- `(θ_i θ_j, 1) = 0` in `f`. -/
theorem form_theta_mul_theta_one (i j : I) :
    LusztigAlgebraB.form C (theta C i * theta C j) 1 = 0 := by
  rw [form_theta_mul, der_one, map_zero, mul_zero]

/-- `(θ_j, θ_i) = 0` in `f` for `i ≠ j`. -/
theorem form_theta_theta_of_ne {i j : I} (hij : i ≠ j) :
    LusztigAlgebraB.form C (theta C j) (theta C i) = 0 := by
  classical
  have h1 := form_theta_mul C j 1 (theta C i)
  rw [mul_one, der_theta, if_neg hij, map_zero, mul_zero] at h1
  exact h1

/-- The form of `f ⊗ f` on the images of `F_j E_i E_j F_i 1_ζ` and `E_i F_i 1_ζ`. -/
theorem tensorForm_FEEF_EF {i j : I} (hij : i ≠ j) (a b c d : RatFunc ℚ) :
    tensorForm C ((theta C i * theta C j) ⊗ₜ[RatFunc ℚ] (theta C j * theta C i) +
        a • (theta C i ⊗ₜ[RatFunc ℚ] theta C i) +
        b • (theta C j ⊗ₜ[RatFunc ℚ] theta C j + d • vac C))
        (theta C i ⊗ₜ[RatFunc ℚ] theta C i + c • vac C) =
      a * ((1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹) ^ 2 + b * d * c := by
  have h1 : LusztigAlgebraB.form C (1 : LusztigAlgebraB C) (theta C i) = 0 := by
    rw [LusztigAlgebraB.form_symm, form_theta_one]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, vac, tensorForm_tmul,
    form_theta_theta, form_theta_one, h1, form_one_one, smul_eq_mul,
    form_theta_mul_theta_theta, form_theta_mul_theta_one, form_theta_theta_of_ne C hij]
  ring

end TensorRep

open TensorRep UdotOver

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- The value of the form on `F_j E_i E_j F_i 1_lam` and `E_i F_i 1_lam`, for `i ≠ j`:
`(q_i^(2 (1 - ⟨h_i, lam⟩)) q_j^(1 + ⟨h_j, lam⟩) q^(-i·j) + q_j^(1 + ⟨h_j, lam⟩) q^(-i·j)) /
((1 - q_i²)² (1 - q_j²))`. -/
theorem lusztigForm_FEEF_EF (hα : ∀ i j, h i (α j) = C.cartan i j) {i j : I} (hij : i ≠ j)
    (lam : X)
    (hw : lam + wt α [((-1 : ℤˣ), j), ((1 : ℤˣ), i), ((1 : ℤˣ), j), ((-1 : ℤˣ), i)] = lam)
    (hw' : lam + wt α [((1 : ℤˣ), i), ((-1 : ℤˣ), i)] = lam) :
    lusztigForm C α h hα lam lam
        (wordClass C α h lam lam [(-1, j), (1, i), (1, j), (-1, i)] hw)
        (wordClass C α h lam lam [(1, i), (-1, i)] hw') =
      ((RatFunc.X : RatFunc ℚ) ^ (2 * (C.d i : ℤ) * (1 - h i lam)) *
          (RatFunc.X : RatFunc ℚ) ^ ((C.d j : ℤ) * (1 + h j lam)) *
          (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j) +
        (RatFunc.X : RatFunc ℚ) ^ ((C.d j : ℤ) * (1 + h j lam)) *
          (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) *
        (((1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹) ^ 2 *
          (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d j) ^ 2)⁻¹) := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  change tensorForm C (rep C h lam (word (RatFunc ℚ)
      [((-1 : ℤˣ), j), ((1 : ℤˣ), i), ((1 : ℤˣ), j), ((-1 : ℤˣ), i)]) (vac C))
    (rep C h lam (word (RatFunc ℚ) [((1 : ℤˣ), i), ((-1 : ℤˣ), i)]) (vac C)) = _
  rw [rep_FEEF_vac C h lam hij, rep_EF_vac, tensorForm_FEEF_EF C hij, coeffE, coeffF,
    C.pairing_symm j i]
  have k1 : (RatFunc.X : RatFunc ℚ) ^ (-(C.d j : ℤ) * (1 - h j lam)) *
      (RatFunc.X : RatFunc ℚ) ^ (C.pairing j j) =
      (RatFunc.X : RatFunc ℚ) ^ ((C.d j : ℤ) * (1 + h j lam)) := by
    rw [← zpow_add₀ hX, CartanDatum.pairing, C.cartan_diag]
    congr 1
    ring
  have k2 : (RatFunc.X : RatFunc ℚ) ^ (2 * (C.d i : ℤ) * (1 - h i lam)) =
      ((RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * (1 + h i lam)) *
        (RatFunc.X : RatFunc ℚ) ^ (C.pairing i i)) ^ 2 := by
    rw [← zpow_add₀ hX, ← zpow_natCast, ← zpow_mul, CartanDatum.pairing, C.cartan_diag]
    congr 1
    push_cast
    ring
  rw [k2, ← k1]
  ring

variable {C α h}

/-- The value of a family of forms with the properties of `IsLusztigForm` on
`F_j E_i E_j F_i 1_lam` and `E_i F_i 1_lam`, for `i ≠ j`. -/
theorem IsLusztigForm.FEEF_EF (hα : ∀ i j, h i (α j) = C.cartan i j) {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigForm C α h B) {i j : I} (hij : i ≠ j) (lam : X)
    (hw : lam + wt α [((-1 : ℤˣ), j), ((1 : ℤˣ), i), ((1 : ℤˣ), j), ((-1 : ℤˣ), i)] = lam)
    (hw' : lam + wt α [((1 : ℤˣ), i), ((-1 : ℤˣ), i)] = lam) :
    B lam lam (wordClass C α h lam lam [(-1, j), (1, i), (1, j), (-1, i)] hw)
        (wordClass C α h lam lam [(1, i), (-1, i)] hw') =
      ((RatFunc.X : RatFunc ℚ) ^ (2 * (C.d i : ℤ) * (1 - h i lam)) *
          (RatFunc.X : RatFunc ℚ) ^ ((C.d j : ℤ) * (1 + h j lam)) *
          (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j) +
        (RatFunc.X : RatFunc ℚ) ^ ((C.d j : ℤ) * (1 + h j lam)) *
          (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) *
        (((1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹) ^ 2 *
          (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d j) ^ 2)⁻¹) := by
  rw [hB.eq_lusztigForm hα]
  exact lusztigForm_FEEF_EF C α h hα hij lam hw hw'

end Udot

end QuantumGroup
