/-
The factor-wise q-Shapovalov form twisted by the inverse of the quasi-R-matrix.
-/
import Canon.Lemmas.Supplements.TwistedShapovalov.InverseQuasiR
import Canon.Lemmas.QuantumGroup.TensorShapovalovAdjoint
import Canon.Lemmas.QuantumGroup.TwistedShapovalovUnique

/-!
# The invariant form for the coproduct `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`

The quantum group acts on `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` by `IntegrableModule.piTensorE` and `piTensorF`,
through the coproduct `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`, `E_i ⊗ 1 + K_i ⊗ E_i`.  For this action the form
`⟨x, Θ⁻¹ y⟩_Ш`, with the inverse of the quasi-R-matrix `Θ = Θ^(ℓ)` in the second variable of the
factor-wise q-Shapovalov form, satisfies `⟨u x, y⟩ = ⟨x, τ(u) y⟩`, where `τ(F_i) = q_i⁻¹ K_i E_i`,
`τ(E_i) = q_i⁻¹ K_i⁻¹ F_i` and `τ(K_i) = K_i⁻¹`.  The form `⟨Θ x, y⟩_Ш` has this property for the
action through the bar-conjugate coproduct, and `Θ` takes the one action and form to the other:
`⟨Θ x, Θ⁻¹ Θ y⟩_Ш = ⟨Θ x, y⟩_Ш`.

## Main results

* `inverse_quasiR`: the inverse of `Θ^(ℓ)` is its bar-conjugate.
* `piTensorShapovalov_piTensorF_inverse`, `piTensorShapovalov_piTensorE_inverse`,
  `piTensorShapovalov_actK_inverse`: the form is invariant.
* `piTensorShapovalov_snocTensor_vector_inverse`: tensoring with the highest weight vector of a new
  last factor is an isometry.
* `eq_piTensorShapovalov_inverse_of_hermitian`: these properties determine the forms.
-/

open scoped TensorProduct

namespace Supplements.TwistedShapovalov

open FurtherNotions.TensorBar QuantumGroup QuantumGroup.IntegrableModule
  QuantumGroup.IntegrableModule.RootForm

section RootForm

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-- In the form `⟨x, Θ̄ y⟩_Ш` the generator `F_i` through the coproduct `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`
moves to the second variable as `q_i⁻¹ K_i E_i`. -/
theorem piTensorShapovalov_piTensorF_quasiRBar (i : I)
    (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    Carrier.piTensorShapovalov C lam (Carrier.piTensorF C lam i x) (Carrier.quasiRBar C lam y) =
      Carrier.piTensorShapovalov C lam x (Carrier.quasiRBar C lam
        (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
          PiTensorProduct.map (fun m => opK C (lam m) i) (Carrier.piTensorE C lam i y))) := by
  have h1 := LinearMap.congr_fun (quasiRBar_commute_map_opK C lam i).eq
    (Carrier.piTensorE C lam i y)
  have h2 := LinearMap.congr_fun (quasiRBar_mul_piTensorE C lam i) y
  rw [Module.End.mul_apply, Module.End.mul_apply] at h1 h2
  have h3 := piTensorShapovalovFlip_piTensorF C lam i (Carrier.quasiRBar C lam y) x
  rwa [← h2, ← h1, ← map_smul (Carrier.quasiRBar C lam), piTensorShapovalovFlip_eq_flip,
    piTensorShapovalovFlip_eq_flip] at h3

/-- In the form `⟨x, Θ̄ y⟩_Ш` the generator `E_i` through the coproduct `E_i ⊗ 1 + K_i ⊗ E_i` moves
to the second variable as `q_i⁻¹ K_i⁻¹ F_i`. -/
theorem piTensorShapovalov_piTensorE_quasiRBar (i : I)
    (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    Carrier.piTensorShapovalov C lam (Carrier.piTensorE C lam i x) (Carrier.quasiRBar C lam y) =
      Carrier.piTensorShapovalov C lam x (Carrier.quasiRBar C lam
        (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
          PiTensorProduct.map (fun m => opKInv C (lam m) i) (Carrier.piTensorF C lam i y))) := by
  have h1 := LinearMap.congr_fun (quasiRBar_commute_map_opKInv C lam i).eq
    (Carrier.piTensorF C lam i y)
  have h2 := LinearMap.congr_fun (quasiRBar_mul_piTensorF C lam i) y
  rw [Module.End.mul_apply, Module.End.mul_apply] at h1 h2
  have h3 := piTensorShapovalovFlip_piTensorE C lam i (Carrier.quasiRBar C lam y) x
  rwa [← h2, ← h1, ← map_smul (Carrier.quasiRBar C lam), piTensorShapovalovFlip_eq_flip,
    piTensorShapovalovFlip_eq_flip] at h3

/-- In the form `⟨x, Θ̄ y⟩_Ш` the element `K_i` moves to the second variable as `K_i⁻¹`. -/
theorem piTensorShapovalov_map_opK_quasiRBar (i : I)
    (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    Carrier.piTensorShapovalov C lam (PiTensorProduct.map (fun m => opK C (lam m) i) x)
        (Carrier.quasiRBar C lam y) =
      Carrier.piTensorShapovalov C lam x (Carrier.quasiRBar C lam
        (PiTensorProduct.map (fun m => opKInv C (lam m) i) y)) := by
  have h1 := LinearMap.congr_fun (quasiRBar_commute_map_opKInv C lam i).eq y
  rw [Module.End.mul_apply, Module.End.mul_apply] at h1
  have h3 := piTensorShapovalovFlip_map_opK C lam i (Carrier.quasiRBar C lam y) x
  rwa [← h1, piTensorShapovalovFlip_eq_flip, piTensorShapovalovFlip_eq_flip] at h3

end RootForm

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
  {l : ℕ} (lam : Fin l → P) (hlam : ∀ m, W.IsDominant (lam m))

/-- The inverse of the quasi-R-matrix is its bar-conjugate. -/
theorem inverse_quasiR :
    Ring.inverse (quasiR W lam hlam) = Carrier.quasiRBar C fun m => labels W (lam m) := by
  have h : IsUnit (quasiR W lam hlam) := isUnit_quasiR C fun m => labels W (lam m)
  exact h.mul_right_cancel ((Ring.inverse_mul_cancel _ h).trans
    (quasiRBar_mul_quasiR C fun m => labels W (lam m)).symm)

/-- `Θ⁻¹ Θ x = x`. -/
theorem inverse_quasiR_quasiR (x : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) :
    Ring.inverse (quasiR W lam hlam) (quasiR W lam hlam x) = x := by
  rw [inverse_quasiR]
  exact LinearMap.congr_fun (quasiRBar_mul_quasiR C fun m => labels W (lam m)) x

/-- `Θ Θ⁻¹ x = x`. -/
theorem quasiR_inverse_quasiR (x : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) :
    quasiR W lam hlam (Ring.inverse (quasiR W lam hlam) x) = x := by
  rw [inverse_quasiR]
  exact LinearMap.congr_fun (quasiR_mul_quasiRBar C fun m => labels W (lam m)) x

/-- The inverse of the quasi-R-matrix maps the integral form of the tensor product into itself. -/
theorem inverse_quasiR_mem_piTensorIntegralForm
    {x : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)}
    (hx : x ∈ piTensorIntegralForm W lam hlam) :
    Ring.inverse (quasiR W lam hlam) x ∈ piTensorIntegralForm W lam hlam := by
  rw [inverse_quasiR]
  exact quasiRBar_mem_piTensorIntegralForm C (fun m => labels W (lam m)) hx

/-- The quasi-R-matrix as an automorphism of the integral form of the tensor product. -/
noncomputable def integralQuasiR :
    piTensorIntegralForm W lam hlam ≃+ piTensorIntegralForm W lam hlam where
  toFun x := ⟨quasiR W lam hlam x, quasiR_mem_piTensorIntegralForm W lam hlam x.2⟩
  invFun x := ⟨Ring.inverse (quasiR W lam hlam) x,
    inverse_quasiR_mem_piTensorIntegralForm W lam hlam x.2⟩
  left_inv x := Subtype.ext (inverse_quasiR_quasiR W lam hlam x)
  right_inv x := Subtype.ext (quasiR_inverse_quasiR W lam hlam x)
  map_add' x y := Subtype.ext (map_add (quasiR W lam hlam) x.1 y.1)

/-- In the form `⟨x, Θ⁻¹ y⟩_Ш` on `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` the generator `F_i` moves to the second
variable as `q_i⁻¹ K_i E_i`. -/
theorem piTensorShapovalov_piTensorF_inverse (i : I)
    (x y : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) :
    piTensorShapovalov W lam hlam (piTensorF W lam hlam i x)
        (Ring.inverse (quasiR W lam hlam) y) =
      piTensorShapovalov W lam hlam x (Ring.inverse (quasiR W lam hlam)
        (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
          actK W lam hlam i (piTensorE W lam hlam i y))) := by
  rw [inverse_quasiR, piTensorF_eq, piTensorE_eq, actK_eq]
  exact piTensorShapovalov_piTensorF_quasiRBar C (fun m => labels W (lam m)) i x y

/-- In the form `⟨x, Θ⁻¹ y⟩_Ш` on `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` the generator `E_i` moves to the second
variable as `q_i⁻¹ K_i⁻¹ F_i`. -/
theorem piTensorShapovalov_piTensorE_inverse (i : I)
    (x y : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) :
    piTensorShapovalov W lam hlam (piTensorE W lam hlam i x)
        (Ring.inverse (quasiR W lam hlam) y) =
      piTensorShapovalov W lam hlam x (Ring.inverse (quasiR W lam hlam)
        (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
          actKInv W lam hlam i (piTensorF W lam hlam i y))) := by
  rw [inverse_quasiR, piTensorF_eq, piTensorE_eq, actKInv_eq]
  exact piTensorShapovalov_piTensorE_quasiRBar C (fun m => labels W (lam m)) i x y

/-- In the form `⟨x, Θ⁻¹ y⟩_Ш` on `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` the element `K_i` moves to the second
variable as `K_i⁻¹`. -/
theorem piTensorShapovalov_actK_inverse (i : I)
    (x y : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) :
    piTensorShapovalov W lam hlam (actK W lam hlam i x) (Ring.inverse (quasiR W lam hlam) y) =
      piTensorShapovalov W lam hlam x
        (Ring.inverse (quasiR W lam hlam) (actKInv W lam hlam i y)) := by
  rw [inverse_quasiR, actK_eq, actKInv_eq]
  exact piTensorShapovalov_map_opK_quasiRBar C (fun m => labels W (lam m)) i x y

/-- In the form `⟨x, Θ⁻¹ y⟩_Ш` tensoring with the highest weight vector of a new last factor is an
isometry. -/
theorem piTensorShapovalov_snocTensor_vector_inverse (lam : Fin (l + 1) → P)
    (hlam : ∀ m, W.IsDominant (lam m))
    (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule W (lam m.castSucc) (hlam m.castSucc)) :
    piTensorShapovalov W lam hlam
        (PiTensorProduct.snocTensor (fun m => IntegrableModule W (lam m) (hlam m)) x
          (IntegrableModule.vector W (lam (Fin.last l)) (hlam (Fin.last l))))
        (Ring.inverse (quasiR W lam hlam)
          (PiTensorProduct.snocTensor (fun m => IntegrableModule W (lam m) (hlam m)) y
            (IntegrableModule.vector W (lam (Fin.last l)) (hlam (Fin.last l))))) =
      piTensorShapovalov W (fun m => lam m.castSucc) (fun m => hlam m.castSucc) x
        (Ring.inverse (quasiR W (fun m => lam m.castSucc) fun m => hlam m.castSucc) y) := by
  have h := piTensorShapovalovFlip_snocTensor C (fun m => labels W (lam m))
    (Carrier.quasiRBar C (fun m => labels W (lam m.castSucc)) y) x (RootForm.vector C _)
    (RootForm.vector C _)
  rw [← quasiRBar_snocTensor_vector C (fun m => labels W (lam m)) y, RootForm.shapovalov_vector,
    mul_one] at h
  rw [inverse_quasiR, inverse_quasiR]
  exact h

/-- A form on `V(λ₁) ⊗ ⋯ ⊗ V(λ_{l+1})`, antilinear in the first variable and linear in the second,
that satisfies `⟨u x, y⟩ = ⟨x, τ(u) y⟩` for `u = K_i`, `E_i`, `F_i` through the coproduct
`F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`, `E_i ⊗ 1 + K_i ⊗ E_i`, and that extends the form `⟨x, Θ⁻¹ y⟩_Ш` of the
first `l` factors along `x ↦ x ⊗ v`, is the form `⟨x, Θ⁻¹ y⟩_Ш`. -/
theorem eq_piTensorShapovalov_inverse_of_hermitian (lam : Fin (l + 1) → P)
    (hlam : ∀ m, W.IsDominant (lam m))
    (B : (⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) →ₛₗ[ratFuncBar]
      (⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) →ₗ[RatFunc ℚ] RatFunc ℚ)
    (hK : ∀ i x y, B (actK W lam hlam i x) y = B x (actKInv W lam hlam i y))
    (hE : ∀ i x y, B (piTensorE W lam hlam i x) y = B x (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
      actKInv W lam hlam i (piTensorF W lam hlam i y)))
    (hF : ∀ i x y, B (piTensorF W lam hlam i x) y = B x (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
      actK W lam hlam i (piTensorE W lam hlam i y)))
    (hv : ∀ x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule W (lam m.castSucc) (hlam m.castSucc),
      B (PiTensorProduct.snocTensor (fun m => IntegrableModule W (lam m) (hlam m)) x
          (IntegrableModule.vector W (lam (Fin.last l)) (hlam (Fin.last l))))
        (PiTensorProduct.snocTensor (fun m => IntegrableModule W (lam m) (hlam m)) y
          (IntegrableModule.vector W (lam (Fin.last l)) (hlam (Fin.last l)))) =
      piTensorShapovalov W (fun m => lam m.castSucc) (fun m => hlam m.castSucc) x
        (Ring.inverse (quasiR W (fun m => lam m.castSucc) fun m => hlam m.castSucc) y))
    (x y : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) :
    B x y = piTensorShapovalov W lam hlam x (Ring.inverse (quasiR W lam hlam) y) := by
  simp only [piTensorE_eq, piTensorF_eq, actK_eq, actKInv_eq] at hK hE hF
  simp only [inverse_quasiR] at hv
  rw [inverse_quasiR]
  exact LinearMap.congr_fun₂ (eq_twistedShapovalov_of_adjoint C (fun m => labels W (lam m)) B.flip
    (fun i x y => hK i y x) (fun i x y => hE i y x) (fun i x y => hF i y x)
    fun x y => hv y x) y x

end Supplements.TwistedShapovalov
