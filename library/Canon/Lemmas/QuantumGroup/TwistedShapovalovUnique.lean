/-
The twisted Shapovalov form as the only Hermitian extension from one factor fewer.
-/
import Canon.Lemmas.QuantumGroup.CanonicalSnoc
import Canon.Lemmas.QuantumGroup.CanonicalTorus
import Canon.Lemmas.QuantumGroup.HermitianUnique
import Canon.Lemmas.QuantumGroup.QuasiRIntertwineRaise
import Canon.Lemmas.QuantumGroup.QuasiRMatrix
import Canon.Lemmas.QuantumGroup.TensorShapovalovAdjoint
import Canon.Lemmas.QuantumGroup.TwistedShapovalov

/-!
# The twisted Shapovalov form is determined by the factors before the last

A sesquilinear form on `V(λ₁) ⊗ ⋯ ⊗ V(λ_{l+1})` in which the generators move between the
variables by `τ`, and which on the tensors ending in the highest weight vector is the twisted
Shapovalov form of the first `l` factors, is the twisted Shapovalov form: the difference of the
two vanishes by `eq_zero_of_hermitian_of_snocTensor_vector`, as the quasi-R-matrix intertwines
the coproduct with its bar conjugate.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I)

/-- The twisted form of `x ⊗ v` and `y ⊗ v` is that of `x` and `y`. -/
private theorem twisted_snocTensor_vector {l : ℕ} (lam : Fin (l + 1) → I → ℕ)
    (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m.castSucc)) :
    Carrier.twistedShapovalov C lam
        (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x
          (vector C (lam (Fin.last l))))
        (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) y
          (vector C (lam (Fin.last l)))) =
      Carrier.twistedShapovalov C (fun m => lam m.castSucc) x y := by
  show Carrier.piTensorShapovalovFlip C lam (Carrier.quasiRBar C lam _) _ = _
  rw [quasiRBar_snocTensor_vector, piTensorShapovalovFlip_snocTensor, shapovalov_vector, mul_one]
  rfl

/-- A sesquilinear form in which the generators move between the variables by `τ`, and which on
tensors ending in the highest weight vector is the twisted Shapovalov form of the factors before
the last, is the twisted Shapovalov form. -/
theorem eq_twistedShapovalov_of_adjoint {l : ℕ} (lam : Fin (l + 1) → I → ℕ)
    (B : (⨂[RatFunc ℚ] m : Fin (l + 1), IntegrableModule.RootForm C (lam m)) →ₗ[RatFunc ℚ]
      (⨂[RatFunc ℚ] m : Fin (l + 1), IntegrableModule.RootForm C (lam m)) →ₛₗ[ratFuncBar] RatFunc ℚ)
    (hK : ∀ i x y, B x (PiTensorProduct.map (fun m => opK C (lam m) i) y) =
      B (PiTensorProduct.map (fun m => opKInv C (lam m) i) x) y)
    (hE : ∀ i x y, B x (Carrier.piTensorE C lam i y) =
      B (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
        PiTensorProduct.map (fun m => opKInv C (lam m) i) (Carrier.piTensorF C lam i x)) y)
    (hF : ∀ i x y, B x (Carrier.piTensorF C lam i y) =
      B (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
        PiTensorProduct.map (fun m => opK C (lam m) i) (Carrier.piTensorE C lam i x)) y)
    (hiso : ∀ x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m.castSucc),
      B (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x
          (vector C (lam (Fin.last l))))
        (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) y
          (vector C (lam (Fin.last l)))) =
      Carrier.twistedShapovalov C (fun m => lam m.castSucc) x y) :
    B = Carrier.twistedShapovalov C lam := by
  rw [← sub_eq_zero]
  refine eq_zero_of_hermitian_of_snocTensor_vector C lam _ (fun i x y => ?_) (fun i x y => ?_)
    (fun i x y => ?_) fun x y => ?_
  · rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply, hK]
    refine congrArg _ ?_
    show Carrier.piTensorShapovalovFlip C lam (Carrier.quasiRBar C lam x) _ =
      Carrier.piTensorShapovalovFlip C lam (Carrier.quasiRBar C lam _) y
    rw [piTensorShapovalovFlip_map_opK, ← Module.End.mul_apply,
      ← (quasiRBar_commute_map_opKInv C lam i).eq]
    rfl
  · rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply, hE]
    refine congrArg _ ?_
    show Carrier.piTensorShapovalovFlip C lam (Carrier.quasiRBar C lam x) _ =
      Carrier.piTensorShapovalovFlip C lam (Carrier.quasiRBar C lam _) y
    have h1 := LinearMap.congr_fun (quasiRBar_commute_map_opKInv C lam i).eq
      (Carrier.piTensorF C lam i x)
    have h2 := LinearMap.congr_fun (quasiRBar_mul_piTensorF C lam i) x
    simp only [Module.End.mul_apply] at h1 h2
    rw [piTensorShapovalovFlip_piTensorE, map_smul (Carrier.quasiRBar C lam), h1, h2]
  · rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply, hF]
    refine congrArg _ ?_
    show Carrier.piTensorShapovalovFlip C lam (Carrier.quasiRBar C lam x) _ =
      Carrier.piTensorShapovalovFlip C lam (Carrier.quasiRBar C lam _) y
    have h1 := LinearMap.congr_fun (quasiRBar_commute_map_opK C lam i).eq
      (Carrier.piTensorE C lam i x)
    have h2 := LinearMap.congr_fun (quasiRBar_mul_piTensorE C lam i) x
    simp only [Module.End.mul_apply] at h1 h2
    rw [piTensorShapovalovFlip_piTensorF, map_smul (Carrier.quasiRBar C lam), h1, h2]
  · rw [LinearMap.sub_apply, LinearMap.sub_apply, hiso]
    exact sub_eq_zero.2 (twisted_snocTensor_vector C lam x y).symm

end IntegrableModule.RootForm

end QuantumGroup
