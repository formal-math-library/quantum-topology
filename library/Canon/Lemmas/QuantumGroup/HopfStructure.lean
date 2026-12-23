/-
The coproducts of the generators determine the Hopf algebra structure of the quantum group.
-/
import Canon.Lemmas.Hopf.BialgHomAntipode
import Canon.Lemmas.QuantumGroup.HopfAlgebra

/-!
# Maps of Hopf algebras out of `U_q(𝔤)`

An algebra map from `U_q(𝔤)` to a Hopf algebra respects the coproduct, the counit and the
antipode as soon as the images of the generators have the coproducts of the generators
(`QuantumGroup.Uq.hopfAlgebra_map_iff`).  For the identity map to `U_q(𝔤)` with a second Hopf
algebra structure this says that the coproducts of the generators determine the structure.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- An algebra map `f` from `U_q(𝔤)` to a Hopf algebra is a map of Hopf algebras, for the
structure `Uq.hopfAlgebra`, exactly if the elements `f K_μ`, `f E_i` and `f F_i` have the
coproducts `K ⊗ K`, `E ⊗ K + 1 ⊗ E` and `F ⊗ 1 + K⁻¹ ⊗ F`.  Nothing is asked of their counits
and antipodes. -/
theorem hopfAlgebra_map_iff {A : Type*} [Ring A] [HopfAlgebra k A] (f : Uq k q R →ₐ[k] A) :
    ((∀ x, Coalgebra.comul (f x) = TensorProduct.map f.toLinearMap f.toLinearMap
          ((hopfAlgebra k q R).comul x)) ∧
        (∀ x, Coalgebra.counit (f x) = (hopfAlgebra k q R).counit x) ∧
        ∀ x, HopfAlgebra.antipode k (f x) = f ((hopfAlgebra k q R).antipode x)) ↔
      (∀ μ, Coalgebra.comul (f (K k q R μ)) = f (K k q R μ) ⊗ₜ[k] f (K k q R μ)) ∧
        ∀ i, Coalgebra.comul (f (E k q R i)) =
            f (E k q R i) ⊗ₜ[k] f (K k q R (R.root i)) + 1 ⊗ₜ[k] f (E k q R i) ∧
          Coalgebra.comul (f (F k q R i)) =
            f (F k q R i) ⊗ₜ[k] 1 + f (K k q R (-R.root i)) ⊗ₜ[k] f (F k q R i) := by
  have hc (x : Uq k q R) : (hopfAlgebra k q R).comul x = comul k q R x := rfl
  constructor
  · rintro ⟨h, -, -⟩
    refine ⟨fun μ => ?_, fun i => ⟨?_, ?_⟩⟩ <;> rw [h, hc] <;> simp
  rintro ⟨hK, hEF⟩
  have eK (μ : Λ) : Coalgebra.counit (R := k) (f (K k q R μ)) = 1 := by
    have h := congrArg (TensorProduct.lid k A) (congrArg (Coalgebra.counit.rTensor A) (hK μ))
    rw [Coalgebra.rTensor_counit_comul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
      TensorProduct.lid_tmul, one_smul] at h
    have h' := congrArg (· * f (K k q R (-μ))) h
    simp only [smul_mul_assoc, ← map_mul, K_mul_K, add_neg_cancel, K_zero, map_one] at h'
    have h'' := congrArg (Coalgebra.counit (R := k)) h'
    simpa using h''.symm
  have eE (i : I) : Coalgebra.counit (R := k) (f (E k q R i)) = 0 := by
    have h := congrArg (TensorProduct.lid k A) (congrArg (Coalgebra.counit.rTensor A) (hEF i).1)
    simp only [Coalgebra.rTensor_counit_comul, map_add, LinearMap.rTensor_tmul,
      TensorProduct.lid_tmul, one_smul, Bialgebra.counit_one] at h
    have h' := congrArg (Coalgebra.counit (R := k)) (left_eq_add.mp (h.trans (add_comm _ _)))
    simpa [eK] using h'
  have eF (i : I) : Coalgebra.counit (R := k) (f (F k q R i)) = 0 := by
    have h := congrArg (TensorProduct.lid k A) (congrArg (Coalgebra.counit.rTensor A) (hEF i).2)
    simp only [Coalgebra.rTensor_counit_comul, map_add, LinearMap.rTensor_tmul,
      TensorProduct.lid_tmul, one_smul, eK] at h
    have h' := congrArg (Coalgebra.counit (R := k)) (left_eq_add.mp (h.trans (add_comm _ _)))
    simpa using h'
  have h₁ : (Bialgebra.counitAlgHom k A).comp f = Bialgebra.counitAlgHom k (Uq k q R) := by
    apply hom_ext <;> intro j <;> simp [eK, eE, eF, counit_apply]
  have h₂ : (Algebra.TensorProduct.map f f).comp (Bialgebra.comulAlgHom k (Uq k q R)) =
      (Bialgebra.comulAlgHom k A).comp f := by
    apply hom_ext <;> intro j <;> simp [hK, hEF, comul_apply]
  exact ⟨fun x => (DFunLike.congr_fun h₂ x).symm, fun x => DFunLike.congr_fun h₁ x,
    fun x => (Hopf.bialgHom_antipode (BialgHom.ofAlgHom f h₁ h₂) x).symm⟩

end Uq

end QuantumGroup
