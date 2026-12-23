import Canon.Lemmas.QuantumGroup.Unrolled
import Mathlib.RingTheory.Bialgebra.Equiv

/-!
# The coproducts of the generators determine the unrolled quantum group

## Main statements

* `QuantumGroup.UnrolledSl2.exists_bialgEquiv`: a Hopf algebra whose algebra is `U_q^H sl(2)` and in
  which the generators have the coproducts of `QuantumGroup.UnrolledSl2.instHopfAlgebra` is this
  Hopf algebra.
-/

open TensorProduct

namespace QuantumGroup.UnrolledSl2

variable {k : Type*} [Field k] {q : kˣ}

/-- The counit is applied to a coproduct factor by factor. -/
theorem mul_map_counit_comul {A : Type*} [Semiring A] [Bialgebra k A] (a : A) :
    LinearMap.mul' k k (TensorProduct.map Coalgebra.counit Coalgebra.counit
      (Coalgebra.comul (R := k) a)) = Coalgebra.counit (R := k) a := by
  rw [← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul,
    LinearMap.lTensor_tmul, LinearMap.mul'_apply, one_mul]

/-- **The Hopf algebra structure of `U_q^H sl(2)` is determined by the coproducts of `E`, `F`, `K`
and `H`**: an algebra isomorphism to a Hopf algebra in which the images of the generators have these
coproducts is an isomorphism of bialgebras, so it also respects the antipodes. -/
theorem exists_bialgEquiv {A : Type*} [Ring A] [HopfAlgebra k A] (φ : UnrolledSl2 k q ≃ₐ[k] A)
    (hE : @Coalgebra.comul k A _ _ _ _ (φ E) = 1 ⊗ₜ φ E + φ E ⊗ₜ φ K)
    (hF : @Coalgebra.comul k A _ _ _ _ (φ F) = φ Kinv ⊗ₜ φ F + φ F ⊗ₜ 1)
    (hK : @Coalgebra.comul k A _ _ _ _ (φ K) = φ K ⊗ₜ φ K)
    (hH : @Coalgebra.comul k A _ _ _ _ (φ H) = φ H ⊗ₜ 1 + 1 ⊗ₜ φ H) :
    ∃ ψ : UnrolledSl2 k q ≃ₐc[k] A, ∀ x, ψ x = φ x := by
  have hK' : φ K * φ Kinv = 1 := by rw [← map_mul, K_mul_Kinv, map_one]
  have hK'' : φ Kinv * φ K = 1 := by rw [← map_mul, Kinv_mul_K, map_one]
  have hΔ : Coalgebra.comul (R := k) (φ Kinv) = φ Kinv ⊗ₜ φ Kinv := by
    refine left_inv_eq_right_inv (a := Coalgebra.comul (R := k) (φ K)) ?_ ?_
    · rw [← Bialgebra.comul_mul, hK'', Bialgebra.comul_one]
    · simp [hK, hK', Algebra.TensorProduct.one_def]
  have h₁ : Coalgebra.counit (R := k) (φ K) * Coalgebra.counit (R := k) (φ Kinv) = 1 := by
    rw [← Bialgebra.counit_mul, hK', Bialgebra.counit_one]
  have eK : Coalgebra.counit (R := k) (φ K) = 1 := by
    have h := mul_map_counit_comul (k := k) (φ K)
    rw [hK, TensorProduct.map_tmul, LinearMap.mul'_apply] at h
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h₁) (h.trans (mul_one _).symm)
  have eK' : Coalgebra.counit (R := k) (φ Kinv) = 1 := by simpa [eK] using h₁
  have eE : Coalgebra.counit (R := k) (φ E) = 0 := by
    simpa [hE, eK] using mul_map_counit_comul (k := k) (φ E)
  have eF : Coalgebra.counit (R := k) (φ F) = 0 := by
    simpa [hF, eK'] using mul_map_counit_comul (k := k) (φ F)
  have eH : Coalgebra.counit (R := k) (φ H) = 0 := by
    simpa [hH] using mul_map_counit_comul (k := k) (φ H)
  exact ⟨.ofAlgEquiv φ (hom_ext (by simp [eE]) (by simp [eF]) (by simp [eK]) (by simp [eK'])
    (by simp [eH])) (hom_ext (by simp [hE]) (by simp [hF]) (by simp [hK]) (by simp [hΔ])
      (by simp [hH])), fun _ => rfl⟩

end QuantumGroup.UnrolledSl2
