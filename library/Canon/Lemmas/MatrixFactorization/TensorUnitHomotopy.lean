import Canon.Lemmas.MatrixFactorization.TensorUnit

/-!
# Homotopies and the tensor product with a second factorization

Two facts used to extend the maps of a crossing to a larger graph. A homotopy between an
endomorphism `c` of the module of a graded factorization `M` and the multiplication by a
polynomial gives one for `c ⊗ id` on `M ⊗ N`. A homotopy between `f ⊗ id` and `g ⊗ id` on the
tensor product with the unit factorization gives one between `f` and `g`.

## Main results

* `MatrixFactorization.GradedFactorization.exists_map_sub_smul_eq`: the homotopy `h ⊗ id`.
* `MatrixFactorization.GradedFactorization.Homotopic.of_tensorMap_tensorUnit`: homomorphisms
  are homotopic when their tensor products with the identity of the unit are.
-/

open CategoryTheory TensorProduct

namespace MatrixFactorization

namespace GradedFactorization

variable {ι : Type} {n : ℕ} {w₁ w₂ : MvPolynomial ι ℚ}

/-- If `c - r = h d + d h` on the module of `M`, for a polynomial `r` and a map `h` that reverses
parity and has degree `k`, then `c ⊗ id - r = (h ⊗ id) d + d (h ⊗ id)` on the module of `M ⊗ N`,
and `h ⊗ id` reverses parity and has degree `k`. -/
theorem exists_map_sub_smul_eq {M : GradedFactorization ι n w₁} (N : GradedFactorization ι n w₂)
    {c h : M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier} {r : MvPolynomial ι ℚ} {k : ℤ}
    (hh : IsGradedMap M.basis M.parity M.deg M.basis M.parity M.deg h 1 k)
    (e : c - r • LinearMap.id = h ∘ₗ M.d + M.d ∘ₗ h) :
    ∃ H : (M.tensor N).carrier →ₗ[MvPolynomial ι ℚ] (M.tensor N).carrier,
      IsGradedMap (M.tensor N).basis (M.tensor N).parity (M.tensor N).deg (M.tensor N).basis
          (M.tensor N).parity (M.tensor N).deg H 1 k
        ∧ (TensorProduct.map c LinearMap.id : (M.tensor N).carrier
              →ₗ[MvPolynomial ι ℚ] (M.tensor N).carrier) - r • LinearMap.id
          = H ∘ₗ (M.tensor N).d + (M.tensor N).d ∘ₗ H := by
  refine ⟨TensorProduct.map h LinearMap.id, ?_, ?_⟩
  · have := IsGradedMap.tensorMap hh (IsGradedMap.id (b := N.basis) (pb := N.parity)
      (db := N.deg))
    simp only [add_zero] at this
    exact this
  · apply TensorProduct.ext'
    intro x y
    have hx : c x - r • x = h (M.d x) + M.d (h x) := LinearMap.congr_fun e x
    show TensorProduct.map c LinearMap.id (x ⊗ₜ[MvPolynomial ι ℚ] y)
        - r • (x ⊗ₜ[MvPolynomial ι ℚ] y)
      = TensorProduct.map h LinearMap.id ((TensorProduct.map M.d LinearMap.id
          + TensorProduct.map M.sign N.d :
            M.carrier ⊗[MvPolynomial ι ℚ] N.carrier →ₗ[MvPolynomial ι ℚ] _)
              (x ⊗ₜ[MvPolynomial ι ℚ] y))
        + (TensorProduct.map M.d LinearMap.id + TensorProduct.map M.sign N.d :
            M.carrier ⊗[MvPolynomial ι ℚ] N.carrier →ₗ[MvPolynomial ι ℚ] _)
          (TensorProduct.map h LinearMap.id (x ⊗ₜ[MvPolynomial ι ℚ] y))
    simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_coe, id_eq, map_add]
    rw [sign_comp_of_odd hh, TensorProduct.neg_tmul, TensorProduct.smul_tmul',
      ← TensorProduct.sub_tmul, hx, TensorProduct.add_tmul]
    abel

/-- Two homomorphisms are homotopic when their tensor products with the identity of the unit
factorization are. -/
theorem Homotopic.of_tensorMap_tensorUnit {M M' : GradedFactorization ι n w₁} {f g : M ⟶ M'}
    (h : Homotopic (tensorMap f (𝟙 (tensorUnit ι n))) (tensorMap g (𝟙 (tensorUnit ι n)))) :
    Homotopic f g := by
  have h1 : Homotopic ((ofEqFunctor (add_zero w₁)).map (tensorMap f (𝟙 (tensorUnit ι n))))
      ((ofEqFunctor (add_zero w₁)).map (tensorMap g (𝟙 (tensorUnit ι n)))) := h
  have h2 := (h1.comp_right (tensorRightUnitor M' (add_zero w₁) rfl).hom).comp_left
    (tensorRightUnitor M (add_zero w₁) rfl).inv
  rw [tensorRightUnitor_hom_naturality, tensorRightUnitor_hom_naturality,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc] at h2
  exact h2

end GradedFactorization

end MatrixFactorization
