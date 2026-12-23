import Canon.Lemmas.RingTheory.ModuleOrder

/-!
# The order of the cokernel of an endomorphism of a free module

Let `E` be an endomorphism of a free module `A` of finite rank over a commutative ring `R`.  The
matrix of `E` in a basis of `A` is a square presentation matrix of the cokernel `A / E(A)`, so
its determinant is an order of the cokernel.
-/

namespace Module

variable {R : Type*} [CommRing R] {A : Type*} [AddCommGroup A] [Module R A]

/-- The cokernel of an endomorphism `E` of a free module of rank `n` is presented by the matrix
`P` of `E` in a basis, the basis being given as an isomorphism `e` of the module with `Rⁿ`. -/
theorem isPresentationMatrix_quotient_range {n : ℕ} (E : A →ₗ[R] A) (e : A ≃ₗ[R] (Fin n → R))
    (P : Matrix (Fin n) (Fin n) R) (h : ∀ a, e (E a) = P.mulVec (e a)) :
    IsPresentationMatrix R (A ⧸ LinearMap.range E) P := by
  refine ⟨(LinearMap.range E).mkQ ∘ₗ e.symm.toLinearMap, ?_, ?_⟩
  · intro y
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ y
    exact ⟨e a, by simp⟩
  · ext v
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, LinearMap.mem_range, LinearMap.mem_range]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨e a, ?_⟩
      rw [Matrix.mulVecLin_apply, ← h, ha]
      simp
    · rintro ⟨w, rfl⟩
      refine ⟨e.symm w, ?_⟩
      apply e.injective
      rw [h]
      simp

/-- The determinant of the matrix of an endomorphism `E` of a free module of finite rank is an
order of the cokernel of `E`. -/
theorem isOrder_det_quotient_range {n : ℕ} (E : A →ₗ[R] A) (e : A ≃ₗ[R] (Fin n → R))
    (P : Matrix (Fin n) (Fin n) R) (h : ∀ a, e (E a) = P.mulVec (e a)) :
    IsOrderB R (A ⧸ LinearMap.range E) P.det :=
  isOrder_det_of_isPresentationMatrix P (isPresentationMatrix_quotient_range E e P h)

end Module
