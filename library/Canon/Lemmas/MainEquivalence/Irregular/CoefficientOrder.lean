/-
The order of operators with coefficients.
-/
import Canon.Lemmas.MainEquivalence.Frame.CoefficientSymbols

/-!
# The order of operators with coefficients

Let `D` be a ring with a differential frame and `A` a commutative algebra.  The order of operators
with coefficients in `A` is not raised by linear maps of `A`.

## Main results

* `DifferentialFrame.rTensor_mem_orderLT`
-/

open MvPolynomial TensorProduct

namespace DifferentialFrame

variable {k R D : Type*} [Field k] [CommRing R] [Algebra k R] [Ring D] [Algebra k D] {n : ℕ}
  {Φ : DifferentialFrame R D n} {hΦ : ∀ a, Φ.coeff (algebraMap k R a) = algebraMap k D a}
  {A : Type*} [CommRing A] [Algebra k A]

theorem withCoefficients_nf_monomial (α : Fin n →₀ ℕ) (a : A) (r : R) :
    (Φ.withCoefficients hΦ A).nf (monomial α (a ⊗ₜ r)) = a ⊗ₜ Φ.nf (monomial α r) := by
  rw [nf_monomial, nf_monomial]
  have h1 : (Φ.withCoefficients hΦ A).opMonomial α = 1 ⊗ₜ Φ.opMonomial α :=
    (map_monomialHom (Algebra.TensorProduct.includeRight : D →ₐ[k] A ⊗[k] D).toRingHom
      Φ.op Φ.op_commute α).symm
  rw [h1]
  exact (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (by rw [mul_one]; rfl)

/-- A linear map of the coefficients respects the order. -/
theorem rTensor_mem_orderLT (f : A →ₗ[k] A) {j : ℕ} {P : A ⊗[k] D}
    (hP : P ∈ (Φ.withCoefficients hΦ A).orderLT j) :
    f.rTensor D P ∈ (Φ.withCoefficients hΦ A).orderLT j := by
  obtain ⟨s, hs, rfl⟩ := hP
  refine polyLT_induction (P := fun s => f.rTensor D ((Φ.withCoefficients hΦ A).nf s) ∈
    (Φ.withCoefficients hΦ A).orderLT j) ?_ (fun p q hp hq => ?_) (fun α c hα => ?_) hs
  · rw [map_zero, map_zero]
    exact zero_mem _
  · rw [map_add, map_add]
    exact add_mem hp hq
  · induction c with
    | zero =>
      rw [map_zero, map_zero, map_zero]
      exact zero_mem _
    | add x y hx hy =>
      rw [map_add, map_add, map_add]
      exact add_mem hx hy
    | tmul a r =>
      rw [withCoefficients_nf_monomial, LinearMap.rTensor_tmul,
        ← withCoefficients_nf_monomial (hΦ := hΦ)]
      exact nf_mem_orderLT _ (monomial_mem_polyLT _ hα)

end DifferentialFrame
