import Canon.Lemmas.MainEquivalence.Frame.Coefficients

/-!
# Symbols of operators with coefficients

An operator of a differential frame times a coefficient has the symbol of the operator times the
coefficient.

## Main results

* `DifferentialFrame.withCoefficients_nf`: normal forms.
* `DifferentialFrame.symbol_tmul`: symbols.
-/

noncomputable section

open MvPolynomial TensorProduct

namespace DifferentialFrame

variable {k R A D : Type*} [Field k] [CommRing R] [CommRing A] [Ring D] [Algebra k R]
  [Algebra k A] [Algebra k D] {n : ℕ} {Φ : DifferentialFrame R D n}
  (hΦ : ∀ a, Φ.coeff (algebraMap k R a) = algebraMap k D a)

/-- **Normal forms with coefficients.** -/
theorem withCoefficients_nf (a : A) (s : MvPolynomial (Fin n) R) :
    (Φ.withCoefficients hΦ A).nf (C (a ⊗ₜ 1) * MvPolynomial.map
      (Algebra.TensorProduct.includeRight : R →ₐ[k] A ⊗[k] R).toRingHom s) = a ⊗ₜ Φ.nf s := by
  induction s using MvPolynomial.induction_on with
  | C r =>
    rw [map_C, ← C_mul, nf_C, nf_C]
    change Algebra.TensorProduct.map (AlgHom.id k A) (coeffAlgHom hΦ) (a ⊗ₜ 1 * 1 ⊗ₜ r) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Algebra.TensorProduct.map_tmul]
    rfl
  | add p q hp hq => rw [map_add, mul_add, map_add, hp, hq, map_add, tmul_add]
  | mul_X p i hp =>
    rw [map_mul (MvPolynomial.map _) p, map_X, ← mul_assoc, nf_mul_X, hp, nf_mul_X]
    exact (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (by rw [mul_one])

/-- Coefficients do not change the order. -/
theorem tmul_mem_orderLT (a : A) {d : ℕ} {P : D} (hP : P ∈ Φ.orderLT d) :
    a ⊗ₜ P ∈ (Φ.withCoefficients hΦ A).orderLT d := by
  obtain ⟨s, hs, rfl⟩ := hP
  refine (withCoefficients_nf hΦ a s).symm ▸ nf_mem_orderLT _ (mem_polyLT.2 fun α hα => ?_)
  rw [coeff_C_mul, coeff_map] at hα
  exact mem_polyLT.1 hs α fun h => hα (by rw [h, map_zero, mul_zero])

/-- **Symbols with coefficients.** -/
theorem symbol_tmul (a : A) (P : D) (d : ℕ) : (Φ.withCoefficients hΦ A).symbol d (a ⊗ₜ P) =
    C (a ⊗ₜ 1) * MvPolynomial.map
      (Algebra.TensorProduct.includeRight : R →ₐ[k] A ⊗[k] R).toRingHom (Φ.symbol d P) := by
  obtain ⟨s, rfl⟩ := Φ.nf.surjective P
  rw [← withCoefficients_nf hΦ, symbol_apply, symbol_apply, AddEquiv.symm_apply_apply,
    AddEquiv.symm_apply_apply, homogeneousComponent_C_mul]
  congr 1
  ext α
  rw [coeff_homogeneousComponent, coeff_map, coeff_map, coeff_homogeneousComponent]
  split_ifs
  · rfl
  · exact (map_zero _).symm

end DifferentialFrame
