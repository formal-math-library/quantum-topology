import Canon.Lemmas.Soergel.BlockBimodule.FreeBasis
import Canon.Lemmas.Soergel.Coloured.Complex
import Canon.Lemmas.Soergel.RightFree
import Canon.Lemmas.Soergel.Symmetrizer.Interface

/-!
# Block bimodules of cables are free on the right

For a colouring by intervals `R ⊗_{R^P} R` is free as a right `R`-module on the monomial basis of
`R` over `R^P`.  The blocks of a cable are intervals.

## Main results

* `Soergel.rightFree_blockBimodule`.
* `Soergel.hasIntervalFibres_cableBlock`, `Soergel.rightFree_blockBimodule_cableBlock`.
-/

open TensorProduct MvPolynomial

noncomputable section

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k] [IsDomain k] {n : ℕ} {ι : Type*}

/-- The coordinates of `R ⊗_{R^P} R` in the monomial basis: a finite family of right factors. -/
def blockCoordinates {c : Fin n → ι} (hc : HasIntervalFibres c) :
    MvPolynomial (Fin n) k ⊗[blockInvariants k c] MvPolynomial (Fin n) k ≃ₗ[k]
      (blockExponents c →₀ MvPolynomial (Fin n) k) :=
  (TensorProduct.equivFinsuppOfBasisLeft (blockBasis (k := k) hc)).restrictScalars k

/-- Multiplying the right factor by a variable multiplies every coordinate by it. -/
theorem blockCoordinates_one_tmul_mul {c : Fin n → ι} (hc : HasIntervalFibres c) (q : Fin n)
    (t : MvPolynomial (Fin n) k ⊗[blockInvariants k c] MvPolynomial (Fin n) k)
    (e : blockExponents c) :
    blockCoordinates hc ((1 ⊗ₜ[blockInvariants k c] X q) * t) e =
      X q * blockCoordinates hc t e := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [mul_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  | tmul f g =>
    simp only [blockCoordinates, LinearEquiv.restrictScalars_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      TensorProduct.equivFinsuppOfBasisLeft_apply_tmul, Finsupp.mapRange_apply,
      Subalgebra.smul_def, smul_eq_mul]
    ring
  | add u v hu hv =>
    simp only [mul_add, map_add, Finsupp.add_apply, hu, hv]

omit [IsDomain k] in
/-- A module with coordinates in finitely supported families of polynomials, each coordinate
multiplied by a variable by an operation `mul`, is a module of polynomials with coefficients. -/
theorem exists_polynomialEquiv_of_coordinates {V B : Type} [AddCommGroup V] [Module k V]
    (φ : V ≃ₗ[k] (B →₀ MvPolynomial (Fin n) k)) (mul : Fin n → V → V)
    (h : ∀ q t e, φ (mul q t) e = X q * φ t e) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module k W) (E : V ≃ₗ[k] ((Fin n →₀ ℕ) →₀ W)),
      ∀ q t, E (mul q t) = Finsupp.lmapDomain W k (fun α => α + Finsupp.single q 1) (E t) := by
  let E := φ.trans ((Finsupp.mapRange.linearEquiv
    (AddMonoidAlgebra.coeffLinearEquiv k)).trans ((Finsupp.curryLinearEquiv k).symm.trans
      ((Finsupp.domLCongr (Equiv.prodComm _ _)).trans (Finsupp.curryLinearEquiv k))))
  have hE : ∀ t α e, E t α e = AddMonoidAlgebra.coeffLinearEquiv k (φ t e) α := fun t α e => by
    simp [E]
  refine ⟨B →₀ k, inferInstance, inferInstance, E, fun q t => ?_⟩
  have hinj : Function.Injective (fun α : Fin n →₀ ℕ => α + Finsupp.single q 1) :=
    add_left_injective _
  refine Finsupp.ext fun α => Finsupp.ext fun e => ?_
  rw [hE, h, coeffLinearEquiv_X_mul, Finsupp.lmapDomain_apply]
  by_cases hα : ∃ β, β + Finsupp.single q 1 = α
  · obtain ⟨β, rfl⟩ := hα
    rw [Finsupp.mapDomain_apply hinj, Finsupp.mapDomain_apply hinj, hE]
  · rw [Finsupp.mapDomain_of_notMem_range _ _ (by simpa using hα),
      Finsupp.mapDomain_of_notMem_range _ _ (by simpa using hα), Finsupp.coe_zero, Pi.zero_apply]

/-- **The block bimodule of a colouring by intervals is free on the right.** -/
theorem rightFree_blockBimodule {c : Fin n → ι} (hc : HasIntervalFibres c) :
    (blockBimodule k c).RightFree :=
  exists_polynomialEquiv_of_coordinates (blockCoordinates hc)
    (fun q t => ((1 : MvPolynomial (Fin n) k) ⊗ₜ[blockInvariants k c] X q) * t)
    (blockCoordinates_one_tmul_mul hc)

/-- The blocks of a cable are intervals. -/
theorem hasIntervalFibres_cableBlock {m : ℕ} (s : Fin m → ℕ) {N : ℕ} (hN : ∑ a, s a = N) :
    HasIntervalFibres (Braid.cableBlock s hN) := by
  intro a b e hab hbe hae
  obtain ⟨x, rfl⟩ := (Braid.cableSlot s hN (Equiv.refl _)).surjective a
  obtain ⟨y, rfl⟩ := (Braid.cableSlot s hN (Equiv.refl _)).surjective b
  obtain ⟨z, rfl⟩ := (Braid.cableSlot s hN (Equiv.refl _)).surjective e
  simp only [Braid.cableBlock, Equiv.symm_apply_apply] at hae ⊢
  have h₁ := not_lt.2 hab
  have h₂ := not_lt.2 hbe
  rw [Braid.cableSlot_lt_iff] at h₁ h₂
  simp only [not_or, Equiv.refl_apply, not_lt] at h₁ h₂
  exact le_antisymm (hae ▸ h₂.1) h₁.1

/-- The block bimodule of a cable has a model that is free on the right. -/
theorem rightFree_blockBimodule_cableBlock {m : ℕ} (s : Fin m → ℕ) {N : ℕ}
    (hN : ∑ a, s a = N) :
    (blockBimodule k (Braid.cableBlock s hN)).RightFreeUpToHtpy :=
  (rightFree_blockBimodule (hasIntervalFibres_cableBlock s hN)).upToHtpy

end Soergel
