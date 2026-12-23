/-
Generators, structure maps and R-matrix of the unrolled quantum group of `sl(2)`: two versions.
-/
import Canon.Lemmas.Links3.Proofs.QuantumGroup.UnrolledHopf
import Canon.Published3.UnrolledSl2.CartanOperator
import Canon.Published3.UnrolledSl2.Generator
import Canon.Published3.UnrolledSl2.QuasiRMatrix

/-!
# Generators, structure maps and R-matrix of the unrolled quantum group of `sl(2)`

The restricted unrolled quantum group of `sl(2)` at `q = exp (π i / r)` is the official algebra
`QuantumSl2.Restricted ℂ q r`, and proofs of the library work with
`Canon.UnrolledQuantumGroup.Carrier r`.  One isomorphism of the two algebras, the only one that
matches the generators, takes the structure maps and the sum in the R-matrix of one to those of the
other, and the operators `q ^ (H ⊗ H / 2)` on weight modules agree along it.

## Main results

In the namespace `Published3.Links.UnrolledSl2`:

* `existsUnique_generator`: the generators agree.
* `comulHom_eq`, `counitHom_eq`, `antipodeHom_eq`: the structure maps agree.
* `rMatrixSum_eq`: the sums in the R-matrix agree.
* `qPowHH_eq`: the operators `q ^ (H ⊗ H / 2)` agree.
-/

open QuantumSl2 QuantumSl2.Restricted
open Published3.UnrolledSl2
open scoped TensorProduct

namespace Published3.Links.UnrolledSl2

variable (r : ℕ)

/-- **The generators agree**: there is exactly one isomorphism of algebras from the official
restricted unrolled quantum group to `Canon.UnrolledQuantumGroup.Carrier r` that takes each of the
official generators `E`, `F`, `K`, `K⁻¹`, `H` to the generator of the same name. -/
theorem existsUnique_generator :
    ∃! φ : Restricted ℂ (qRootUnit r) r ≃ₐ[ℂ] Canon.UnrolledQuantumGroup.Carrier r,
      φ (generator r .E) = Canon.UnrolledQuantumGroup.E ∧
      φ (generator r .F) = Canon.UnrolledQuantumGroup.F ∧
      φ (generator r .K) = Canon.UnrolledQuantumGroup.K ∧
      φ (generator r .Kinv) = Canon.UnrolledQuantumGroup.Kinv ∧
      φ (generator r .H) = Canon.UnrolledQuantumGroup.H := by
  refine ⟨unrolledEquiv r, ⟨unrolledEquiv_E, unrolledEquiv_F, unrolledEquiv_K, unrolledEquiv_Kinv,
    unrolledEquiv_H⟩, fun φ hφ => ?_⟩
  exact AlgEquiv.coe_toAlgHom_injective ((existsUnique_unrolledEquiv r).unique hφ
    ⟨unrolledEquiv_E, unrolledEquiv_F, unrolledEquiv_K, unrolledEquiv_Kinv, unrolledEquiv_H⟩)

/-- **The sums in the R-matrix agree**: the isomorphism that matches the generators takes the
official quasi-R-matrix to `Canon.UnrolledQuantumGroup.rMatrixSum r`. -/
theorem rMatrixSum_eq :
    Canon.UnrolledQuantumGroup.rMatrixSum r =
      Algebra.TensorProduct.map (unrolledEquiv r).toAlgHom (unrolledEquiv r).toAlgHom
        (quasiRMatrix r) := by
  simp only [Canon.UnrolledQuantumGroup.rMatrixSum, quasiRMatrix, map_sum, map_smul]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h : ∏ j ∈ Finset.Icc 1 n, qBracket r (j : ℂ) =
      ∏ j ∈ Finset.range n, Canon.qBracket r (j + 1 : ℕ) := by
    rw [Finset.range_eq_Ico, Finset.prod_Ico_add' (fun j : ℕ => Canon.qBracket r j) 0 n 1]
    rfl
  rw [h, Algebra.TensorProduct.map_tmul, map_pow, map_pow]
  exact congrArg₂ (fun x y => Canon.UnrolledQuantumGroup.rMatrixCoeff r n • ((x ^ n) ⊗ₜ[ℂ] (y ^ n)))
    unrolledEquiv_E.symm unrolledEquiv_F.symm

variable [r.AtLeastTwo]

/-- **The comultiplications agree**: the isomorphism that matches the generators takes the
comultiplication of the official Hopf structure to `Canon.UnrolledQuantumGroup.comulHom r`. -/
theorem comulHom_eq (a : Restricted ℂ (qRootUnit r) r) :
    Canon.UnrolledQuantumGroup.comulHom r (unrolledEquiv r a) =
      Algebra.TensorProduct.map (unrolledEquiv r).toAlgHom (unrolledEquiv r).toAlgHom
        ((hopfStructureExpPi r Nat.AtLeastTwo.prop).comul a) :=
  (unrolledEquiv_hopf a).1

/-- **The counits agree**: the isomorphism that matches the generators takes the counit of the
official Hopf structure to `Canon.UnrolledQuantumGroup.counitHom r`. -/
theorem counitHom_eq (a : Restricted ℂ (qRootUnit r) r) :
    Canon.UnrolledQuantumGroup.counitHom r (unrolledEquiv r a) =
      (hopfStructureExpPi r Nat.AtLeastTwo.prop).counit a :=
  (unrolledEquiv_hopf a).2.1

/-- **The antipodes agree**: the isomorphism that matches the generators takes the antipode of the
official Hopf structure to `Canon.UnrolledQuantumGroup.antipodeHom r`, both read as maps to the
opposite algebra. -/
theorem antipodeHom_eq (a : Restricted ℂ (qRootUnit r) r) :
    Canon.UnrolledQuantumGroup.antipodeHom r (unrolledEquiv r a) =
      (unrolledEquiv r).op ((hopfStructureExpPi r Nat.AtLeastTwo.prop).antipode a) :=
  unrolledEquiv_antipode a

/-- **The operators `q ^ (H ⊗ H / 2)` agree**: on the tensor product of two weight modules,
`Canon.UnrolledQuantumGroup.qPowHH` is the official operator of the corresponding official weight
modules. -/
theorem qPowHH_eq (M N : WeightModule.{0} r) :
    Canon.UnrolledQuantumGroup.qPowHH (weightModuleEquiv r M).obj (weightModuleEquiv r N).obj =
      cartanOperator M N :=
  qPowHH_eq_qHH M N

end Published3.Links.UnrolledSl2
