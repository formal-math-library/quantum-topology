/-
The weights of the Weyl module of the highest root in a simply laced datum.
-/
import Canon.Lemmas.RootSystem.HighestRootCharacter
import Canon.Lemmas.Tilting.Character.Weyl
import Canon.Lemmas.Tilting.General.WeylWeights
import Canon.Lemmas.Tilting.Ribbon.WeylLattice

/-!
# The weights of the Weyl module of the highest root

Let `C` be an indecomposable symmetric Cartan datum of finite type, `θ` its highest root, and
`Δ(θ)` the Weyl module of highest weight `θ` of the restricted quantum group at a unit `ζ` of a
field.  The formal character of `Δ(θ)` is the sum of the roots and the rank times the zero
weight (`Tilting.character_weylModule`,
`CartanDatum.weylCharacter_toWeight_highestRoot_of_isSymmetric`).  Reading off coefficients:

* `Tilting.finrank_weightSpace_weylModule_highestRoot`: the multiplicity of a weight `μ` is the
  number of roots with weight `μ`, plus the rank when `μ = 0`.
-/

namespace Tilting

open QuantumGroup

universe u

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  (ζ : kˣ)

/-- In an indecomposable datum of finite type with all symmetrizers `1`: the multiplicity of a
weight `μ` in the Weyl module of the highest root is the number of roots whose weight is `μ`,
plus the rank when `μ` is zero. -/
theorem finrank_weightSpace_weylModule_highestRoot (hC : C.IsFiniteType)
    (hI : C.IsIndecomposable) (hd : C.IsSymmetric) (μ : I → ℤ) :
    (Module.finrank k (RestrictedUq.weightSpace
        (WeylModule.action C k ζ (C.toWeight C.highestRoot)) μ) : ℤ) =
      (∑ β ∈ hC.finite_roots.toFinset, if C.toWeight β = μ then 1 else 0) +
        if (0 : I → ℤ) = μ then (Fintype.card I : ℤ) else 0 := by
  classical
  have hdom : C.IsDominant (C.toWeight C.highestRoot) := fun i =>
    CartanDatum.IsFiniteType.toWeight_nonneg_of_maximal
      (fun i β hβ => C.rootReflection_mem_roots i hβ) (hC.isGreatest_highestRoot hI).maximal i
  have := finite_weylModule C hC ζ hdom
  have hchar : RestrictedUq.character (WeylModule.action C k ζ (C.toWeight C.highestRoot)) =
      (∑ᶠ β ∈ C.roots, AddMonoidAlgebra.single (C.toWeight β) (1 : ℤ)) +
        AddMonoidAlgebra.single 0 (Fintype.card I : ℤ) :=
    (character_weylModule C ζ hC hdom).trans
      (C.weylCharacter_toWeight_highestRoot_of_isSymmetric hC hI hd)
  rw [← RestrictedUq.coeff_character, hchar, finsum_mem_eq_finite_toFinset_sum _ hC.finite_roots,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

end Tilting
