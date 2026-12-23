import Canon.Lemmas.RootSystem.SlTwoReal
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Structural homomorphisms of the torus part for `SL₂`

For the root datum of `SL₂` (weights `ℤ`, coweights `ℤ`, positive root `α = 2`):

* `RootDatumSl2.cartanHom k a` is the algebra homomorphism from the symmetric algebra of
  `k ⊗ ℤ` to a field `F` over `k` that sends `1 ⊗ 1` (the element `H_α`) to `a`;
* `RootDatumSl2.torusHom k a` is the algebra homomorphism from the group algebra of the root
  lattice to `F` that sends the basis element at `x` to `a ^ x`, so the one at `α` (the element
  `K_α`) to `a ^ 2`.

`RootDatumSl2.zetaEleven` is the primitive fifth root of unity `3` of `ZMod 11`.
-/

noncomputable section

open scoped TensorProduct

namespace RootDatumSl2

open RootPairing

/-- The pairings of the positive roots of `sl2` with the coroot of `u` add up to `2 u`. -/
theorem sl2Base_sum_pairing_isPos {d : DecidablePred sl2Base.IsPos} (u : ℤˣ) :
    ∑ v ∈ @Finset.filter ℤˣ sl2Base.IsPos d Finset.univ, sl2.pairing v u = 2 * u := by
  have h : @Finset.filter ℤˣ sl2Base.IsPos d Finset.univ = {1} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sl2Base_isPos_iff,
      Finset.mem_singleton]
  rw [h, Finset.sum_singleton, sl2_pairing, Units.val_one, mul_one]

variable (k : Type*) {F : Type*} [Field k] [Field F] [Algebra k F]

/-- The `k`-linear form on `k ⊗ ℤ` with value `a` at `1 ⊗ 1`. -/
def cartanForm (a : F) : k ⊗[ℤ] ℤ →ₗ[k] F :=
  (LinearMap.toSpanSingleton k F a).comp (TensorProduct.AlgebraTensorModule.rid ℤ k k).toLinearMap

/-- The value of `cartanForm` at `1 ⊗ n`. -/
theorem cartanForm_one_tmul (a : F) (n : ℤ) : cartanForm k a (1 ⊗ₜ[ℤ] n) = (n : F) * a := by
  simp only [cartanForm, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    TensorProduct.AlgebraTensorModule.rid_tmul, LinearMap.toSpanSingleton_apply, mul_one,
    Algebra.smul_def, eq_intCast, map_intCast]

/-- The algebra homomorphism from the symmetric algebra of `k ⊗ ℤ` to `F` with value `a` at
`1 ⊗ 1`. -/
def cartanHom (a : F) : SymmetricAlgebra k (k ⊗[ℤ] ℤ) →ₐ[k] F :=
  SymmetricAlgebra.lift (cartanForm k a)

/-- `cartanHom k a` sends `1 ⊗ n` to `n a`. -/
theorem cartanHom_ι_tmul (a : F) (n : ℤ) :
    cartanHom k a (SymmetricAlgebra.ι k (k ⊗[ℤ] ℤ) (1 ⊗ₜ[ℤ] n)) = (n : F) * a := by
  rw [cartanHom, SymmetricAlgebra.lift_ι_apply, cartanForm_one_tmul]

/-- `cartanHom k a` sends `1 ⊗ u^∨` to `u a`. -/
theorem cartanHom_ι_coroot (a : F) (u : ℤˣ) :
    cartanHom k a (SymmetricAlgebra.ι k (k ⊗[ℤ] ℤ) (1 ⊗ₜ[ℤ] sl2.coroot u)) = (u : ℤ) * a := by
  rw [cartanHom_ι_tmul]
  simp only [sl2, unitsScale_apply, one_mul]

/-- The character `x ↦ a ^ x` of the root lattice of `sl2`. -/
def torusCharacter (a : Fˣ) : Multiplicative (sl2.rootSpan ℤ) →* F :=
  (Units.coeHom F).comp ((zpowersHom Fˣ a).comp
    (AddMonoidHom.toMultiplicative (sl2.rootSpan ℤ).subtype.toAddMonoidHom))

/-- The algebra homomorphism from the group algebra of the root lattice of `sl2` to `F` that
sends the basis element at `x` to `a ^ x`. -/
def torusHom (a : Fˣ) : AddMonoidAlgebra k (sl2.rootSpan ℤ) →ₐ[k] F :=
  AddMonoidAlgebra.lift k F (sl2.rootSpan ℤ) (torusCharacter a)

/-- `torusHom k a` sends the basis element at `x` to `a ^ x`. -/
theorem torusHom_single (a : Fˣ) (x : sl2.rootSpan ℤ) :
    torusHom k a (AddMonoidAlgebra.single x 1) = (a : F) ^ (x : ℤ) := by
  rw [torusHom, AddMonoidAlgebra.lift_single, one_smul]
  simp only [torusCharacter, MonoidHom.coe_comp, Function.comp_apply,
    AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd, LinearMap.toAddMonoidHom_coe,
    Submodule.subtype_apply, zpowersHom_apply, Units.coeHom_apply, Units.val_zpow_eq_zpow_val]

/-- The root of index `u` of `sl2`, as an element of the root lattice, is `2 u`. -/
theorem sl2_rootSpanMem (u : ℤˣ) : ((sl2.rootSpanMem ℤ u : sl2.rootSpan ℤ) : ℤ) = 2 * u := by
  change sl2.root u = 2 * u
  simp only [sl2, unitsScale_apply]

/-- `torusHom k a` sends the basis element at the root `u` to `a ^ (2 u)`. -/
theorem torusHom_single_root (a : Fˣ) (u : ℤˣ) :
    torusHom k a (AddMonoidAlgebra.single (sl2.rootSpanMem ℤ u) 1) = (a : F) ^ (2 * (u : ℤ)) := by
  rw [torusHom_single, sl2_rootSpanMem]

/-- The unit `3` of `ZMod 11`. -/
def zetaEleven : (ZMod 11)ˣ := ⟨3, 4, by decide, by decide⟩

/-- `3` is a primitive fifth root of unity in `ZMod 11`. -/
theorem isPrimitiveRoot_zetaEleven : IsPrimitiveRoot (zetaEleven : ZMod 11) 5 := by
  rw [IsPrimitiveRoot.iff (by norm_num)]
  refine ⟨by decide, fun l hl hl5 => ?_⟩
  interval_cases l <;> decide

end RootDatumSl2
