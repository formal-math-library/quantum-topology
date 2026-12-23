/-
The tensor product `V(n) ⊗ V(m)` as a module over the generic quantum group, through Kashiwara's
coproduct.
-/
import Canon.Lemmas.QuantumGroup.ComulMinus
import Canon.Lemmas.Crystal.Loop.TensorLattice
import Canon.Lemmas.Crystal.IntegrableUq
import Canon.Lemmas.QuantumGroup.IntegrableRep
import Canon.QuantumGroup.IntegralForm

/-!
# `V(n) ⊗ V(m)` with Kashiwara's coproduct

`Tilting.TensorMinus C n m` is the tensor product `V(n) ⊗ V(m)` of two integrable highest weight
modules as a module over the generic quantum group of the root lattice datum, through Kashiwara's
coproduct `Δ₋ E_i = E_i ⊗ K_i⁻¹ + 1 ⊗ E_i`, `Δ₋ F_i = F_i ⊗ 1 + K_i ⊗ F_i`,
`Δ₋ K_μ = K_μ ⊗ K_μ` (`QuantumGroup.Uq.comulMinus`).  The generators act by the operators
`tensorE`, `tensorF`, `tensorK` of `Canon.Lemmas.Crystal.Loop.TensorModule`, so that Kashiwara's
operators of the module are the operators `tensorKashiwaraF` for which the tensor product rule
is proved.

## Main definitions

* `Tilting.TensorMinus C n m`: the module.
* `Tilting.TensorMinus.mk C n m`: the identification of the tensor product of vector spaces
  with it.
* `Tilting.TensorMinus.rep C n m`: the representation.

## Main results

* `Tilting.TensorMinus.E_smul_mk`, `F_smul_mk`, `K_smul_mk_tmul`: the action of the generators.
* `Tilting.TensorMinus.kashiwaraF_mk`: Kashiwara's operator `f̃_i` of the module.
* `Tilting.TensorMinus.finiteDimensional`: finite dimension for a Cartan datum of finite type.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped TensorProduct

variable {I : Type*} (C : CartanDatum I) (n m : I → ℕ)

/-- The representation of the generic quantum group of the root lattice datum on the tensor
product `V(n) ⊗ V(m)` through Kashiwara's coproduct `Δ₋`. -/
noncomputable def tensorMinusRep :
    Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) →ₐ[RatFunc ℚ]
      Module.End (RatFunc ℚ)
        (IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :=
  Uq.tensorRepMinus (Carrier.uqRep C n) (Carrier.uqRep C m)

/-- Through Kashiwara's coproduct `E_i` acts on `V(n) ⊗ V(m)` by the operator
`E_i ⊗ K_i⁻¹ + 1 ⊗ E_i`. -/
theorem tensorMinusRep_E (i : I) :
    tensorMinusRep C n m (Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) =
      tensorE C n m i := by
  rw [tensorMinusRep, Uq.tensorRepMinus_E]
  refine TensorProduct.ext' fun x y => ?_
  rw [LinearMap.add_apply, Module.End.mul_apply, Uq.legR_apply_tmul, Uq.legL_apply_tmul,
    Uq.legR_apply_tmul, tensorE_tmul]
  unfold Carrier.uqRep
  rw [IntegrableModule.rep_E, IntegrableModule.rep_E, IntegrableModule.rep_K,
    opTorus_neg_root C m (RootDatum.rootLattice C) (rootWeight_root C m)]

/-- Through Kashiwara's coproduct `F_i` acts on `V(n) ⊗ V(m)` by the operator
`F_i ⊗ 1 + K_i ⊗ F_i`. -/
theorem tensorMinusRep_F (i : I) :
    tensorMinusRep C n m (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) =
      tensorF C n m i := by
  rw [tensorMinusRep, Uq.tensorRepMinus_F]
  refine TensorProduct.ext' fun x y => ?_
  rw [LinearMap.add_apply, Module.End.mul_apply, Uq.legR_apply_tmul, Uq.legL_apply_tmul,
    Uq.legL_apply_tmul, tensorF_tmul]
  unfold Carrier.uqRep
  rw [IntegrableModule.rep_F, IntegrableModule.rep_F, IntegrableModule.rep_K,
    opTorus_root C n (RootDatum.rootLattice C) (rootWeight_root C n)]

/-- Through Kashiwara's coproduct `K_i = K_(α_i)` acts on `V(n) ⊗ V(m)` by the operator
`K_i ⊗ K_i`. -/
theorem tensorMinusRep_K_root (i : I) :
    tensorMinusRep C n m (Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
      ((RootDatum.rootLattice C).root i)) = tensorK C n m i := by
  rw [tensorMinusRep, Uq.tensorRepMinus_K]
  refine TensorProduct.ext' fun x y => ?_
  rw [Module.End.mul_apply, Uq.legR_apply_tmul, Uq.legL_apply_tmul, tensorK_tmul]
  unfold Carrier.uqRep
  rw [IntegrableModule.rep_K_root, IntegrableModule.rep_K_root]

end IntegrableModule.RootForm

end QuantumGroup

namespace Tilting

open QuantumGroup IntegrableModule IntegrableModule.RootForm
open scoped TensorProduct

variable {I : Type*} (C : CartanDatum I) (n m : I → ℕ)

/-- `V(n) ⊗ V(m)` with the action of the generic quantum group through Kashiwara's
coproduct `Δ₋`. -/
def TensorMinus : Type _ :=
  IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m

namespace TensorMinus

noncomputable instance : AddCommGroup (TensorMinus C n m) := by
  delta TensorMinus; infer_instance

noncomputable instance : Module (RatFunc ℚ) (TensorMinus C n m) := by
  delta TensorMinus; infer_instance

/-- The action through `Δ₋`. -/
noncomputable instance instModuleUq :
    Module (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) (TensorMinus C n m) :=
  Module.compHom (IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m)
    (tensorMinusRep C n m).toRingHom

instance : IsScalarTower (RatFunc ℚ)
    (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) (TensorMinus C n m) :=
  isScalarTower_compHom (tensorMinusRep C n m)

/-- The tensor product of vector spaces, identified with `TensorMinus`. -/
noncomputable def mk : (IntegrableModule.RootForm C n ⊗[RatFunc ℚ]
    IntegrableModule.RootForm C m) ≃ₗ[RatFunc ℚ] TensorMinus C n m :=
  LinearEquiv.refl _ _

/-- The scalar multiplication by an element of the quantum group is its operator through
Kashiwara's coproduct. -/
theorem smul_mk (u : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
    (t : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    u • mk C n m t = mk C n m (tensorMinusRep C n m u t) :=
  rfl

/-- `E_i` acts as `E_i ⊗ K_i⁻¹ + 1 ⊗ E_i`. -/
theorem E_smul_mk (i : I) (t : IntegrableModule.RootForm C n ⊗[RatFunc ℚ]
    IntegrableModule.RootForm C m) :
    Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i • mk C n m t =
      mk C n m (tensorE C n m i t) := by
  rw [smul_mk, tensorMinusRep_E]

/-- `F_i` acts as `F_i ⊗ 1 + K_i ⊗ F_i`. -/
theorem F_smul_mk (i : I) (t : IntegrableModule.RootForm C n ⊗[RatFunc ℚ]
    IntegrableModule.RootForm C m) :
    Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i • mk C n m t =
      mk C n m (tensorF C n m i t) := by
  rw [smul_mk, tensorMinusRep_F]

/-- `K_μ` acts as `K_μ ⊗ K_μ`. -/
theorem K_smul_mk_tmul (μ : I →₀ ℤ) (x : IntegrableModule.RootForm C n)
    (y : IntegrableModule.RootForm C m) :
    Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) μ • mk C n m (x ⊗ₜ y) =
      mk C n m ((Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) μ • x) ⊗ₜ
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) μ • y)) := by
  rw [smul_mk, tensorMinusRep, Uq.tensorRepMinus_K]
  rfl

/-- In the module `V(n) ⊗ V(m)` the generator `E_i` acts by the operator `tensorE C n m i`. -/
theorem toEnd_E (i : I) :
    Uq.toEnd (genericParameter ℚ) (RootDatum.rootLattice C) (TensorMinus C n m)
      (Uq.E _ _ (RootDatum.rootLattice C) i) = tensorE C n m i :=
  LinearMap.ext fun t => E_smul_mk C n m i t

/-- In the module `V(n) ⊗ V(m)` the generator `F_i` acts by the operator `tensorF C n m i`. -/
theorem toEnd_F (i : I) :
    Uq.toEnd (genericParameter ℚ) (RootDatum.rootLattice C) (TensorMinus C n m)
      (Uq.F _ _ (RootDatum.rootLattice C) i) = tensorF C n m i :=
  LinearMap.ext fun t => F_smul_mk C n m i t

/-- In the module `V(n) ⊗ V(m)` the generator `K_i` of the simple root `α_i` acts by the operator
`tensorK C n m i`. -/
theorem toEnd_K_root (i : I) :
    Uq.toEnd (genericParameter ℚ) (RootDatum.rootLattice C) (TensorMinus C n m)
      (Uq.K _ _ (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)) =
        tensorK C n m i :=
  LinearMap.ext fun t => (smul_mk C n m _ t).trans (by rw [tensorMinusRep_K_root]; rfl)

/-- Kashiwara's operator `f̃_i` of the module is the operator `tensorKashiwaraF` of the
library. -/
theorem kashiwaraF_mk (i : I) (t : IntegrableModule.RootForm C n ⊗[RatFunc ℚ]
    IntegrableModule.RootForm C m) :
    Uq.kashiwaraF (genericParameter ℚ) (RootDatum.rootLattice C) (TensorMinus C n m) i
        (mk C n m t) = mk C n m (tensorKashiwaraF C n m i t) := by
  have h : Uq.kashiwaraF (genericParameter ℚ) (RootDatum.rootLattice C) (TensorMinus C n m) i =
      tensorKashiwaraF C n m i := by
    unfold tensorKashiwaraF
    rw [← toEnd_E C n m i, ← toEnd_F C n m i, ← toEnd_K_root C n m i]
    rfl
  exact LinearMap.congr_fun h t

/-- For a Cartan datum of finite type the module is finite-dimensional. -/
theorem finiteDimensional [Fintype I] (hC : C.IsFiniteType) :
    FiniteDimensional (RatFunc ℚ) (TensorMinus C n m) := by
  have := IntegrableModule.finiteDimensional C n hC
  have := IntegrableModule.finiteDimensional C m hC
  delta TensorMinus
  infer_instance

end TensorMinus

end Tilting
