/-
The bar map of `V(n) ⊗ V(m)` with Kashiwara's coproduct.
-/
import Canon.Lemmas.Tilting.Ribbon.TensorMinus
import Canon.Lemmas.Tilting.Ribbon.TensorBar

/-!
# The bar map of `V(n) ⊗ V(m)` as a module over the generic quantum group

Let `TensorMinus C n m` be the tensor product `V(n) ⊗ V(m)` of two integrable highest weight
modules of the generic quantum group, with the action through Kashiwara's coproduct.

* `Tilting.IsTensorBar C n m Ψ`: the properties of a bar map of this module.
* `Tilting.exists_isTensorBar`: the bar map `Ψ = Θ ∘ (c ⊗ c)`, with `c` the bar involutions of the
  factors and `Θ` the quasi-R-matrix whose first leg raises, has these properties
  (`QuantumGroup.IntegrableModule.RootForm.tensorBar`).
-/

namespace Tilting

open QuantumGroup IntegrableModule.RootForm
open scoped TensorProduct

variable {I : Type*} (C : CartanDatum I) (n m : I → ℕ)

/-- The properties of the bar map `Ψ = Θ ∘ (c ⊗ c)` of `V(n) ⊗ V(m)`: it is additive and
semilinear for the bar involution of `ℚ(q)`, commutes with `E_i` and `F_i`, inverts the `K_μ`,
sends `v_n ⊗ y` to `v_n ⊗ c y`, and on `x ⊗ y`, for weight vectors `x` of weight `n - ξ'` and
`y` of weight `m - ξ''`, it is `c x ⊗ c y` plus tensors whose first factor has a higher
weight `n - ξ' + ν` and whose second factor has the weight `m - ξ'' - ν`, `ν ≠ 0`. -/
structure IsTensorBar (Ψ : TensorMinus C n m →+ TensorMinus C n m) : Prop where
  map_smul : ∀ (a : RatFunc ℚ) (t : TensorMinus C n m), Ψ (a • t) = ratFuncBar a • Ψ t
  map_E : ∀ i t, Ψ (Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i • t) =
    Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i • Ψ t
  map_F : ∀ i t, Ψ (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i • t) =
    Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i • Ψ t
  map_K : ∀ μ t, Ψ (Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) μ • t) =
    Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) (-μ) • Ψ t
  map_vector_tmul : ∀ y : IntegrableModule.RootForm C m,
    Ψ (TensorMinus.mk C n m (vector C n ⊗ₜ y)) =
      TensorMinus.mk C n m (vector C n ⊗ₜ IntegrableModule.RootForm.bar C m y)
  map_tmul_sub_mem : ∀ (ξ' ξ'' : I →₀ ℕ) (x : IntegrableModule.RootForm C n)
    (y : IntegrableModule.RootForm C m), x ∈ weightSpace C n ξ' → y ∈ weightSpace C m ξ'' →
    Ψ (TensorMinus.mk C n m (x ⊗ₜ y)) - TensorMinus.mk C n m
        (IntegrableModule.RootForm.bar C n x ⊗ₜ IntegrableModule.RootForm.bar C m y) ∈
      (⨆ ν : {ν : I →₀ ℕ // ν ≠ 0 ∧ ν ≤ ξ'},
        tensorWeightSpace C n m (ξ' - ν.1) (ξ'' + ν.1)).map (TensorMinus.mk C n m).toLinearMap

/-- `K_μ` acts on `V(n) ⊗ V(m)` as `K_μ ⊗ K_μ`. -/
theorem TensorMinus.K_smul_mk (μ : I →₀ ℤ)
    (t : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) μ • TensorMinus.mk C n m t =
      TensorMinus.mk C n m (tensorTorusGen C n m μ t) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, smul_zero]
  | tmul x y => exact TensorMinus.K_smul_mk_tmul C n m μ x y
  | add s t hs ht => rw [map_add, map_add, map_add, smul_add, hs, ht]

/-- The bar map `Ψ = Θ ∘ (c ⊗ c)` of `V(n) ⊗ V(m)`, as an additive map of the module with
Kashiwara's coproduct. -/
noncomputable def tensorMinusBar : TensorMinus C n m →+ TensorMinus C n m :=
  (TensorMinus.mk C n m).toLinearMap.toAddMonoidHom.comp
    ((tensorBar C n m).toAddMonoidHom.comp (TensorMinus.mk C n m).symm.toLinearMap.toAddMonoidHom)

/-- The bar map on the image of a tensor. -/
theorem tensorMinusBar_mk
    (t : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    tensorMinusBar C n m (TensorMinus.mk C n m t) = TensorMinus.mk C n m (tensorBar C n m t) :=
  rfl

/-- (T-C) **The bar map of `V(n) ⊗ V(m)` exists**: `Ψ = Θ ∘ (c ⊗ c)` with the quasi-R-matrix `Θ`
of Kashiwara's coproduct, whose first leg raises. -/
theorem isTensorBar_tensorMinusBar : IsTensorBar C n m (tensorMinusBar C n m) where
  map_smul a t := by
    obtain ⟨t, rfl⟩ := (TensorMinus.mk C n m).surjective t
    rw [← map_smul, tensorMinusBar_mk, tensorMinusBar_mk, map_smulₛₗ, map_smul]
  map_E i t := by
    obtain ⟨t, rfl⟩ := (TensorMinus.mk C n m).surjective t
    rw [TensorMinus.E_smul_mk, tensorMinusBar_mk, tensorMinusBar_mk, tensorBar_tensorE,
      TensorMinus.E_smul_mk]
  map_F i t := by
    obtain ⟨t, rfl⟩ := (TensorMinus.mk C n m).surjective t
    rw [TensorMinus.F_smul_mk, tensorMinusBar_mk, tensorMinusBar_mk, tensorBar_tensorF,
      TensorMinus.F_smul_mk]
  map_K μ t := by
    obtain ⟨t, rfl⟩ := (TensorMinus.mk C n m).surjective t
    rw [TensorMinus.K_smul_mk, tensorMinusBar_mk, tensorMinusBar_mk, tensorBar_tensorTorusGen,
      TensorMinus.K_smul_mk]
  map_vector_tmul y := by
    rw [tensorMinusBar_mk, tensorBar_vector_tmul]
  map_tmul_sub_mem ξ' ξ'' x y hx hy := by
    rw [tensorMinusBar_mk, ← map_sub]
    exact Submodule.mem_map_of_mem (tensorBar_tmul_sub_mem C n m hx hy)

/-- (T-C) The bar map of `V(n) ⊗ V(m)` exists. -/
theorem exists_isTensorBar : ∃ Ψ : TensorMinus C n m →+ TensorMinus C n m, IsTensorBar C n m Ψ :=
  ⟨tensorMinusBar C n m, isTensorBar_tensorMinusBar C n m⟩

end Tilting
