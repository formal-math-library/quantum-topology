/-
The tensor product of the bar involutions of two integrable highest weight modules carries
Kashiwara's coproduct to the coproduct of the Hopf algebra structure.
-/
import Canon.Lemmas.Tilting.Ribbon.GlobalFamily
import Canon.Lemmas.Tilting.Ribbon.TensorBar
import Canon.Lemmas.Tilting.TensorFiltration
import Canon.Lemmas.Crystal.StringSemilinear
import Canon.Lemmas.Crystal.Loop.TensorLattice
import Canon.Lemmas.QuantumGroup.HopfAlgebra
import Canon.Lemmas.QuantumGroup.AntipodeSquare
import Canon.QuantumGroup.IntegralForm

/-!
# The map `c ⊗ c` from Kashiwara's tensor product to the Hopf tensor product

Let `c` be the bar involutions of the integrable highest weight modules `V(n)`, `V(m)` of the
generic quantum group.  The map `c ⊗ c` of `V(n) ⊗ V(m)` is semilinear for the involution
`q ↦ q⁻¹` of `ℚ(q)` and an involution.  It carries the operators of Kashiwara's coproduct
`Δ₋ E_i = E_i ⊗ K_i⁻¹ + 1 ⊗ E_i`, `Δ₋ F_i = F_i ⊗ 1 + K_i ⊗ F_i`, `K_μ ⊗ K_μ` to the operators
`E_i ⊗ K_i + 1 ⊗ E_i`, `F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`, `K_(-μ) ⊗ K_(-μ)`, the first two of which are the
action of `E_i`, `F_i` on the tensor product module of the Hopf algebra `U_q(𝔤)`
(`Tilting.TensorModule`).

## Main definitions

* `QuantumGroup.IntegrableModule.RootForm.tensorConj C n m`: the map `c ⊗ c`.

## Main results

* `tensorConj_tensorConj`: it is an involution.
* `tensorConj_tensorE`, `tensorConj_tensorF`, `tensorConj_tensorTorusGen`: it exchanges the two
  coproducts.
* `Tilting.TensorModule.E_smul_mk_tensorConj`, `F_smul_mk_tensorConj`, `K_smul_mk_tensorConj`:
  the same statements for the module structure of the tensor product module.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n m : I → ℕ)

/-- The tensor product `c ⊗ c` of the bar involutions of `V(λ)` and `V(μ)`: the map of
`V(λ) ⊗ V(μ)`, semilinear for the involution `q ↦ q⁻¹` of `ℚ(q)`, with `x ⊗ y ↦ c x ⊗ c y`. -/
noncomputable def tensorConj :
    IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m →ₛₗ[ratFuncBar]
      IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m :=
  TensorProduct.map (barSemilinear C n) (barSemilinear C m)

/-- The map `c ⊗ c` on a pure tensor. -/
theorem tensorConj_tmul (x : IntegrableModule.RootForm C n) (y : IntegrableModule.RootForm C m) :
    tensorConj C n m (x ⊗ₜ[RatFunc ℚ] y) = bar C n x ⊗ₜ[RatFunc ℚ] bar C m y :=
  rfl

/-- The map `c ⊗ c` is an involution. -/
theorem tensorConj_tensorConj
    (t : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    tensorConj C n m (tensorConj C n m t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul x y => rw [tensorConj_tmul, tensorConj_tmul, bar_bar, bar_bar]
  | add s t hs ht => rw [map_add, map_add, hs, ht]

/-- The map `c ⊗ c` carries `E_i ⊗ K_i⁻¹ + 1 ⊗ E_i` to `E_i ⊗ K_i + 1 ⊗ E_i`. -/
theorem tensorConj_tensorE (i : I)
    (t : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    tensorConj C n m (tensorE C n m i t) = tensorEBar C n m i (tensorConj C n m t) :=
  map_barSemilinear_tensorE C n m i t

/-- The map `c ⊗ c` carries `F_i ⊗ 1 + K_i ⊗ F_i` to `F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`. -/
theorem tensorConj_tensorF (i : I)
    (t : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    tensorConj C n m (tensorF C n m i t) = tensorFBar C n m i (tensorConj C n m t) :=
  map_barSemilinear_tensorF C n m i t

/-- The map `c ⊗ c` carries `K_μ ⊗ K_μ` to `K_(-μ) ⊗ K_(-μ)`. -/
theorem tensorConj_tensorTorusGen (μ : I →₀ ℤ)
    (t : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    tensorConj C n m (tensorTorusGen C n m μ t) =
      tensorTorusGen C n m (-μ) (tensorConj C n m t) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul x y =>
    rw [tensorTorusGen_tmul, tensorConj_tmul, tensorConj_tmul, tensorTorusGen_tmul, bar_K_smul,
      bar_K_smul]
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]

end IntegrableModule.RootForm

end QuantumGroup

namespace Tilting

open Hopf QuantumGroup IntegrableModule IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n m : I → ℕ)

/-- In the tensor product module of the Hopf algebra `U_q(𝔤)`, the generator `E_i` acts on
`V(n) ⊗ V(m)` by the operator `E_i ⊗ K_i + 1 ⊗ E_i`. -/
theorem tensorRep_lsmul_E (i : I) :
    tensorRep
        (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule.RootForm C n))
        (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule.RootForm C m))
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) =
      tensorEBar C n m i := by
  rw [tensorRep_of_comul_eq _ _
    (g := Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
      ((RootDatum.rootLattice C).root i)) (by rw [Uq.comul_apply, Uq.comul_E])]
  refine TensorProduct.ext' fun x y => ?_
  rw [LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul, tensorEBar,
    Crystal.tensorRaise_tmul, ← toEnd_E C n i, ← toEnd_E C m i, ← toEnd_K_root C m i]
  rfl

/-- In the tensor product module of the Hopf algebra `U_q(𝔤)`, the generator `F_i` acts on
`V(n) ⊗ V(m)` by the operator `F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`. -/
theorem tensorRep_lsmul_F (i : I) :
    tensorRep
        (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule.RootForm C n))
        (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule.RootForm C m))
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) =
      tensorFBar C n m i := by
  rw [tensorRep_apply, Uq.comul_apply, Uq.comul_F, map_add, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul, map_add, Module.endTensorEndAlgHom_apply,
    Module.endTensorEndAlgHom_apply, map_one]
  refine TensorProduct.ext' fun x y => ?_
  rw [LinearMap.add_apply, tensorFBar, Crystal.tensorLower_tmul, ← toEnd_F C n i,
    ← toEnd_F C m i]
  have hK : Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
      (-(RootDatum.rootLattice C).root i) • x = opKInv C n i x := by
    change rep C n (RootDatum.rootLattice C) (rootWeight_root C n) _ x = _
    rw [rep_K, opTorus_neg_root C n (RootDatum.rootLattice C) (rootWeight_root C n)]
  rw [← hK]
  rfl

/-- In the tensor product module of the Hopf algebra `U_q(𝔤)`, the generator `K_μ` acts on
`V(n) ⊗ V(m)` by the operator `K_μ ⊗ K_μ`. -/
theorem tensorRep_lsmul_K (μ : I →₀ ℤ) :
    tensorRep
        (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule.RootForm C n))
        (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule.RootForm C m))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) μ) =
      tensorTorusGen C n m μ :=
  tensorRep_of_isGroupLikeElem _ _ (Uq.isGroupLikeElem_K μ)

namespace TensorModule

/-- In the tensor product module of the Hopf algebra `U_q(𝔤)`, `E_i` acts on the image of a
tensor under `c ⊗ c` as `c ⊗ c` after `E_i ⊗ K_i⁻¹ + 1 ⊗ E_i`. -/
theorem E_smul_mk_tensorConj (i : I)
    (t : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i •
        mk (RatFunc ℚ) (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
          (IntegrableModule.RootForm C n) (IntegrableModule.RootForm C m) (tensorConj C n m t) =
      mk (RatFunc ℚ) (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
        (IntegrableModule.RootForm C n) (IntegrableModule.RootForm C m)
        (tensorConj C n m (tensorE C n m i t)) := by
  rw [smul_mk, tensorRep_lsmul_E, tensorConj_tensorE]

/-- In the tensor product module of the Hopf algebra `U_q(𝔤)`, `F_i` acts on the image of a
tensor under `c ⊗ c` as `c ⊗ c` after `F_i ⊗ 1 + K_i ⊗ F_i`. -/
theorem F_smul_mk_tensorConj (i : I)
    (t : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i •
        mk (RatFunc ℚ) (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
          (IntegrableModule.RootForm C n) (IntegrableModule.RootForm C m) (tensorConj C n m t) =
      mk (RatFunc ℚ) (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
        (IntegrableModule.RootForm C n) (IntegrableModule.RootForm C m)
        (tensorConj C n m (tensorF C n m i t)) := by
  rw [smul_mk, tensorRep_lsmul_F, tensorConj_tensorF]

/-- In the tensor product module of the Hopf algebra `U_q(𝔤)`, `K_μ` acts on the image of a
tensor under `c ⊗ c` as `c ⊗ c` after `K_(-μ) ⊗ K_(-μ)`. -/
theorem K_smul_mk_tensorConj (μ : I →₀ ℤ)
    (t : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) μ •
        mk (RatFunc ℚ) (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
          (IntegrableModule.RootForm C n) (IntegrableModule.RootForm C m) (tensorConj C n m t) =
      mk (RatFunc ℚ) (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
        (IntegrableModule.RootForm C n) (IntegrableModule.RootForm C m)
        (tensorConj C n m (tensorTorusGen C n m (-μ) t)) := by
  rw [smul_mk, tensorRep_lsmul_K, tensorConj_tensorTorusGen, neg_neg]

end TensorModule

end Tilting
