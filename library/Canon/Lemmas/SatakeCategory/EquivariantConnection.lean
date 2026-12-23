/-
Equivariant connections on a group acting on itself are trivial.
-/
import Canon.Lemmas.Hopf.HopfModule
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Equivariant connections on a group acting simply transitively

An equivariant module on a variety on which `U = Spec H` acts simply transitively is a Hopf
module over `H`, so it is free on its invariants. When the connection is strongly equivariant,
that is, along the fundamental vector field of a tangent vector `ξ` it is the derivative
`(ξ ⊗ id) ∘ ρ` of the action `ρ`, the invariants are horizontal, so the connection is trivial.
On the open cell of a Schubert orbit this is the trivialisation that
`SatakeCategory.span_eq_top_of_horizontal` spreads over the orbit.

## Main results

* `SatakeCategory.exists_horizontalBasis`: a horizontal basis of a strongly equivariant module.
-/

noncomputable section

open Coalgebra TensorProduct

universe u v w

namespace SatakeCategory

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
  {M : Type w} [AddCommGroup M] [Module k M] [Module H M] [IsScalarTower k H M]

/-- A strongly equivariant module on a group has a basis of horizontal vectors. -/
theorem exists_horizontalBasis (ρ : M →ₗ[k] H ⊗[k] M)
    (hcoassoc : ∀ m, TensorProduct.assoc k H H M (comul.rTensor M (ρ m)) = ρ.lTensor H (ρ m))
    (hcounit : ∀ m, TensorProduct.lid k M (counit.rTensor M (ρ m)) = m)
    (hcompat : ∀ h m, ρ (h • m) = Hopf.tensorAct (Algebra.lsmul k k M) h (ρ m))
    {ι : Type*} (ξ : ι → H →ₗ[k] k) (hξ : ∀ i, ξ i 1 = 0) (conn : ι → M → M)
    (hconn : ∀ i m, conn i m = TensorProduct.lid k M ((ξ i).rTensor M (ρ m))) :
    ∃ (κ : Type w) (b : Module.Basis κ H M), ∀ j i, conn i (b j) = 0 := by
  let P := Hopf.coinvariants ρ
  let e := Hopf.coinvEquiv (Algebra.lsmul k k M) ρ hcoassoc hcounit hcompat
  let E : (H ⊗[k] P) ≃ₗ[H] M :=
    { e with
      map_smul' := fun h x => by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul c n => exact mul_smul h c (n : M)
        | add x y hx hy =>
          simp only [RingHom.id_apply] at hx hy ⊢
          rw [smul_add]
          exact (map_add e _ _).trans ((congrArg₂ (· + ·) hx hy).trans
            ((smul_add h _ _).symm.trans (congrArg (h • ·) (map_add e x y).symm))) }
  refine ⟨_, ((Module.Free.chooseBasis k P).baseChange H).map E, fun j i => ?_⟩
  have hb : ((Module.Free.chooseBasis k P).baseChange H).map E j =
      (Module.Free.chooseBasis k P j : M) := by
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply]
    exact one_smul H _
  rw [hb, hconn, Hopf.mem_coinvariants.1 (Module.Free.chooseBasis k P j).2,
    LinearMap.rTensor_tmul, hξ, zero_tmul, map_zero]

end SatakeCategory
