/-
Highest weights of the Weyl modules of the restricted quantum group in general rank.
-/
import Canon.Lemmas.Tilting.General.MaximalWeight
import Canon.Lemmas.Tilting.General.WeylWeights
import Canon.Lemmas.Tilting.Linkage.WeylWeights
import Canon.Lemmas.Tilting.Ribbon.WeylLattice

/-!
# Highest weights of Weyl modules

Let `U` be the restricted quantum group of a Cartan datum of finite type at a unit `ζ` of a
field `k` of characteristic zero, `x` a dominant weight and `W(x)` its Weyl module, with
highest weight vector `v_x`.  Write `y ≤ x` when `x - y` is a sum of simple roots.

* `Tilting.sub_mem_closure_of_weightSpace_weylModule_ne_bot`: the weights of `W(x)` lie below
  `x`.
* `Tilting.weightSpace_weylModule_self`: the weight space of `x` is the line of `v_x ≠ 0`.

A maximal weight of a finite-dimensional module of type 1 is found by
`Tilting.exists_maximal_weight_of_isFiniteType`.
-/

universe u

namespace Tilting

open QuantumGroup

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ)

variable {X : Type*} [AddCommGroup X] [Module k X]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X}

omit [Algebra ℚ k] in
/-- The weights of the Weyl module of a dominant highest weight `x` lie below `x`. -/
theorem sub_mem_closure_of_weightSpace_weylModule_ne_bot (_hC : C.IsFiniteType) {x y : I → ℤ}
    (_hx : C.IsDominant x)
    (hy : RestrictedUq.weightSpace (WeylModule.action C k ζ x) y ≠ ⊥) :
    x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot) :=
  WeylModule.sub_mem_closure_of_weightSpace_ne_bot C ζ hy

omit [Algebra ℚ k] in
/-- The highest weight space of a Weyl module is the line of its highest weight vector, which
is not zero. -/
theorem weightSpace_weylModule_self (hC : C.IsFiniteType) {x : I → ℤ} (hx : C.IsDominant x) :
    RestrictedUq.weightSpace (WeylModule.action C k ζ x) x =
        Submodule.span k {WeylModule.highestWeightVector C k ζ x} ∧
      WeylModule.highestWeightVector C k ζ x ≠ 0 := by
  have hspan := WeylModule.weightSpace_self_eq_span C ζ hC x
  refine ⟨hspan, fun h0 => ?_⟩
  have h1 := finrank_weightSpace_weylModule_self C ζ hC hx
  rw [hspan, h0, Submodule.span_zero_singleton, finrank_bot] at h1
  exact zero_ne_one h1

end Tilting
