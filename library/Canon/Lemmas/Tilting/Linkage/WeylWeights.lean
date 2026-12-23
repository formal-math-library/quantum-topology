/-
The weight multiplicities of the Weyl modules at a value of the parameter.
-/
import Canon.Lemmas.Tilting.Character.Weyl
import Canon.Lemmas.QuantumGroup.HighestWeight.WeylFiniteType

/-!
# Weight multiplicities of Weyl modules

Let `C` be a Cartan datum of finite type, `x` a dominant weight, `k` a field and `ζ` a unit of
`k`.  The character of the Weyl module `Δ(x) = Tilting.WeylModule C k ζ x` is the Weyl character
of `x` (`Tilting.character_weylModule`), whose coefficients are the weight multiplicities of the
simple module `L(x)` of the generic quantum group over `ℚ(X)`.  So the weight multiplicities of
`Δ(x)` are those of `L(x)`, for every `ζ`.

## Main results

* `Tilting.finrank_weightSpace_weylModule`: the weight spaces of `Δ(x)` have the dimensions of
  the weight spaces of `L(x)`.
* `Tilting.finrank_weightSpace_weylModule_simpleReflection`,
  `Tilting.finrank_weightSpace_weylModule_apply`: the weight multiplicities of `Δ(x)` are
  invariant under the simple reflections and under the Weyl group.
* `Tilting.finrank_weightSpace_weylModule_self`,
  `Tilting.exists_of_finrank_weightSpace_weylModule_ne_zero`: the weight `x` has multiplicity
  one, and every weight of `Δ(x)` is `x` minus a nonnegative combination of simple roots.
-/

namespace Tilting

open QuantumGroup

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type*} [Field k] (ζ : kˣ)

/-- For a Cartan datum of finite type, the weight spaces of the Weyl module of a dominant
highest weight `x`, at every unit of every field, have the dimensions of the weight spaces of
the simple module of highest weight `x` of the generic quantum group. -/
theorem finrank_weightSpace_weylModule (hC : C.IsFiniteType) {x : I → ℤ} (hx : C.IsDominant x)
    (μ : I → ℤ) :
    Module.finrank k (RestrictedUq.weightSpace (WeylModule.action C k ζ x) μ) =
      Module.finrank (RatFunc ℚ) (weightSpace (genericParameter ℚ) (RootDatum.rootLattice C)
        (SimpleModule (genericParameter ℚ) (RootDatum.rootLattice C) (C.weight x))
        (C.weight μ)) := by
  classical
  have := finite_weylModule C hC ζ hx
  have h := RestrictedUq.coeff_character (WeylModule.action C k ζ x) μ
  rw [character_weylModule C ζ hC hx,
    hC.coeff_weylCharacter (fun _ hm => genericParameter_pow_ne_one ℚ hm) hx μ] at h
  exact_mod_cast h.symm

/-- The weight multiplicities of the Weyl module of a dominant highest weight are invariant
under the simple reflections. -/
theorem finrank_weightSpace_weylModule_simpleReflection (hC : C.IsFiniteType) {x : I → ℤ}
    (hx : C.IsDominant x) (i : I) (μ : I → ℤ) :
    Module.finrank k (RestrictedUq.weightSpace (WeylModule.action C k ζ x)
        (C.simpleReflection i μ)) =
      Module.finrank k (RestrictedUq.weightSpace (WeylModule.action C k ζ x) μ) := by
  rw [finrank_weightSpace_weylModule C ζ hC hx, finrank_weightSpace_weylModule C ζ hC hx]
  exact finrank_weightSpace_simpleModule_reflect
    (fun _ hm => genericParameter_pow_ne_one ℚ hm) hx i μ

/-- The weight multiplicities of the Weyl module of a dominant highest weight are invariant
under the Weyl group. -/
theorem finrank_weightSpace_weylModule_apply (hC : C.IsFiniteType) {x : I → ℤ}
    (hx : C.IsDominant x) {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ C.weylGroup) (μ : I → ℤ) :
    Module.finrank k (RestrictedUq.weightSpace (WeylModule.action C k ζ x) (w μ)) =
      Module.finrank k (RestrictedUq.weightSpace (WeylModule.action C k ζ x) μ) := by
  refine C.weylGroup_induction (p := fun w =>
    Module.finrank k (RestrictedUq.weightSpace (WeylModule.action C k ζ x) (w μ)) =
      Module.finrank k (RestrictedUq.weightSpace (WeylModule.action C k ζ x) μ)) rfl ?_ hw
  intro i w _ ih
  rw [LinearEquiv.mul_apply, CartanDatum.simpleReflectionEquiv_apply,
    finrank_weightSpace_weylModule_simpleReflection C ζ hC hx, ih]

/-- The highest weight of the Weyl module of a dominant highest weight has multiplicity one. -/
theorem finrank_weightSpace_weylModule_self (hC : C.IsFiniteType) {x : I → ℤ}
    (hx : C.IsDominant x) :
    Module.finrank k (RestrictedUq.weightSpace (WeylModule.action C k ζ x) x) = 1 := by
  classical
  rw [finrank_weightSpace_weylModule C ζ hC hx]
  exact finrank_weightSpace_simpleModule_self hC
    (fun _ hm => genericParameter_pow_ne_one ℚ hm) x

/-- Every weight of the Weyl module of a dominant highest weight `x` is `x` minus a nonnegative
combination of simple roots. -/
theorem exists_of_finrank_weightSpace_weylModule_ne_zero (hC : C.IsFiniteType) {x : I → ℤ}
    (hx : C.IsDominant x) {μ : I → ℤ}
    (h : Module.finrank k (RestrictedUq.weightSpace (WeylModule.action C k ζ x) μ) ≠ 0) :
    ∃ ν : I → ℤ, 0 ≤ ν ∧ μ = x - C.toWeight ν := by
  classical
  rw [finrank_weightSpace_weylModule C ζ hC hx] at h
  exact exists_of_finrank_weightSpace_simpleModule_ne_zero
    (fun _ hm => genericParameter_pow_ne_one ℚ hm) h

end Tilting
