/-
Quantum sl₂ at a fourth root of unity, its modules and its tilting modules.
-/
import Canon.Algebra.Module.InvariantPart
import Canon.Bridge.Proofs.QuantumLie.TypeA
import Canon.Lemmas.Links3.Proofs.QuantumGroup.TiltingCategory
import Canon.Other.Proofs.Lemmas.QuantumGroup.TiltingFour.Category

/-!
# Quantum `sl₂` at a value of the parameter

A proof on tilting modules at a fourth root of unity names the generators `K` and `E` of Lusztig's
quantum `sl₂` at `ζ`, its finite-dimensional modules, its tilting modules and the invariant vectors
of a module.  Along the isomorphism with the restricted quantum group these are the official ones,
for every unit `ζ`.

## Main results

* `Published3.Links.TiltingFour.otherEquiv_K`, `Published3.Links.TiltingFour.otherEquiv_E`: the
  generators.
* `Published3.Links.TiltingFour.modules_equivalence`: the finite-dimensional modules.
* `Published3.Links.TiltingFour.tilting_equivalence`: the tilting modules.
* `Published3.Links.TiltingFour.invariantVectors_eq`: the invariant vectors.
-/

universe u

noncomputable section

open CategoryTheory QuantumGroup QuantumGroup.CartanDatum
open Canon.LusztigSpecialisation.FourthRoot

namespace Published3.Links.TiltingFour

section Generators

variable (k : Type*) [Field k] [CharZero k] [Algebra ℚ k] (ζ : kˣ)

/-- **The generator `K`** of the proof is the official `K_α` for the simple root `α`. -/
theorem otherEquiv_K :
    RestrictedUq.otherEquiv (typeA 1) k ζ
      (RestrictedUq.K (RootDatum.rootLattice (typeA 1)) k ζ (Finsupp.single 0 1)) = kGen ζ :=
  RestrictedUq.otherEquiv_K (typeA 1) k ζ (Finsupp.single 0 1)

/-- **The generator `E`** of the proof is the official first divided power of `E`. -/
theorem otherEquiv_E :
    RestrictedUq.otherEquiv (typeA 1) k ζ
      (RestrictedUq.E (RootDatum.rootLattice (typeA 1)) k ζ 0 1) = raising ζ :=
  RestrictedUq.otherEquiv_E (typeA 1) k ζ 0 1

end Generators

variable {k : Type u} [Field k] [CharZero k] [Algebra ℚ k] (ζ : kˣ)

/-- Reading representations of the restricted quantum group of `sl₂` as modules of the proof, on the
same spaces. -/
abbrev toModules :
    Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice (typeA 1)) k ζ) ⥤ Modules ζ :=
  RestrictedUq.otherFunctor (typeA 1) ζ

/-- **The modules** of the proof are the official finite-dimensional representations: the reading is
an equivalence with the official category, and it is linear and monoidal. -/
theorem modules_equivalence :
    @Functor.IsEquivalence _ Hopf.FDRep.category _ _ (toModules ζ) ∧ (toModules ζ).Additive ∧
      (toModules ζ).Linear k ∧ Nonempty (toModules ζ).Monoidal :=
  have h : (RestrictedUq.otherFunctor (typeA 1) ζ).IsEquivalence ∧
      (RestrictedUq.otherFunctor (typeA 1) ζ).Additive ∧
      (RestrictedUq.otherFunctor (typeA 1) ζ).Linear k ∧
      Nonempty (RestrictedUq.otherFunctor (typeA 1) ζ).Monoidal :=
    ⟨inferInstance, inferInstance, inferInstance, ⟨inferInstance⟩⟩
  h

/-- Reading tilting modules of the restricted quantum group of `sl₂` as tilting modules of the
proof, on the same spaces. -/
abbrev toTilting : (Tilting.isTilting (typeA 1) ζ).FullSubcategory ⥤ Tilting ζ :=
  TensorCat.restrictSubcategory (toModules ζ) (Tilting.isTilting_iff_otherFunctor (typeA 1) ζ)

/-- **The tilting modules** of the proof are the official ones: the same reading restricts to an
equivalence. -/
theorem tilting_equivalence : (toTilting ζ).IsEquivalence :=
  TiltingCategory.isEquivalence_tilting ζ (typeA 1)

omit [Algebra ℚ k] in
/-- **The invariant vectors** of the proof form the official invariant part, for the counit. -/
theorem invariantVectors_eq (X : Modules ζ) :
    invariantVectors X = (Bialgebra.counitAlgHom k
      (Canon.LusztigSpecialisation (Canon.CartanDatum.typeA 1) ζ)).invariantPart X :=
  rfl

end Published3.Links.TiltingFour
