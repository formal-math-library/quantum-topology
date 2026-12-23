/-
Modular extensions that are equivalent as extensions, by a braided equivalence that is not
asked to be unitary, are equivalent modular extensions.
-/
import Canon.Lemmas.ModularExtension.EquivalentExtension
import Canon.Lemmas.TensorCat.Unitarise.Equivalence

/-!
# Equivalent extensions are equivalent modular extensions

The relation `TensorCat.ModularExtension.Equivalent` asks for a unitary braided equivalence
over `B`; the relation `TensorCat.IsEquivalentExtension` asks for a `ℂ`-linear braided
equivalence over `B` and no unitarity.  For modular extensions the two agree:

* `TensorCat.ModularExtension.isEquivalentExtension_iff_equivalent`: two modular extensions of
  `B` are equivalent extensions exactly when they are equivalent modular extensions;
* `TensorCat.ModularExtension.mk_eq_mk_of_isEquivalentExtension`: they have the same class in
  `Mext B`.

The braided equivalence is replaced by a unitary one that is isomorphic to it by a monoidal
isomorphism (`TensorCat.exists_braided_iso_isUnitaryMonoidalFunctor`).
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe v u

namespace ModularExtension

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]

/-- Two modular extensions of `B` that are equivalent as extensions of `B`, by a `ℂ`-linear braided
equivalence over `B`, are equivalent modular extensions: the equivalence is isomorphic to a unitary
one. -/
theorem equivalent_of_isEquivalentExtension (E₁ E₂ : ModularExtension B)
    (h : IsEquivalentExtension E₁.ι E₂.ι) : E₁.Equivalent E₂ := by
  obtain ⟨F, hFb, hEq, hAdd, hLin, e, he⟩ := h
  have : IsCStarFusion E₁.carrier := FurtherNotions.isCStarFusion E₁.carrier
  have : IsCStarFusion E₂.carrier := FurtherNotions.isCStarFusion E₂.carrier
  obtain ⟨G, hGb, i, hi, hdag, hμ, hε⟩ := exists_braided_iso_isUnitaryMonoidalFunctor F
  have : NatTrans.IsMonoidal (Functor.isoWhiskerLeft E₁.ι i.symm ≪≫ e).hom := by
    change NatTrans.IsMonoidal (Functor.whiskerLeft E₁.ι i.inv ≫ e.hom)
    infer_instance
  exact ⟨G, hGb, Functor.isEquivalence_of_iso i, Functor.additive_of_iso i,
    Functor.linear_of_iso ℂ i, fun f => hdag f, hε, hμ,
    Functor.isoWhiskerLeft E₁.ι i.symm ≪≫ e, this⟩

/-- **Unitarity comes for free.** For modular extensions of `B`, which are unitary, a `ℂ`-linear
braided equivalence over `B` exists exactly when a unitary one does. -/
theorem isEquivalentExtension_iff_equivalent (E₁ E₂ : ModularExtension B) :
    IsEquivalentExtension E₁.ι E₂.ι ↔ E₁.Equivalent E₂ :=
  ⟨equivalent_of_isEquivalentExtension E₁ E₂, fun h => h.isEquivalentExtension⟩

/-- Two modular extensions of `B` that are equivalent as extensions of `B`, by a `ℂ`-linear
braided equivalence over `B` that is not asked to be unitary, have the same class in `Mext B`. -/
theorem mk_eq_mk_of_isEquivalentExtension (E₁ E₂ : ModularExtension B)
    (h : IsEquivalentExtension E₁.ι E₂.ι) : Mext.mk E₁ = Mext.mk E₂ :=
  Quot.sound (equivalent_of_isEquivalentExtension E₁ E₂ h)

end ModularExtension

end TensorCat
