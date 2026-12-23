import Canon.Lemmas.SatakeTheory.Existence.FiberSums
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Functors to the objects over one object that keep finite coproducts

A functor to a fibre preserves finite coproducts when it takes them to coproducts of the objects
over one object.  Between preadditive categories with finite biproducts it is then additive.

## Main results

* `SatakeTheory.preservesFiniteCoproducts_of_isFiberSum`,
  `SatakeTheory.isFiberSum_of_preservesFiniteCoproducts`
* `SatakeTheory.additive_of_preservesFiniteCoproducts`
-/

universe v v₁ v₂ u₁ u₂ u₃ w

open CategoryTheory Limits Functor
open scoped ZeroObject

namespace SatakeTheory

variable {O : Type u₁} [Category.{v₁} O] {𝒳 : Type u₂} [Category.{v₂} 𝒳] {P : 𝒳 ⥤ O} {X : O}
  {C : Type u₃} [Category.{v} C] {F : C ⥤ P.Fiber X}

/-- A functor that takes finite coproducts to coproducts over one object preserves them. -/
theorem preservesFiniteCoproducts_of_isFiberSum
    (h : ∀ {Λ : Type w} [Finite Λ] {V : Λ → C} {W : C} (i : ∀ l, V l ⟶ W),
      Nonempty (IsColimit (Cofan.mk W i)) → IsFiberSum P X fun l => (F.map (i l)).1) :
    PreservesFiniteCoproducts F where
  preserves n := by
    have : ∀ V : ULift.{w} (Fin n) → C, PreservesColimit (Discrete.functor V) F := fun V =>
      ⟨fun {c} hc => by
        let e : c ≅ Cofan.mk c.pt fun l => c.ι.app ⟨l⟩ := Cofan.ext (Iso.refl _)
        have hc' := hc.ofIsoColimit e
        obtain ⟨h'⟩ := (isFiberSum_iff fun l => F.map (c.ι.app ⟨l⟩)).1 (h _ ⟨hc'⟩)
        exact ⟨((isColimitMapCoconeCofanMkEquiv F V _).symm h').ofIsoColimit
          ((Cocone.functoriality _ F).mapIso e.symm)⟩⟩
    have := preservesColimitsOfShape_of_discrete (J := ULift.{w} (Fin n)) F
    exact preservesColimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift) F

/-- A functor that preserves finite coproducts takes them to coproducts over one object. -/
theorem isFiberSum_of_preservesFiniteCoproducts [PreservesFiniteCoproducts F] {Λ : Type w}
    [Finite Λ] {V : Λ → C} {W : C} (i : ∀ l, V l ⟶ W) (hi : IsColimit (Cofan.mk W i)) :
    IsFiberSum P X fun l => (F.map (i l)).1 :=
  (isFiberSum_iff fun l => F.map (i l)).2
    ⟨isColimitMapCoconeCofanMkEquiv F V i (isColimitOfPreserves F hi)⟩

/-- **A functor that preserves finite coproducts is additive.** -/
theorem additive_of_preservesFiniteCoproducts {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D)
    (hF : PreservesFiniteCoproducts F) : F.Additive := by
  have := hasZeroObject_of_hasFiniteBiproducts C
  have hz : IsZero (F.obj 0) :=
    IsInitial.isZero (IsInitial.isInitialObj F 0 (isZero_zero C).isInitial)
  have : HasZeroObject D := ⟨_, hz⟩
  have : F.PreservesZeroMorphisms := preservesZeroMorphisms_of_map_zero_object hz.isoZero
  have := hasBinaryBiproducts_of_finite_biproducts C
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  exact additive_of_preservesBinaryBiproducts F

end SatakeTheory
