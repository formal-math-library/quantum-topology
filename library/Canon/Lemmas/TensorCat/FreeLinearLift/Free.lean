/-
The free linear category is the one of Mathlib.
-/
import Canon.Lemmas.TensorCat.FreeLinearLift

/-!
# The free linear category and Mathlib's

`CategoryTheory.FreeLinear k C` is a structure on the objects of `C`, which carries the monoidal and
braided structures of `C`; Mathlib's `CategoryTheory.Free k C` is a synonym of `C`.

## Main results

* `CategoryTheory.FreeLinear.isEquivalence_lift_embedding`: they are equivalent.
-/

universe w v u

namespace CategoryTheory.FreeLinear

/-- The free linear category is the one of Mathlib: the linear functor from `FreeLinear k C` to
`Free k C` that takes every object and every morphism of `C` to itself is an equivalence. -/
theorem isEquivalence_lift_embedding (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] :
    (lift k (Free.embedding k C)).IsEquivalence := by
  have h {X Y : FreeLinear k C} (f : X ⟶ Y) : (lift k (Free.embedding k C)).map f = f := by
    induction f using hom_induction with
    | zero => exact Functor.map_zero _ _ _
    | add f g hf hg => exact (Functor.map_add _).trans (congrArg₂ (· + ·) hf hg)
    | smul r f hf =>
      exact ((lift k (Free.embedding k C)).map_smul r f).trans
        (congrArg (fun g : (lift k (Free.embedding k C)).obj X ⟶ _ => r • g) hf)
    | hsingle f => exact lift_map_single _ f
  exact
    { full := ⟨fun f => ⟨f, h f⟩⟩
      faithful := ⟨fun {_ _ f g} e => (h f).symm.trans (e.trans (h g))⟩
      essSurj := ⟨fun X => ⟨⟨X⟩, ⟨Iso.refl _⟩⟩⟩ }

end CategoryTheory.FreeLinear
