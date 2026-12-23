/-
The two centres by right half-braidings.
-/
import Canon.CategoryTheory.Monoidal.Center.Right
import Canon.TensorCat.ZCenter

/-!
# The two centres by right half-braidings

The library has the centre of a monoidal category with half-braidings `X ⊗ V ≅ V ⊗ X` twice:
`CategoryTheory.RightCenter`, the centre of Mathlib for the monoidal opposite, with its tensor
product and its braiding, and `TensorCat.ZCenter`, the category of pairs written out.

## Main results

* `toZCenter`: the functor from the first to the second that keeps objects and half-braidings.
* `bijective_obj_toZCenter`, `isEquivalence_toZCenter`: it is an isomorphism of categories.
-/

universe v u

namespace SharedLemmasB.RightCentre

open CategoryTheory MonoidalCategory TensorCat

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The functor between the two centres of `C` that keeps the object and the half-braiding. -/
def toZCenter : RightCenter C ⥤ ZCenter C where
  obj A := ⟨A.unmop.1.unmop, fun X => (A.unmop.2.β ⟨X⟩).unmop,
    fun f => congrArg Quiver.Hom.unmop (A.unmop.2.naturality f.mop),
    fun X Y => by
      have h : (A.unmop.2.β ⟨X ⊗ Y⟩).hom.unmop = (α_ X Y A.unmop.1.unmop).hom ≫
          X ◁ (A.unmop.2.β ⟨Y⟩).hom.unmop ≫ (α_ X A.unmop.1.unmop Y).inv ≫
          (A.unmop.2.β ⟨X⟩).hom.unmop ▷ Y ≫ (α_ A.unmop.1.unmop X Y).hom :=
        congrArg Quiver.Hom.unmop (A.unmop.2.monoidal ⟨Y⟩ ⟨X⟩)
      change _ = _ ≫ (A.unmop.2.β ⟨X ⊗ Y⟩).hom.unmop
      rw [h, Iso.inv_hom_id_assoc]
      rfl⟩
  map f := ⟨f.unmop.f.unmop, fun X =>
    (congrArg Quiver.Hom.unmop (f.unmop.comm ⟨X⟩)).symm⟩

/-- The functor between the two centres is a bijection on objects. -/
theorem bijective_obj_toZCenter : Function.Bijective (toZCenter C).obj := by
  refine ⟨?_, fun ⟨V, γ, hn, hm⟩ =>
    ⟨⟨⟨⟨V⟩, ⟨fun X => (γ X.unmop).mop, fun X Y => ?_, fun f => ?_⟩⟩⟩, rfl⟩⟩
  · rintro ⟨⟨⟨V⟩, β, _, _⟩⟩ ⟨⟨⟨W⟩, β', _, _⟩⟩ h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    have h' := congrArg Subtype.val (eq_of_heq h)
    obtain rfl : β = β' := by
      funext X
      exact Iso.ext (MonoidalOpposite.hom_ext (congrArg Iso.hom (congrFun h' X.unmop)))
    rfl
  · exact MonoidalOpposite.hom_ext ((Iso.inv_comp_eq _).1 (hm Y.unmop X.unmop).symm)
  · exact MonoidalOpposite.hom_ext (hn f.unmop)

/-- The functor between the two centres is an equivalence of categories. -/
theorem isEquivalence_toZCenter : (toZCenter C).IsEquivalence where
  faithful := ⟨fun h => by
    refine MonoidalOpposite.hom_ext (Center.ext _ _ (MonoidalOpposite.hom_ext ?_))
    exact congrArg Subtype.val h⟩
  full := ⟨fun g => ⟨⟨⟨g.1.mop, fun X => MonoidalOpposite.hom_ext (g.2 X.unmop).symm⟩⟩, rfl⟩⟩
  essSurj := ⟨fun A => by
    obtain ⟨B, rfl⟩ := (bijective_obj_toZCenter C).2 A
    exact ⟨B, ⟨Iso.refl _⟩⟩⟩

end SharedLemmasB.RightCentre
