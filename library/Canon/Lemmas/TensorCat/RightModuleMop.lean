/-
Right module functors as left module functors over the monoidal opposite.
-/
import Canon.Lemmas.TensorCat.ModuleEquivalenceInverse
import Mathlib.CategoryTheory.Monoidal.Action.Opposites

/-!
# Right module functors and the monoidal opposite

A right action of `A` is a left action of `Aᴹᵒᵖ`, and a functor commutes with the right actions of
`A` exactly when it commutes with these left actions; so the inverse of an equivalence of right
module categories is a module functor, with unit and counit module transformations.

* `TensorCat.rightLinearOfMop`, `TensorCat.leftLinearMop`: the translations.
* `TensorCat.inverseRightLinear e`: the module structure on the inverse of an equivalence, with
  `TensorCat.counit_isRightLinear` and `TensorCat.unit_isRightLinear`.
-/

universe v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

namespace TensorCat

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {M : Type u₂} [Category.{v₂} M] [MonoidalRightAction A M]
  {N : Type u₃} [Category.{v₃} N] [MonoidalRightAction A N]

attribute [local instance] monoidalOppositeLeftAction

/-- A functor commuting with the left actions of `Aᴹᵒᵖ` commutes with the right actions of
`A`. -/
@[instance_reducible]
def rightLinearOfMop (F : M ⥤ N) [F.LeftLinear Aᴹᵒᵖ] : F.RightLinear A where
  μᵣ m c := μₗ F (mop c) m
  δᵣ m c := δₗ F (mop c) m
  μᵣ_naturality_right m _ _ f := μₗ_naturality_left F f.mop m
  μᵣ_naturality_left f c := μₗ_naturality_right F (mop c) f
  μᵣ_associativity m c c' := μₗ_associativity F (mop c') (mop c) m
  μᵣ_unitality m := μₗ_unitality (C := Aᴹᵒᵖ) F m
  δᵣ_naturality_right m _ _ f := δₗ_naturality_left F f.mop m
  δᵣ_naturality_left f c := δₗ_naturality_right F (mop c) f
  δᵣ_associativity m c c' := δₗ_associativity F (mop c') (mop c) m
  δᵣ_unitality_inv m := δₗ_unitality_inv (C := Aᴹᵒᵖ) F m
  μᵣ_comp_δᵣ m c := Functor.LeftLinear.μₗ_comp_δₗ F (mop c) m
  δᵣ_comp_μᵣ m c := Functor.LeftLinear.δₗ_comp_μₗ F (mop c) m

/-- A functor commuting with the right actions of `A` commutes with the left actions of
`Aᴹᵒᵖ`. -/
@[instance_reducible]
def leftLinearMop (F : M ⥤ N) [F.RightLinear A] : F.LeftLinear Aᴹᵒᵖ where
  μₗ c m := μᵣ F m (unmop c)
  δₗ c m := δᵣ F m (unmop c)
  μₗ_naturality_left f m := μᵣ_naturality_right F m f.unmop
  μₗ_naturality_right c _ _ f := μᵣ_naturality_left F f (unmop c)
  μₗ_associativity c c' m := μᵣ_associativity F m (unmop c') (unmop c)
  μₗ_unitality m := μᵣ_unitality (C := A) F m
  δₗ_naturality_left f m := δᵣ_naturality_right F m f.unmop
  δₗ_naturality_right c _ _ f := δᵣ_naturality_left F f (unmop c)
  δₗ_associativity c c' m := δᵣ_associativity F m (unmop c') (unmop c)
  δₗ_unitality_inv m := δᵣ_unitality_inv (C := A) F m
  μₗ_comp_δₗ c m := Functor.RightLinear.μᵣ_comp_δᵣ F m (unmop c)
  δₗ_comp_μₗ c m := Functor.RightLinear.δᵣ_comp_μᵣ F m (unmop c)

variable (e : N ≌ M) [e.functor.RightLinear A]

/-- The inverse of an equivalence of right module categories is a module functor. -/
@[instance_reducible]
noncomputable def inverseRightLinear : e.inverse.RightLinear A :=
  letI := leftLinearMop (A := A) e.functor
  letI := inverseLeftLinear (C := Aᴹᵒᵖ) e
  rightLinearOfMop e.inverse

/-- The counit of an equivalence of right module categories is a module transformation. -/
theorem counit_isRightLinear (m : M) (a : A) :
    letI := inverseRightLinear (A := A) e
    e.counit.app m ⊵ᵣ a =
      μᵣ e.functor (e.inverse.obj m) a ≫ e.functor.map (μᵣ e.inverse m a) ≫
        e.counit.app (m ⊙ᵣ a) := by
  let _ := inverseRightLinear (A := A) e
  have h : e.functor.map (δᵣ e.inverse m a) ≫ δᵣ e.functor (e.inverse.obj m) a ≫
      e.counit.app m ⊵ᵣ a = e.counit.app (m ⊙ᵣ a) :=
    letI := leftLinearMop (A := A) e.functor
    map_δₗ_inverse_comp_counit e (mop a) m
  change _ = _ ≫ e.functor.map _ ≫ e.counit.app (m ⊙ᵣ a)
  rw [← h, ← e.functor.map_comp_assoc, Functor.RightLinear.μᵣ_comp_δᵣ,
    CategoryTheory.Functor.map_id, Category.id_comp, Functor.RightLinear.μᵣ_comp_δᵣ_assoc]

/-- The unit of an equivalence of right module categories is a module transformation. -/
theorem unit_isRightLinear (x : N) (a : A) :
    letI := inverseRightLinear (A := A) e
    e.unit.app x ⊵ᵣ a ≫ μᵣ e.inverse (e.functor.obj x) a ≫ e.inverse.map (μᵣ e.functor x a) =
      e.unit.app (x ⊙ᵣ a) := by
  let _ := inverseRightLinear (A := A) e
  have h : e.unit.app (x ⊙ᵣ a) ≫ e.inverse.map (δᵣ e.functor x a) ≫
      δᵣ e.inverse (e.functor.obj x) a = e.unit.app x ⊵ᵣ a :=
    letI := leftLinearMop (A := A) e.functor
    unit_comp_map_δₗ_comp_δₗ_inverse e (mop a) x
  rw [← h, Category.assoc, Category.assoc, Functor.RightLinear.δᵣ_comp_μᵣ_assoc,
    ← Functor.map_comp, Functor.RightLinear.δᵣ_comp_μᵣ, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

end TensorCat
