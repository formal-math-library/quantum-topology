/-
Retracts of free modules.
-/
import Canon.Lemmas.TensorCat.FreeMod.Central

/-!
# Retracts of free modules

Every retract of a free module over a commutative algebra is a retract of the underlying object of a
value of the central functor.
-/

open CategoryTheory MonoidalCategory MonObj Idempotents

universe v u

namespace TensorCat

namespace ProjMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A]

/-- A retract `(V, p)` of a free module is a retract of the free module on `V`, in the category
of retracts: the inclusion and the projection are both given by `p`. -/
def retractFree (U : ProjMod A) :
    Retract U ((toKaroubi (FreeMod A)).obj U.X) where
  i := ⟨U.p, by
    change U.p ≫ U.p ≫ 𝟙 U.X = U.p
    rw [Category.comp_id, U.idem]⟩
  r := ⟨U.p, by
    change 𝟙 U.X ≫ U.p ≫ U.p = U.p
    rw [Category.id_comp, U.idem]⟩
  retract := Karoubi.Hom.ext U.idem

/-- Every retract of a free module is a retract of the underlying object of a value of the
central functor. -/
theorem exists_retract_forget_central [BraidedCategory C] [IsCommMonObj A] (U : ProjMod A) :
    ∃ X : C, Nonempty (Retract U ((DrinfeldCenter.forget (ProjMod A)).obj ((central A).obj X))) :=
  ⟨U.X.obj, ⟨retractFree U⟩⟩

end ProjMod

end TensorCat
