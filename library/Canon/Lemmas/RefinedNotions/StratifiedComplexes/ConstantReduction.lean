import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.CategoryTheory.Sites.Adjunction
import Mathlib.CategoryTheory.Sites.ConstantSheaf

/-!
# Constant sheaves and extension of scalars

Extension of scalars takes the constant étale sheaf of a ring to that of the other ring.

## Main result

* `RefinedNotions.StratifiedComplexes.nonempty_extendScalars_constantSheaf_iso`
-/

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace RefinedNotions.StratifiedComplexes

/-- The extension of scalars of the constant sheaf of `A` is the constant sheaf of `B`. -/
theorem nonempty_extendScalars_constantSheaf_iso {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (X : Scheme.{u}) :
    Nonempty ((Sheaf.composeAndSheafify X.smallEtaleTopology
      (ModuleCat.extendScalars.{u, u, u} f)).obj
        ((constantSheaf X.smallEtaleTopology (ModuleCat.{u} A)).obj (.of A A)) ≅
          (constantSheaf X.smallEtaleTopology (ModuleCat.{u} B)).obj (.of B B)) := by
  let := f.toAlgebra
  have : (ModuleCat.extendScalars.{u, u, u} f).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u} f).isLeftAdjoint
  let e : (ModuleCat.extendScalars.{u, u, u} f).obj (.of A A) ≅ .of B B :=
    (TensorProduct.AlgebraTensorModule.rid A B B).toModuleIso
  exact ⟨(presheafToSheafCompComposeAndSheafifyIso X.smallEtaleTopology
    (ModuleCat.extendScalars.{u, u, u} f)).app ((Functor.const _).obj (.of A A)) ≪≫
      (presheafToSheaf _ _).mapIso (NatIso.ofComponents (fun _ => e))⟩

end RefinedNotions.StratifiedComplexes
