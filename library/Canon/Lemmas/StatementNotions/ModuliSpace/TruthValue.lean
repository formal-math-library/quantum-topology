import Canon.Lemmas.StatementNotions.ModuliSpace.Cartesian
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Products.Basic

/-!
# Schemes with a truth value

The pairs of a scheme and a truth value, which may grow along maps, are a category over schemes in
which not all maps are cartesian.

## Main definitions

* `StatementNotions.pointWith K i`: the point with the truth value `i`.
* `StatementNotions.pointWithHom K`: the map that changes its truth value.

## Main results

* `StatementNotions.snd_eq_of_isStronglyCartesian`: cartesian maps keep the truth value.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace StatementNotions

/-- The projection of the pairs of a scheme and a truth value to schemes. -/
abbrev forgetValue (B : Scheme.{u}) : Over B × Bool ⥤ Over B :=
  CategoryTheory.Prod.fst _ _

/-- A cartesian map between schemes with a truth value keeps the truth value. -/
theorem snd_eq_of_isStronglyCartesian {B : Scheme.{u}} {x y : Over B × Bool} (f : x ⟶ y)
    [(forgetValue B).IsStronglyCartesian ((forgetValue B).map f) f] : x.2 = y.2 := by
  obtain ⟨g, -, -⟩ := existsUnique_of_isStronglyCartesian (p := forgetValue B) f
    (c := (x.1, y.2)) (f.1, 𝟙 _) (𝟙 _) (Category.id_comp _)
  exact le_antisymm (leOfHom f.2) (leOfHom g.2)

variable (K : Type u) [Field K]

/-- The point with a truth value. -/
noncomputable abbrev pointWith (i : Bool) :
    CostructuredArrow (forgetValue (Spec (CommRingCat.of K))) (Over.mk (𝟙 _)) :=
  CostructuredArrow.mk (S := forgetValue (Spec (CommRingCat.of K))) (Y := (Over.mk (𝟙 _), i))
    (𝟙 (Over.mk (𝟙 _)))

/-- The point with the value `false` has a map to the one with the value `true`. -/
noncomputable def pointWithHom : pointWith K false ⟶ pointWith K true :=
  CostructuredArrow.homMk (𝟙 (Over.mk (𝟙 (Spec (CommRingCat.of K)))), homOfLE (Bool.false_le _))
    (Category.comp_id _)

end StatementNotions
