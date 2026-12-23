/-
The functions on a supermanifold as a sheaf of algebras.
-/
import Mathlib.Algebra.Category.AlgCat.Limits
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Canon.FurtherTheory.StolzTeichner.CSManifold

/-!
# The structure sheaf of a supermanifold

The functions on the open sets of a supermanifold, with their restrictions, are a sheaf of algebras
in the sense of Mathlib.

* `FurtherNotions.StructureSheaf.isSheaf_realFunctions`: the real algebras of functions on a
  supermanifold over the real or the complex numbers.
* `FurtherNotions.StructureSheaf.isSheaf_complexFunctions`: the complex algebras of functions on a
  supermanifold with complex functions.
-/

open TopologicalSpace CategoryTheory Opposite FurtherTheory

noncomputable section

universe u

namespace FurtherNotions.StructureSheaf

/-- The functions on the open sets of a supermanifold, as a presheaf of real algebras. -/
def realFunctions {𝕜 : Type} [RCLike 𝕜] (M : Supermanifold.{u} 𝕜) :
    TopCat.Presheaf (AlgCat.{u} ℝ) (TopCat.of M.space) where
  obj U := AlgCat.of ℝ (M.functions U.unop)
  map i := AlgCat.ofHom (M.restrict (leOfHom i.unop)).toAlgHom
  map_id U := AlgCat.hom_ext _ (AlgHom.ext fun a => M.restrict_refl U.unop a)
  map_comp i j := AlgCat.hom_ext _ (AlgHom.ext fun a =>
    (M.restrict_restrict (leOfHom j.unop) (leOfHom i.unop) a).symm)

/-- The functions on a supermanifold are a sheaf of real algebras. -/
theorem isSheaf_realFunctions {𝕜 : Type} [RCLike 𝕜] (M : Supermanifold.{u} 𝕜) :
    (realFunctions M).IsSheaf :=
  (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2 fun _ U s h =>
    M.glue U (fun i => (s i : M.functions (U i))) fun i j => h i j

/-- The functions on the open sets of a supermanifold with complex functions, as a presheaf of
complex algebras. -/
def complexFunctions (M : CSManifold.{u}) :
    TopCat.Presheaf (AlgCat.{u} ℂ) (TopCat.of M.space) where
  obj U := AlgCat.of ℂ (M.functions U.unop)
  map i := AlgCat.ofHom (M.restrict (leOfHom i.unop)).toAlgHom
  map_id U := AlgCat.hom_ext _ (AlgHom.ext fun a => M.restrict_refl U.unop a)
  map_comp i j := AlgCat.hom_ext _ (AlgHom.ext fun a =>
    (M.restrict_restrict (leOfHom j.unop) (leOfHom i.unop) a).symm)

/-- The functions on a supermanifold with complex functions are a sheaf of complex algebras. -/
theorem isSheaf_complexFunctions (M : CSManifold.{u}) : (complexFunctions M).IsSheaf :=
  (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2 fun _ U s h =>
    M.glue U (fun i => (s i : M.functions (U i))) fun i j => h i j

end FurtherNotions.StructureSheaf
