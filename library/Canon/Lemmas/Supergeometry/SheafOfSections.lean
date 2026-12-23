/-
The sections of families over supermanifolds as sheaves of topological vector spaces.
-/
import Mathlib.Algebra.Category.ModuleCat.Topology.Basic
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Canon.Lemmas.FurtherTheory.StolzTeichner.Families
import Canon.Supergeometry.ModuleSheaf

/-!
# Families of topological vector spaces as sheaves

A presheaf of topological vector spaces is a sheaf in the sense of Mathlib exactly when compatible
sections have a unique gluing and the sections on a union carry the topology induced from those on
the members.  So the families of topological vector spaces over a supermanifold are such sheaves.

## Main results

* `TopCat.Presheaf.isSheaf_iff_isInducing`: the sheaf condition for presheaves of spaces.
* `FurtherNotions.StructureSheaf.isSheaf_realSections`: families over supermanifolds are sheaves of real
  topological vector spaces.
* `FurtherNotions.StructureSheaf.isSheaf_complexSections`: families over supermanifolds with complex
  functions are sheaves of complex topological vector spaces.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology

noncomputable section

namespace TopCat.Presheaf

variable {X : TopCat.{u}}

/-- On a union the topology induced from the members is that of the limit over the members and
their intersections. -/
theorem isInducing_iff_eq_iInf (F : X.Presheaf TopCat.{u}) {ι : Type u} (U : ι → Opens X) :
    (IsInducing fun (y : F.obj (op (iSup U))) i => F.map (Opens.leSupr U i).op y) ↔
      (F.mapCone (Pairwise.cocone U).op).pt.str = ⨅ j,
        (((Pairwise.diagram U).op ⋙ F).obj j).str.induced
          ((F.mapCone (Pairwise.cocone U).op).π.app j) := by
  rw [isInducing_iff]
  refine (Eq.congr_right ?_).trans Iff.rfl
  refine (induced_iInf (ι := ι)).trans (le_antisymm (le_iInf fun j => ?_) (le_iInf fun i => ?_))
  · obtain ⟨i | ⟨i, j⟩⟩ := j
    · exact (iInf_le _ i).trans (le_of_eq induced_compose)
    · rw [← (F.mapCone (Pairwise.cocone U).op).w (op <| Pairwise.Hom.left i j)]
      exact (iInf_le _ i).trans ((le_of_eq induced_compose).trans ((induced_mono
        (continuous_iff_le_induced.1 (((Pairwise.diagram U).op ⋙ F).map
          (op <| Pairwise.Hom.left i j)).hom.continuous)).trans (le_of_eq induced_compose)))
  · rw [induced_compose]
    exact iInf_le _ (op (Pairwise.single i))

/-- **The sheaf condition for presheaves of topological spaces**: compatible sections have a unique
gluing, and the sections on a union carry the topology induced from those on the members. -/
theorem isSheaf_iff_isInducing (F : X.Presheaf TopCat.{u}) :
    F.IsSheaf ↔ F.IsSheafUniqueGluing ∧ ∀ (ι : Type u) (U : ι → Opens X),
      IsInducing fun (y : F.obj (op (iSup U))) i => F.map (Opens.leSupr U i).op y := by
  have hs : F.IsSheafUniqueGluing ↔ ∀ (ι : Type u) (U : ι → Opens X),
      Nonempty (IsLimit ((forget TopCat).mapCone (F.mapCone (Pairwise.cocone U).op))) :=
    (isSheaf_iff_isSheafUniqueGluing_types (F ⋙ forget TopCat)).symm.trans
      (isSheaf_iff_isSheafPairwiseIntersections (F ⋙ forget TopCat))
  rw [isSheaf_iff_isSheafPairwiseIntersections, hs]
  exact ⟨fun h => ⟨fun ι U => (h U).map fun h => isLimitOfPreserves _ h, fun ι U =>
      (isInducing_iff_eq_iInf F U).2 (TopCat.induced_of_isLimit _ (h U).some)⟩,
    fun h ι U => (TopCat.nonempty_isLimit_iff_eq_induced _ (h.1 ι U).some).2
      ((isInducing_iff_eq_iInf F U).1 (h.2 ι U))⟩

end TopCat.Presheaf

namespace FurtherNotions.StructureSheaf

/-- The sections of a family over a supermanifold with complex functions, as a presheaf of complex
topological vector spaces. -/
def complexSections {S : FurtherTheory.CSManifold.{u}} (V : FurtherTheory.ModuleSheaf S) :
    TopCat.Presheaf (TopModuleCat.{u} ℂ) (TopCat.of S.space) where
  obj U := TopModuleCat.of ℂ (V.sections U.unop)
  map i := TopModuleCat.ofHom ⟨V.restrict (leOfHom i.unop), V.continuous_restrict _⟩
  map_id U := ConcreteCategory.hom_ext _ _ fun x => V.restrict_refl U.unop x
  map_comp i j := ConcreteCategory.hom_ext _ _ fun x =>
    (V.restrict_restrict (leOfHom j.unop) (leOfHom i.unop) x).symm

/-- **The sections of a family over a supermanifold with complex functions are a sheaf** of complex
topological vector spaces. -/
theorem isSheaf_complexSections {S : FurtherTheory.CSManifold.{u}}
    (V : FurtherTheory.ModuleSheaf S) : (complexSections V).IsSheaf :=
  (TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget₂ (TopModuleCat.{u} ℂ) TopCat) _).2
    ((TopCat.Presheaf.isSheaf_iff_isInducing _).2 ⟨fun _ U s h => V.glue U s h,
      fun _ U => V.isInducing_restrict U⟩)

/-- The sections of a family over a supermanifold, as a presheaf of real topological vector
spaces. -/
def realSections {S : Supermanifold.{u}} (V : Supermanifold.ModuleSheaf S) :
    TopCat.Presheaf (TopModuleCat.{u} ℝ) (TopCat.of S.space) where
  obj U := TopModuleCat.of ℝ (V.sections U.unop)
  map i := TopModuleCat.ofHom ⟨V.restrict (leOfHom i.unop), V.continuous_restrict _⟩
  map_id U := ConcreteCategory.hom_ext _ _ fun x => V.restrict_refl U.unop x
  map_comp i j := ConcreteCategory.hom_ext _ _ fun x =>
    (V.restrict_restrict (leOfHom j.unop) (leOfHom i.unop) x).symm

/-- **The sections of a family over a supermanifold are a sheaf** of real topological vector
spaces. -/
theorem isSheaf_realSections {S : Supermanifold.{u}} (V : Supermanifold.ModuleSheaf S) :
    (realSections V).IsSheaf :=
  (TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget₂ (TopModuleCat.{u} ℝ) TopCat) _).2
    ((TopCat.Presheaf.isSheaf_iff_isInducing _).2 ⟨fun _ U s h => V.glue U s h,
      fun _ U => V.isInducing_restrict U⟩)

end FurtherNotions.StructureSheaf
