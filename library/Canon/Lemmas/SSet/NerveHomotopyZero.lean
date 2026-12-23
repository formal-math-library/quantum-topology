import Canon.AlgebraicTopology.Quasicategory.Stable
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# The homotopy category of the nerve of a large category and its zero maps

The homotopy category of the nerve of a category maps back to the category, and the class of an
edge given by a zero map factors through every object.
-/

universe u

open CategoryTheory Simplicial

namespace SSet

/-- The functor from the homotopy category of the nerve of a large category back to it. -/
noncomputable def nerveToCat (D : Type (u + 1)) [Category.{u} D] :
    ((truncation 2).obj (nerve D)).HomotopyCategory ⥤ D :=
  Truncated.HomotopyCategory.lift (fun x => nerveEquiv x)
    (fun e => nerve.homEquiv (SSet.Edge.ofTruncated e))
    (fun x => nerve.homEquiv_id x) (fun h => nerve.homEquiv_comp (SSet.Edge.CompStruct.ofTruncated h))

/-- The value of that functor at the class of an edge. -/
theorem nerveToCat_homMk {D : Type (u + 1)} [Category.{u} D] {v w : (nerve D) _⦋0⦌}
    (e : SSet.Edge v w) :
    (nerveToCat D).map (Truncated.HomotopyCategory.homMk e.toTruncated) = nerve.homEquiv e :=
  Category.id_comp _

/-- An edge of a nerve is given by a zero map when its map of the category is zero. -/
theorem hom_eq_zero_of_homEquiv_eq_zero {D : Type (u + 1)} [Category.{u} D]
    [Limits.HasZeroMorphisms D] {v w : (nerve D) _⦋0⦌} (e : SSet.Edge v w)
    (h : nerve.homEquiv e = 0) : (e.edge : ComposableArrows D 1).hom = 0 := by
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective v
  obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective w
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  exact (nerve.homEquiv_edgeMk f).symm.trans h

/-- The class of an edge of a nerve given by a zero map factors through each object. -/
theorem exists_eq_comp_of_hom_eq_zero {D : Type (u + 1)} [Category.{u} D]
    [Limits.HasZeroMorphisms D] (Z : D) {v w : (nerve D) _⦋0⦌} (e : SSet.Edge v w)
    (he : (e.edge : ComposableArrows D 1).hom = 0) :
    ∃ (a : hoObj v ⟶ hoObj (nerveEquiv.symm Z)) (b : hoObj (nerveEquiv.symm Z) ⟶ hoObj w),
      Truncated.HomotopyCategory.homMk e.toTruncated = a ≫ b := by
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective v
  obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective w
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  refine ⟨Truncated.HomotopyCategory.homMk (nerve.edgeMk (0 : X ⟶ Z)).toTruncated,
    Truncated.HomotopyCategory.homMk (nerve.edgeMk (0 : Z ⟶ Y)).toTruncated, ?_⟩
  have hf : f = 0 := he
  exact (Truncated.HomotopyCategory.homMk_comp_homMk
    ((nerve.nonempty_compStruct_iff _ _ f).2
      (Limits.zero_comp.trans hf.symm)).some.toTruncated).symm

end SSet
