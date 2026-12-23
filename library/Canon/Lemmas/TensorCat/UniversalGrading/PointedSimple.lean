/-
The simple objects of the maximal pointed subcategory.
-/
import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.Lemmas.TensorCat.InvertibleSimple
import Canon.Lemmas.TensorCat.SimpleClassSubcategory
import Canon.Lemmas.TensorCat.Subcategory
import Canon.TensorCat.MaximalPointed

/-!
# The simple objects of the maximal pointed subcategory

* `TensorCat.maximalPointedSubcategory_iff_isInvertible`: in a fusion category over an
  algebraically closed field, a simple object lies in the maximal pointed subcategory exactly
  when it is invertible.

The simple objects with invertible class span a fusion subcategory, since invertible objects are
simple and a tensor product of two of them is invertible; it contains every invertible object.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- A simple object of a fusion category lies in the maximal pointed subcategory exactly when it
is invertible. -/
theorem maximalPointedSubcategory_iff_isInvertible (X : C) [Simple X] :
    maximalPointedSubcategory k C X ↔ IsInvertible X := by
  refine ⟨fun h => ?_, fun h P _ hP => hP _ h⟩
  let := IsLocallyFinite.toAbelian k C
  have := fun Y Z : C => IsLocallyFinite.finite_hom (k := k) Y Z
  have hsimple : ∀ Y : C, IsInvertible Y → Simple Y := fun Y hY => by
    have := IsFusion.simple_unit k C
    have := hY.simple_tensor_left k (𝟙_ C)
    exact Simple.of_iso (ρ_ Y).symm
  have : IsThickMonoidal (ofSimpleClasses {a : SimpleClass C | IsInvertible a.out}) := by
    refine isThickMonoidal_ofSimpleClasses k _ ?_ fun i j l hi hj hl => ?_
    · obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
      exact IsInvertible.unit.of_iso e.symm
    · have := hsimple _ (hi.tensor hj)
      obtain ⟨g, hg⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero hl)
      have := isIso_of_hom_simple hg
      exact (hi.tensor hj).of_iso (asIso g).symm
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  have hmem : ofSimpleClasses {a : SimpleClass C | IsInvertible a.out} X := by
    refine h _ (IsThickMonoidal.isFusionSubcategory k _) ?_
    rintro Y hY a ⟨f, hf⟩
    have := hsimple Y hY
    have := isIso_of_hom_simple hf
    exact hY.of_iso (asIso f).symm
  refine IsInvertible.of_iso (hmem (SimpleClass.mk X) ⟨e.hom, fun h0 => id_nonzero X ?_⟩) e
  rw [← e.inv_hom_id, h0, comp_zero]

end TensorCat
