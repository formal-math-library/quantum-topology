import Canon.Lemmas.TensorCat.SimpleClassSubcategory
import Canon.Lemmas.TensorCat.Subcategory

/-!
# Fusion subcategories and their simple objects

* `TensorCat.IsFusionSubcategory.le_of_forall_simple`: inclusions are seen on simple objects.
* `TensorCat.exists_isFusionSubcategory_of_simples`: a class of simple objects that contains the
  unit and is closed under tensor products consists of the simple objects of a fusion subcategory.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

/-- A fusion subcategory is contained in another if its simple objects are. -/
theorem IsFusionSubcategory.le_of_forall_simple {K L : ObjectProperty C} [IsFusionSubcategory k K]
    [IsFusionSubcategory k L] (h : ∀ Z : C, Simple Z → K Z → L Z) : K ≤ L := fun Z hZ => by
  have := IsFusionSubcategory.isThickMonoidal k L
  have := IsLocallyFinite.hasFiniteBiproducts k C
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨i⟩⟩ := exists_bicone_simple k Z
  exact L.prop_of_iso i.symm (IsThickMonoidal.prop_of_bicone L b hb fun j => h _ (hS j)
    (K.prop_of_retract ⟨b.ι j ≫ i.inv, i.hom ≫ b.π j, by simp⟩ hZ))

/-- Simple objects closed under tensor products are the simple objects of a fusion subcategory. -/
theorem exists_isFusionSubcategory_of_simples (Q : ObjectProperty C) [Q.IsClosedUnderIsomorphisms]
    (h1 : Q (𝟙_ C)) (hQ : ∀ X Y : C, Simple X → Simple Y → Q X → Q Y → Simple (X ⊗ Y) ∧ Q (X ⊗ Y)) :
    ∃ K : ObjectProperty C, IsFusionSubcategory k K ∧ ∀ Z : C, Simple Z → (K Z ↔ Q Z) := by
  let _ := IsLocallyFinite.toAbelian k C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  let S : Set (SimpleClass C) := {a | Q a.out}
  have hS : IsThickMonoidal (ofSimpleClasses S) := by
    refine isThickMonoidal_ofSimpleClasses k _ ?_ fun i j l hi hj hl => ?_
    · obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
      exact Q.prop_of_iso e.symm h1
    · obtain ⟨hs, ht⟩ := hQ _ _ inferInstance inferInstance hi hj
      obtain ⟨g, hg⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero hl)
      have := isIso_of_hom_simple hg
      exact Q.prop_of_iso (asIso g).symm ht
  refine ⟨ofSimpleClasses S, IsThickMonoidal.isFusionSubcategory k _, fun Z hZ => ?_⟩
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso Z
  exact ((ofSimpleClasses S).prop_iff_of_iso e).symm.trans
    ((ofSimpleClasses_out_iff k S _).trans (Q.prop_iff_of_iso e))

end TensorCat
