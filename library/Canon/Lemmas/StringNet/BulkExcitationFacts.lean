/-
Merging of points on the circle, and abelianness of the category of bulk excitations.
-/
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.TensorCat.TubeCenterEquivalence
import Canon.Lemmas.TensorCat.TubeNetIso
import Canon.StringNet.BulkExcitation
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Idempotents.Biproducts

/-!
# Facts about bulk excitations

* `StringNet.tubeObjIso`: families of points whose colours have isomorphic tensor products are
  isomorphic in the tube category; so two neighbouring points merge into one
  (`StringNet.nonempty_merge_iso`).
* `StringNet.exists_abelian_bulkExcitation`: the completion of the tube category is abelian.
-/

universe w v u

noncomputable section

namespace StringNet

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- Families of points whose colours have isomorphic tensor products are isomorphic in the tube
category, by the nets with no strand across the radius. -/
def tubeObjIso {L L' : List C}
    (i : Autonomous.listObj (fun X : C => X) L ≅ Autonomous.listObj (fun X : C => X) L') :
    TubeCat.obj k L ≅ TubeCat.obj k L' where
  hom := Tube.ofHom k i.hom
  inv := Tube.ofHom k i.inv
  hom_inv_id := (Tube.ofHom_comp k i.hom i.inv).trans (by rw [i.hom_inv_id, Tube.ofHom_id]; rfl)
  inv_hom_id := (Tube.ofHom_comp k i.inv i.hom).trans (by rw [i.inv_hom_id, Tube.ofHom_id]; rfl)

/-- Two neighbouring points merge into one coloured by the product of their colours. -/
theorem nonempty_merge_iso (x y : C) (L : List C) :
    Nonempty (TubeCat.obj k (x :: y :: L) ≅ TubeCat.obj k ((x ⊗ y) :: L)) :=
  ⟨tubeObjIso k (α_ x y _).symm⟩

/-- A point with the unit colour may be left out. -/
theorem nonempty_unit_point_iso (L : List C) :
    Nonempty (TubeCat.obj k (𝟙_ C :: L) ≅ TubeCat.obj k L) :=
  ⟨tubeObjIso k (λ_ _)⟩

variable (C)

/-- The category of bulk excitations is abelian. -/
theorem exists_abelian_bulkExcitation :
    ∃ a : Abelian (Idempotents.Karoubi (Mat_ (TubeCat k C))),
      a.toPreadditive =
        (inferInstance : Preadditive (Idempotents.Karoubi (Mat_ (TubeCat k C)))) := by
  obtain ⟨e, -⟩ := TubeCat.exists_karoubi_mat_equivalence k C
  have := DrinfeldCenter.isFusion_of_isFusion_of_charZero (C := C) k
  have : HasFiniteBiproducts (Idempotents.Karoubi (Mat_ (TubeCat k C))) :=
    Idempotents.Karoubi.karoubi_hasFiniteBiproducts
  obtain ⟨_, -⟩ := IsLocallyFinite.abelian k (C := DrinfeldCenter C)
  exact ⟨abelianOfEquivalence e.functor, rfl⟩

end StringNet
