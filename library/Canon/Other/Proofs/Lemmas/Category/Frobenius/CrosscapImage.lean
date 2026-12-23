import Canon.Other.Proofs.Lemmas.Category.Frobenius.CrosscapMap
import Canon.Other.Proofs.Lemmas.Category.Frobenius.NormalForm.Map

/-!
# Operations, involution and crosscap at the image of a functor

A monoidal functor compares an object with its image, carrying the induced operations, involution
and crosscap. Along a comparison the separation of closed surfaces at the second object passes to
the first. Along a braided functor every composite of the induced operations, involution and
crosscap is the image of a composite.

## Main results

* `FrobeniusWord.crosscapComparison_obj`: an object compares with its image.
* `FrobeniusWord.CrosscapComparison.isSeparating`: separation is reflected.
* `FrobeniusWord.IsCrosscapHom.exists_map`: composites at the image are images of composites.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj CategoryTheory.Obj
open CategoryTheory.Functor.OplaxMonoidal (δ)

namespace Canon.FrobeniusWord

universe v v' u u'

attribute [local instance] CategoryTheory.Functor.obj.instComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D] {F : C ⥤ D} {A : C} [MonObj A] [ComonObj A] {φ : A ⟶ A} {θ : 𝟙_ C ⟶ A}

section

variable [F.Monoidal]

/-- An object compares with its image, with the induced operations. -/
theorem crosscapComparison_obj (F : C ⥤ D) [F.Monoidal] (φ : A ⟶ A) (θ : 𝟙_ C ⟶ A) :
    CrosscapComparison F (Iso.refl (F.obj A)) φ θ (F.map φ)
      (Functor.LaxMonoidal.ε F ≫ F.map θ) where
  one := by simp
  mul := by simp
  comul := by simp
  counit := by simp
  involution := by simp
  crosscap := by simp

omit [MonObj A] [ComonObj A] in
/-- Through the identity of the image, the maps of powers are the identifications of powers. -/
theorem powMap_refl : ∀ n, powMap F (Iso.refl (F.obj A)) n = (tensorPowMapIso F A n).hom
  | 0 => rfl
  | n + 1 => by
    rw [powMap, powMap_refl n, Iso.refl_hom, id_tensorHom]
    rfl

/-- If closed surfaces are separated at the second object, they are at the first. -/
theorem CrosscapComparison.isSeparating {B : D} [MonObj B] [ComonObj B] {i : F.obj A ≅ B}
    {φ' : B ⟶ B} {θ' : 𝟙_ D ⟶ B} (h : CrosscapComparison F i φ θ φ' θ')
    (hsep : IsSeparating θ') : IsSeparating θ := fun m m' hm ↦ hsep m m' <| by
  have := isIso_powMap (F := F) (i := i) 0
  rw [← cancel_epi (powMap F i 0), ← h.map_scalarState, hm, h.map_scalarState]

end

/-- A composite of the induced operations, involution and crosscap at the image is the image of a
composite. -/
theorem IsCrosscapHom.exists_map [SymmetricCategory C] [SymmetricCategory D] [F.Braided] {a b : ℕ}
    {y : tensorPow (F.obj A) a ⟶ tensorPow (F.obj A) b}
    (hy : IsCrosscapHom (F.map φ) (Functor.LaxMonoidal.ε F ≫ F.map θ) y) :
    ∃ x, IsCrosscapHom φ θ x ∧
      F.map x ≫ (tensorPowMapIso F A b).hom = (tensorPowMapIso F A a).hom ≫ y := by
  induction hy with
  | word w => exact ⟨_, .word w, map_eval w⟩
  | involution n =>
    refine ⟨_, .involution n, ?_⟩
    rw [← powMap_refl]
    exact powMap_mapHead (i := Iso.refl (F.obj A)) (by simp) n
  | crosscap n =>
    refine ⟨_, .crosscap n, ?_⟩
    rw [← powMap_refl, ← powMap_refl]
    exact powMap_consState (i := Iso.refl (F.obj A)) (by simp) n
  | comp _ _ ih ih' =>
    obtain ⟨x, hx, hx'⟩ := ih
    obtain ⟨z, hz, hz'⟩ := ih'
    exact ⟨x ≫ z, hx.comp hz, by rw [Functor.map_comp, Category.assoc, hz', reassoc_of% hx']⟩

end Canon.FrobeniusWord
