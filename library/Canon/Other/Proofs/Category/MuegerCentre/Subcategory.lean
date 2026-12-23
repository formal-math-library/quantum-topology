import Canon.Other.Proofs.Category.Fusion.Subcategory
import Canon.Other.Proofs.Category.MuegerCentre
import Canon.Other.Proofs.Lemmas.Category.MuegerCentre
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# The centralizer of a tensor subcategory

In an abelian rigid braided category with biadditive tensor product the objects centralizing a
given class are closed under subobjects, quotients and finite direct sums, so the centralizer of a
tensor subcategory is again a tensor subcategory; in a fusion category it is a fusion subcategory.
-/

universe v u

namespace Canon

open CategoryTheory Limits MonoidalCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [BraidedCategory C] (K : ObjectProperty C)

instance : (centralizer K).IsClosedUnderSubobjects where
  prop_of_mono {X' X} f hf h Y hY := by
    have : (tensorLeft Y).IsRightAdjoint := (tensorLeftAdjunction Y Yᘁ).isRightAdjoint
    have : Mono (Y ◁ f) := inferInstanceAs (Mono ((tensorLeft Y).map f))
    refine Centralizes.symm ?_
    rw [Centralizes, ← cancel_mono (Y ◁ f), Category.id_comp, Category.assoc,
      ← Centralizes.whiskerLeft_comp_monodromy Y f,
      show (β_ Y X).hom ≫ (β_ X Y).hom = 𝟙 _ from (h Y hY).symm, Category.comp_id]

instance : (centralizer K).IsClosedUnderQuotients where
  prop_of_epi {X X'} f hf h Y hY := by
    refine Centralizes.symm ?_
    have : (tensorLeft Y).IsLeftAdjoint := (tensorLeftAdjunction (ᘁY) Y).isLeftAdjoint
    have : Epi (Y ◁ f) := inferInstanceAs (Epi ((tensorLeft Y).map f))
    rw [Centralizes, ← cancel_epi (Y ◁ f), Category.comp_id,
      Centralizes.whiskerLeft_comp_monodromy Y f, ← Category.assoc,
      show (β_ Y X).hom ≫ (β_ X Y).hom = 𝟙 _ from (h Y hY).symm, Category.id_comp]

omit [RigidCategory C] in
theorem centralizer_isClosedUnderFiniteProducts :
    (centralizer K).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := ⟨fun X hX => by
    obtain ⟨p, hp⟩ := hX
    have := Abelian.hasFiniteBiproducts (C := C)
    let e := IsLimit.conePointsIsoOfNatIso p.isLimit
      (biproduct.isLimit fun j => p.diag.obj ⟨j⟩) Discrete.natIsoFunctor
    have := Fintype.ofFinite J
    refine (centralizer K).prop_of_iso e.symm fun Y hY => ?_
    exact (Centralizes.of_isBilimit_right (biproduct.isBilimit _)
      fun j => (hp ⟨j⟩ Y hY).symm).symm⟩

instance : (centralizer K).IsClosedUnderFiniteProducts :=
  centralizer_isClosedUnderFiniteProducts K

namespace TensorSubcategory

/-- The centralizer of a tensor subcategory, as a tensor subcategory: the objects that centralize
all of its objects. For a fusion category it is a fusion subcategory.

-/
def centralizer (S : TensorSubcategory C) : TensorSubcategory C where
  prop := Canon.centralizer S.prop
  prop_unit := (Canon.centralizer S.prop).prop_unit
  prop_tensor _ _ := (Canon.centralizer S.prop).prop_tensor
  prop_rightDual _ := centralizer_rightDual S.prop
  prop_leftDual X h :=
    letI : ExactPairing X (ᘁX) := BraidedCategory.exactPairing_swap (ᘁX) X
    centralizer_exactPairing S.prop h
  isClosedUnderSubobjects := inferInstance
  isClosedUnderQuotients := inferInstance
  isClosedUnderFiniteProducts := inferInstance

@[simp]
theorem centralizer_prop (S : TensorSubcategory C) :
    S.centralizer.prop = Canon.centralizer S.prop :=
  rfl

end TensorSubcategory

end Canon
