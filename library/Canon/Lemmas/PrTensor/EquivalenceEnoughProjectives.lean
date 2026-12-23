/-
Enough compact projectives passes along equivalences of bimodule categories.
-/
import Canon.Lemmas.PrTensor.CompactGenerators
import Canon.PrTensor.Bimodule
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Compact projective objects and equivalences

* `PrTensorLemmas.isCompactProjective_obj_of_isEquivalence`: a linear equivalence of
  categories carries compact projective objects to compact projective objects.
* `PrTensorLemmas.hasEnoughCompactProjectives_of_isEquivalence`: the target of a linear
  equivalence has enough compact projectives when the source has.
* `PrTensorLemmas.hasEnoughCompactProjectives_of_equivalence`: a bimodule category equivalent,
  in the bicategory of bimodule categories, to one with enough compact projectives has them.
-/

universe u

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits Opposite PrTensor

variable (k : Type u) [Field k]
variable {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A]
variable {B : Type (u + 1)} [Category.{u} B] [Preadditive B] [Linear k B]

/-- A linear equivalence of categories carries compact projective objects to compact
projective objects. -/
theorem isCompactProjective_obj_of_isEquivalence (F : A ⥤ B) [F.IsEquivalence] [F.Additive]
    [F.Linear k] {c : A} (hc : IsCompactProjective k c) : IsCompactProjective k (F.obj c) := by
  unfold IsCompactProjective at hc ⊢
  let i : (linearCoyoneda k A).obj (op c) ≅ F ⋙ (linearCoyoneda k B).obj (op (F.obj c)) :=
    NatIso.ofComponents (fun x => LinearEquiv.toModuleIso
      (LinearEquiv.ofBijective (F.mapLinearMap k : (c ⟶ x) →ₗ[k] (F.obj c ⟶ F.obj x))
        ⟨F.map_injective, F.map_surjective⟩))
      (fun {x y} f => by ext g; exact F.map_comp g f)
  exact preservesColimits_of_natIso (Functor.isoWhiskerLeft F.inv i ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight F.asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _)

/-- The target of a linear equivalence has enough compact projectives when the source has. -/
theorem hasEnoughCompactProjectives_of_isEquivalence (F : A ⥤ B) [F.IsEquivalence]
    [F.Additive] [F.Linear k] (h : HasEnoughCompactProjectives k A) :
    HasEnoughCompactProjectives k B := by
  obtain ⟨hA, ι, G, hG, hgen⟩ := h
  refine ⟨Adjunction.has_colimits_of_equivalence F.inv, ι, fun i => F.obj (G i),
    fun i => isCompactProjective_obj_of_isEquivalence k F (hG i), top_unique fun b _ => ?_⟩
  refine ObjectProperty.prop_of_iso _ (F.objObjPreimageIso b)
    (colimitsClosure_map F (fun a ha => ?_) (hgen.ge _ trivial : _))
  obtain ⟨i⟩ := ha
  exact ObjectProperty.colimitsClosure.of_mem _ (ObjectProperty.ofObj_apply _ i)

variable {k}

/-- The functor of an equivalence of bimodule categories is an equivalence of categories. -/
theorem isEquivalence_bimodCatB {C D : TensCat k} {M N : BimodCatB C D}
    (e : Bicategory.Equivalence M N) :
    e.hom.toBimoduleFunctor.toFunctor.IsEquivalence :=
  (CategoryTheory.Equivalence.mk e.hom.toBimoduleFunctor.toFunctor
    e.inv.toBimoduleFunctor.toFunctor
    { hom := e.unit.hom.1
      inv := e.unit.inv.1
      hom_inv_id := congrArg Subtype.val e.unit.hom_inv_id
      inv_hom_id := congrArg Subtype.val e.unit.inv_hom_id }
    { hom := e.counit.hom.1
      inv := e.counit.inv.1
      hom_inv_id := congrArg Subtype.val e.counit.hom_inv_id
      inv_hom_id := congrArg Subtype.val e.counit.inv_hom_id }).isEquivalence_functor

/-- The functor of the inverse of an equivalence of bimodule categories is an equivalence of
categories. -/
theorem isEquivalence_bimodCatB_inv {C D : TensCat k} {M N : BimodCatB C D}
    (e : Bicategory.Equivalence M N) :
    e.inv.toBimoduleFunctor.toFunctor.IsEquivalence :=
  (CategoryTheory.Equivalence.mk e.inv.toBimoduleFunctor.toFunctor
    e.hom.toBimoduleFunctor.toFunctor
    { hom := e.counit.inv.1
      inv := e.counit.hom.1
      hom_inv_id := congrArg Subtype.val e.counit.inv_hom_id
      inv_hom_id := congrArg Subtype.val e.counit.hom_inv_id }
    { hom := e.unit.inv.1
      inv := e.unit.hom.1
      hom_inv_id := congrArg Subtype.val e.unit.inv_hom_id
      inv_hom_id := congrArg Subtype.val e.unit.hom_inv_id }).isEquivalence_functor

/-- A bimodule category equivalent to one with enough compact projectives has enough compact
projectives. -/
theorem hasEnoughCompactProjectives_of_equivalence {C D : TensCat k} {M N : BimodCatB C D}
    (e : Bicategory.Equivalence M N) (h : HasEnoughCompactProjectives k M.carrier) :
    HasEnoughCompactProjectives k N.carrier :=
  have := isEquivalence_bimodCatB e
  have := e.hom.toBimoduleFunctor.isRightExactLinear.1
  have := e.hom.toBimoduleFunctor.isRightExactLinear.2.1
  hasEnoughCompactProjectives_of_isEquivalence k e.hom.toBimoduleFunctor.toFunctor h

end PrTensorLemmas
