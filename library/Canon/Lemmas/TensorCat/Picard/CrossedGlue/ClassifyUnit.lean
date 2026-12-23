/-
The unit of the Picard 2-group in an extension with central structure.
-/
import Canon.Lemmas.TensorCat.GradedExtension.Classify.Based
import Canon.Lemmas.TensorCat.GradedExtension.ComparisonInduced
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ClassifyFrame

/-!
# The unit frame

The identity of `C` followed by the identification with the trivial component is a frame of the
module category `C`, and its comparison with itself is the braiding followed by the tensorator.

* `TensorCat.SemisimpleModuleCat.isInducedIso_selfToRegular_swap`: the braiding identifies the
  exchanged product `C ⊠_C C = C` with the tensor product.
* `TensorCat.GradedExtension.CentralStructure.unitFrame`: the frame, with `unitComparison` and
  `assocIso_unitComparison`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear Functor.LaxMonoidal Functor.OplaxMonoidal

universe w t

namespace SemisimpleModuleCat

variable {k : Type w} [Field k] (C : FinTensorCat.{w, w, w + 1} k) [BraidedCategory C.carrier]
  [IsSemisimple C.carrier]

/-- The identity of `C`, from the bimodule category of the reversed braiding to the regular one. -/
abbrev revSelfToRegular : (self C).revBimod ⟶ FinBimodCat.regular C :=
  @selfToRegular k _ C (reverseBraiding C.carrier) _

/-- The braiding `v ⊗ u ≅ u ⊗ v`, between the exchanged product and the tensor product. -/
def swapBraiding (u v : (self C).revBimod.carrier) :
    (revSelfToRegular C).toFunctor.obj
        (((swapComposite (selfComposite (self C))).functor.functor.obj u).obj v) ≅
      ((FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)).functor.functor.obj
        ((revSelfToRegular C).toFunctor.obj u)).obj ((revSelfToRegular C).toFunctor.obj v) :=
  selfBraiding C (v : C.carrier) (u : C.carrier)

theorem isInducedIso_selfToRegular_swap :
    (swapComposite (selfComposite (self C))).IsInducedIso
      (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)) (revSelfToRegular C)
      (revSelfToRegular C) (revSelfToRegular C) (swapBraiding C) := by
  refine ⟨fun {u u'} {v v'} f g => ?_, fun (u : C.carrier) (b : C.carrier) (v : C.carrier) => ?_,
    fun (a : C.carrier) (u : C.carrier) (v : C.carrier) => ?_,
    fun (u : C.carrier) (v : C.carrier) (d : C.carrier) => ?_⟩
  · have key : ∀ {x x' y y' : C.carrier} (f : x ⟶ x') (g : y ⟶ y'),
        (y ◁ f ≫ g ▷ x') ≫ (β_ y' x').hom = (β_ y x).hom ≫ f ▷ y ≫ x' ◁ g := by
      intro x x' y y' f g
      simp
    exact key f g
  · change ((α_ v b u).inv ≫ (β_ v b).hom ▷ u) ≫ (β_ (b ⊗ v) u).hom ≫ u ◁ 𝟙 (b ⊗ v) =
      (β_ v (b ⊗ u)).hom ≫ (β_ b u).hom ▷ v ≫ (α_ u b v).hom
    simp [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
  · change (((α_ v a u).inv ≫ (β_ v a).hom ▷ u) ≫ (α_ a v u).hom) ≫ 𝟙 _ ≫ a ◁ (β_ v u).hom =
      (β_ v (a ⊗ u)).hom ≫ 𝟙 (a ⊗ u) ▷ v ≫ (α_ a u v).hom
    simp [BraidedCategory.braiding_tensor_right_hom]
  · change (α_ d v u).hom ≫ (β_ d (v ⊗ u)).hom ≫ (β_ v u).hom ▷ d =
      (β_ (d ⊗ v) u).hom ≫ u ◁ (β_ d v).hom ≫ (α_ u v d).inv
    rw [← cancel_epi (α_ d v u).inv, ← cancel_mono (α_ u v d).hom]
    simpa [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
      using BraidedCategory.yang_baxter d v u

end SemisimpleModuleCat

namespace GradedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  [IsSemisimple C.carrier] {G : Type t} [Group G] {E : GradedExtension C G}

open SemisimpleModuleCat

instance full_revUnitMap : (intoTotal (revSelfToRegular C ≫ E.unitMap)).Full :=
  inferInstanceAs (intoTotal E.unitMap).Full

instance faithful_revUnitMap : (intoTotal (revSelfToRegular C ≫ E.unitMap)).Faithful :=
  inferInstanceAs (intoTotal E.unitMap).Faithful

namespace CentralStructure

/-- The identification of `C` with the trivial component, as a frame. -/
abbrev unitFrame (_ : E.CentralStructure) : (self C).revBimod ⟶ E.toBimod :=
  revSelfToRegular C ≫ E.unitMap

variable (κ : E.CentralStructure)

theorem isFrame_unitFrame : κ.IsFrame κ.unitFrame := fun (m : C.carrier) (b : C.carrier) => by
  change E.incl.map (β_ b m).hom ≫ rightLineator E.unitMap m b =
    (E.incl.map (𝟙 (b ⊗ m)) ≫ leftLineator E.unitMap b m) ≫ (κ.move b (E.incl.obj m)).hom
  erw [leftLineator_unitMap, rightLineator_unitMap, κ.move_incl]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Functor.Monoidal.δ_μ_assoc]
  rfl

/-- The braiding followed by the tensorator compares the product `C ⊠_C C = C` with the tensor
product. -/
def unitComparison : Comparison (swapComposite (selfComposite (self C))) κ.unitFrame κ.unitFrame
    κ.unitFrame :=
  E.unitComparison.precomp (isInducedIso_selfToRegular_swap C)

theorem assocIso_unitComparison :
    Comparison.assocIso κ.unitComparison κ.unitComparison κ.unitComparison κ.unitComparison =
      swapAssocIso (selfAssocIso C) :=
  BimodClass.AssocIso.ext' fun (u : C.carrier) (v : C.carrier) (x : C.carrier) => by
    have : (revSelfToRegular C).toFunctor.Faithful := inferInstanceAs (𝟭 C.carrier).Faithful
    refine (Comparison.assocMap_precomp_eq_smul (r := 1)
      (f := (α_ x v u).inv) _ _ _ _ _ _ _ _ ?_).trans (one_smul k _)
    have h := congrArg (fun a => (a.iso u v x).hom) E.assocIso_unitComparison
    erw [h, one_smul]
    change (β_ x (v ⊗ u)).hom ≫ (β_ v u).hom ▷ x ≫ (α_ u v x).hom =
      (α_ x v u).inv ≫ (β_ (x ⊗ v) u).hom ≫ u ◁ (β_ x v).hom
    simpa [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
      using BraidedCategory.yang_baxter x v u

end CentralStructure

end GradedExtension

end TensorCat

end
