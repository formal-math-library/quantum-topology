/-
The cocompletion of a braided abelian category with duals exists.
-/
import Canon.Lemmas.CategoryTheory.IndExtensionBifunctor
import Canon.Lemmas.CategoryTheory.IndExtensionBraided
import Canon.Lemmas.PrTensor.IndObjects
import Canon.TensorCat.TwoModular
import Mathlib.CategoryTheory.Abelian.Indization
import Mathlib.CategoryTheory.Abelian.Transfer

/-!
# Existence of the cocompletion

The category of ind-objects of an essentially small abelian braided category `C` with duals is its
cocompletion in the sense of `TensorCat.IsCocompletion`.

## Main results

* `TensorCat.exists_isCocompletion`
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

/-- **Existence of the cocompletion**: every essentially small abelian braided category with duals
has a cocompletion. -/
theorem exists_isCocompletion {C : Type u} [Category.{v} C] [EssentiallySmall.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [Abelian C] :
    ∃ (D : Type (v + 1)) (_ : Category.{v} D) (_ : MonoidalCategory D) (_ : Abelian D) (ι : C ⥤ D)
      (_ : ι.Monoidal), IsCocompletion ι := by
  let e : C ≌ SmallModel.{v} C := equivSmallModel C
  let _ : Preadditive (SmallModel.{v} C) := .ofFullyFaithful e.fullyFaithfulInverse
  have : HasFiniteProducts (SmallModel.{v} C) :=
    ⟨fun n => Adjunction.hasLimitsOfShape_of_equivalence e.inverse⟩
  let _ : Abelian (SmallModel.{v} C) := abelianOfEquivalence e.inverse
  let ι : C ⥤ Ind (SmallModel.{v} C) := e.functor ⋙ Ind.yoneda
  have : PreservesFiniteColimits ι := comp_preservesFiniteColimits _ _
  have hd (M : Ind (SmallModel.{v} C)) : ∃ (J : Type v) (_ : SmallCategory J) (_ : IsFiltered J)
      (F : J ⥤ C) (c : Cocone (F ⋙ ι)), c.pt = M ∧ Nonempty (IsColimit c) := by
    obtain ⟨J, _, _, F, c, ⟨hc⟩, ⟨i⟩⟩ := PrTensorLemmas.exists_isColimit_indYoneda M
    let a : (F ⋙ e.inverse) ⋙ ι ≅ F ⋙ Ind.yoneda :=
      Functor.isoWhiskerLeft F (e.invFunIdAssoc Ind.yoneda)
    exact ⟨J, inferInstance, inferInstance, F ⋙ e.inverse,
      (Cocone.precompose a.hom).obj (c.extend i.hom), rfl,
      ⟨(IsColimit.precomposeHomEquiv a _).symm (hc.extendIso i.hom)⟩⟩
  have hp (X : C) : IsFinitelyPresentable.{v} (ι.obj X) :=
    PrTensorLemmas.isFinitelyPresentable_indYoneda_obj _
  have h0 (X : C) : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    (tensorLeftAdjunction (ᘁX) X).leftAdjoint_preservesColimits
  have h1 (X : C) : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    (tensorRightAdjunction X (Xᘁ)).leftAdjoint_preservesColimits
  obtain ⟨T, hT, hT', m, hm⟩ := IndExtension.exists_bifunctor hd hp fun G _ => by
    have := comp_preservesFiniteColimits e.inverse G
    obtain ⟨L, hL, ⟨i⟩⟩ := IndExtension.exists_isLeftAdjoint (e.inverse ⋙ G)
    exact ⟨L, hL, ⟨Functor.isoWhiskerLeft e.functor i ≪≫ e.funInvIdAssoc G⟩⟩
  obtain ⟨_, _, ⟨t⟩⟩ := IndExtension.exists_monoidalCategory hd hp hT hT' hm
  have hl (M : Ind (SmallModel.{v} C)) : PreservesColimitsOfSize.{v, v} (tensorLeft M) :=
    have := hT M
    preservesColimits_of_natIso (t.app M).symm
  have hr (M : Ind (SmallModel.{v} C)) : PreservesColimitsOfSize.{v, v} (tensorRight M) :=
    have : PreservesColimitsOfSize.{v, v} (((flipFunctor _ _ _).obj T).obj M) := hT' M
    preservesColimits_of_natIso (((flipFunctor _ _ _).mapIso t).app M).symm
  exact ⟨_, inferInstance, inferInstance, inferInstance, ι, inferInstance, {
    full := inferInstance
    faithful := inferInstance
    preservesFiniteColimits := inferInstance
    hasColimits := inferInstance
    isFinitelyPresentable := hp
    exists_filtered_colimit := hd
    preservesColimits_tensorLeft := hl
    preservesColimits_tensorRight := hr
    exists_braiding := IndExtension.exists_braiding hd hp }⟩

end TensorCat
