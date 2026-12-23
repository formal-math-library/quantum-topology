import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.AffineProjection
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.InfinityCat.Operators.TensorRight
import Canon.Lemmas.InfinityCat.Operators.ZeroColours
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.SheafClass

/-!
# Classes of sheaves and objects of the monoidal homotopy category

Quasi-coherent sheaves on a prestack are the objects of a monoidal homotopy category. Pullback and
tensor products of sheaves and of such objects have the same classes, and tensoring with an object
keeps zero objects.

This file needs only the monoidal structure of the sheaves on a prestack.

## Main results

* `SatakeTheory.CoarseFunctor.toSkeleton_pullbackColourMap`
* `SatakeTheory.CoarseFunctor.sheafClass_tensorProduct`
* `SatakeTheory.CoarseFunctor.isZero_tensor_qcoh`
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory
  InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.PerfectStacks

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Y : Prestack k}

variable [Quasicategory (DGAlgebra k)] (hq : IsCoCartesianFamily (moduleFamilyProj k))

include hq in
/-- Pullback of sheaves along an isomorphism of prestacks is an equivalence. -/
theorem isEquivalence_underlyingPullback_of_isIso (f : X ⟶ Y) [IsIso f] :
    InfinityCat.IsEquivalence (underlyingPullback f) := by
  have : Quasicategory (QCoh Y : SSet.{u + 1}) := (underlyingQCat (qcohMonoidal hq Y)).property
  have : IsIso (underlyingPullback f) := ⟨underlyingPullback (inv f),
    by rw [← underlyingPullback_comp, IsIso.inv_hom_id, underlyingPullback_id],
    by rw [← underlyingPullback_comp, IsIso.hom_inv_id, underlyingPullback_id]⟩
  exact isEquivalence_of_isIso _

/-- The class of the pullback of an object of the monoidal homotopy category. -/
theorem toSkeleton_pullbackColourMap (f : X ⟶ Y)
    (A : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq Y))) :
    toSkeleton ((pullbackColourMap hq f).obj A) = pullbackClass f (toSkeleton A) := by
  obtain ⟨a, ⟨i⟩⟩ := exists_iso_colourAt (C := qcohMonoidal hq Y) A
  refine (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨(pullbackColourMap hq f).mapIso i.symm ≪≫
    (underlyingToColoursIso (C := qcohMonoidal hq Y) (D := qcohMonoidal hq X)
      (isSymMonFunctor_pullback hq f)).app (hoObj a)⟩).trans ?_
  exact (pullbackClass_sheafClass f a).symm.trans
    (congrArg _ (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨i⟩))

/-- The class of a value of the tensor product is the product of the classes. -/
theorem sheafClass_tensorProduct
    {T : (QCoh Y : SSet.{u + 1}) ⊗ (QCoh Y : SSet.{u + 1}) ⟶ (QCoh Y : SSet.{u + 1})}
    (hT : (qcohMonoidal hq Y).IsTensorProduct T) (x y : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    sheafClass (T.app (op ⦋0⦌) (x, y)) = sheafClass x * sheafClass y := by
  obtain ⟨i⟩ := nonempty_tensor_objColour_iso (C := qcohMonoidal hq Y) hT (fst _ _) (snd _ _)
    ((x, y) : ((QCoh Y : SSet.{u + 1}) ⊗ (QCoh Y : SSet.{u + 1})) _⦋0⦌)
  rw [lift_fst_snd, Category.id_comp] at i
  exact sheafClass_eq_mul_iff.2 ⟨i.symm⟩

/-- Tensoring keeps zero objects. -/
theorem isZero_tensor_qcoh (A : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq Y)))
    {B : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq Y))} (hB : IsZero B) :
    IsZero (A ⊗ B) := by
  have : Quasicategory (underlyingSSet (qcohMonoidal hq Y)) :=
    (underlyingQCat (qcohMonoidal hq Y)).property
  obtain ⟨a, ⟨i⟩⟩ := exists_iso_colourAt (C := qcohMonoidal hq Y) A
  obtain ⟨b, ⟨j⟩⟩ := exists_iso_colourAt (C := qcohMonoidal hq Y) B
  obtain ⟨T, hT⟩ := exists_tensorProduct (qcohMonoidal hq Y)
  obtain ⟨e⟩ := nonempty_tensorRight_iso hT a
  have h₀ := (isStableCategory_qcoh Y).exists_zero
  have hb := isZeroVertex_app_of_preservesSmallColimits
    ((preservesColimitsInEachVariable_qcoh_of_field hq Y hT).1 a) h₀
    (isZeroVertex_of_isZero_objColour h₀ (hB.of_iso j))
  exact ((isZero_objColour hb).of_iso (e.app (hoObj b))).of_iso
    (β_ A B ≪≫ (j.symm ⊗ᵢ i.symm))

end SatakeTheory.CoarseFunctor
