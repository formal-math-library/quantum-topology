import Canon.Lemmas.CategoryTheory.Monoidal.StrictPullback
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.TriangulatedColours
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours

/-!
# Pullbacks of sheaves as monoidal functors

Over a field of characteristic zero the monoidal homotopy categories of quasi-coherent sheaves on
prestacks have pullback functors, which are symmetric monoidal and strictly compatible with
composition.

## Main definitions

* `SatakeTheory.CoarseFunctor.colourPullbacks`: the pullback functors.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack InfinityCat InfinityCat.Operators
open InfinityCat.SymmetricMonoidalInfinityCategory LanglandsSpectral.RankOne

noncomputable section

namespace SatakeTheory.CoarseFunctor

section

variable {C D E : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
  {g : D.total ⟶ E.total} {h : C.total ⟶ E.total} (hf : IsSymmetricMonoidalFunctor C D f)
  (hg : IsSymmetricMonoidalFunctor D E g) (hh : IsSymmetricMonoidalFunctor C E h)

theorem colourMap_comp (e : f ≫ g = h) : colourMap hf ⋙ colourMap hg = colourMap hh := by
  subst e
  exact Functor.ext_of_iso (colourMapComp hf hg hh rfl) (fun _ => rfl)
    (colourMapComp_app hf hg hh)

theorem isMonoidal_colourMap_comp (e : f ≫ g = h) :
    NatTrans.IsMonoidal (eqToHom (colourMap_comp hf hg hh e)) := by
  subst e
  have h : eqToHom (colourMap_comp hf hg hh rfl) = (colourMapComp hf hg hh rfl).hom := by
    ext x
    rw [eqToHom_app, colourMapComp_app]
    rfl
  rw [h, colourMapComp, Iso.trans_hom, Iso.symm_hom]
  infer_instance

end

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))

section

variable {X Y Z : Prestack k} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}

theorem pullbackColourMap_comp (w : f ≫ g = h) :
    pullbackColourMap hm g ⋙ pullbackColourMap hm f = pullbackColourMap hm h :=
  colourMap_comp (C := qcohMonoidal hm Z) (D := qcohMonoidal hm Y) (E := qcohMonoidal hm X)
    (isSymMonFunctor_pullback hm g) (isSymMonFunctor_pullback hm f) (isSymMonFunctor_pullback hm h)
    ((pullback_comp f g).symm.trans (congrArg Prestack.pullback w))

theorem isMonoidal_pullbackColourMap_comp (w : f ≫ g = h) :
    NatTrans.IsMonoidal (eqToHom (pullbackColourMap_comp hm w)) :=
  isMonoidal_colourMap_comp (C := qcohMonoidal hm Z) (D := qcohMonoidal hm Y)
    (E := qcohMonoidal hm X) (isSymMonFunctor_pullback hm g) (isSymMonFunctor_pullback hm f)
    (isSymMonFunctor_pullback hm h) ((pullback_comp f g).symm.trans (congrArg Prestack.pullback w))

end

theorem isEquivalence_pullbackColourMap_id (X : Prestack k) :
    (pullbackColourMap hm (𝟙 X)).IsEquivalence :=
  have ⟨i, _⟩ := LanglandsSpectral.exists_colourPullback_id (Category.id_comp (𝟙 X))
  (CategoryTheory.Equivalence.mk _ _ i.symm i).isEquivalence_functor

/-- The pullback functors of the monoidal homotopy categories of sheaves. -/
def colourPullbacks : TensorPullback (ColoursQCoh hm) :=
  .ofStrict (pullbackColourMap hm) (pullbackColourMap_comp hm)
    (isMonoidal_pullbackColourMap_comp hm) (isEquivalence_pullbackColourMap_id hm)

theorem isStrict_colourPullbacks : (colourPullbacks hm).IsStrict :=
  TensorPullback.isStrict_ofStrict _ _ _ _

end SatakeTheory.CoarseFunctor

end
