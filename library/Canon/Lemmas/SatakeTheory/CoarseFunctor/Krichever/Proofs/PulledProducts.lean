import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ExteriorClasses

/-!
# Pullbacks of products of a bundle with crystals

Let `K` be a sheaf on `B` and consider the tuples of points of a curve with one entry.  The products
of crystals on these tuples with the value of `K` at the entry are sheaves on the prestack of tuples
with a map to `B` from the neighbourhood of the entry.  This file computes their pullbacks.

## Main results

* `SatakeTheory.CoarseFunctor.nonempty_pull_spreadFunctor_iso`
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  InfinityCat LanglandsSpectral.RankOne LanglandsStatement SatakeTheory.Tori

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {B : Prestack k} {ι : Type u} [Fintype ι] [Subsingleton ι] {i : ι} {Y Z : Prestack k} {f : Y ⟶ Z}
  {g : Z ⟶ spreadPrestack X B ι} {q : Y ⟶ tuplesDeRham X ι} {v : Y ⟶ B}

/-- **Pullbacks of products of a bundle with crystals** are products of the pullbacks. -/
theorem nonempty_pull_spreadFunctor_iso (hq : f ≫ g ≫ spreadProj X B ι = q)
    (hv : f ≫ g ≫ entryValue X B i = v) {K : ColoursQCoh hm B} {c : SheafClasses B}
    (hK : toSkeleton K = c) :
    Nonempty (spreadFunctor X (fun _ : ι => c) ⋙ (toColours hm _ ⋙ pullbackColourMap hm g) ⋙
        pullbackColourMap hm f ≅
      toColours hm _ ⋙ pullbackColourMap hm q ⋙ tensorLeft ((pullbackColourMap hm v).obj K)) := by
  let T {Y : Prestack k} := toColours hm Y
  let F {Y Z : Prestack k} (g : Y ⟶ Z) := pullbackColourMap hm g
  let p := spreadProj X B ι
  let V := (F (entryValue X B i)).obj K
  have hV : toSkeleton V = spreadClass X (fun _ : ι => c) := by
    rw [spreadClass, Fintype.prod_subsingleton _ i]
    exact (toSkeleton_colourPullback _ _).trans (congrArg _ hK)
  obtain ⟨t⟩ := nonempty_tensorClass_comp_toColours_iso V hV
  rw [← Category.assoc] at hq hv
  subst hq hv
  let a : sheafPullback p ⋙ T ≅ T ⋙ F p := toColoursPull hm p
  let b : F g ⋙ F f ≅ F (f ≫ g) := pullbackColourMapComp hm f g
  exact ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (sheafPullback p)
      (Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft T b) ≪≫
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight t (F (f ≫ g)) ≪≫
          Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft T
            (Functor.Monoidal.commTensorLeft (F (f ≫ g)) V).symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight a _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft T ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (pullbackColourMapComp hm (f ≫ g) p) _ ≪≫
          Functor.isoWhiskerLeft _
            ((tensoringLeft _).mapIso ((pullbackColourMapComp hm (f ≫ g) _).app K)))⟩

end SatakeTheory.CoarseFunctor
