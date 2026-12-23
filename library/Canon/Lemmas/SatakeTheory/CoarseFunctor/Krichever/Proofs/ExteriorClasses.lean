import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualisableDetection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ExteriorVectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.SheafWeights

/-!
# Tensor products with exterior products of colours

Let `v` be a family of classes of sheaves on `B`.  The exterior product of sheaves with these
classes is a sheaf on the spread of `B` over the tuples of points of a curve, and tensor products
with it are the functor of `v`.

## Main results

* `SatakeTheory.CoarseFunctor.nonempty_spreadFunctor_iso`
-/

universe u

open CategoryTheory MonoidalCategory Opposite SSet InfinityCat InfinityCat.Operators DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne LanglandsStatement
  SatakeTheory.Tori AlgebraicGeometry
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- Tensoring with a class is tensoring with a colour of this class. -/
theorem nonempty_tensorClass_comp_toColours_iso {Y : Prestack k} (V : ColoursQCoh hm Y)
    {c : SheafClasses Y} (hc : toSkeleton V = c) :
    Nonempty (tensorClass c ⋙ toColours hm Y ≅ toColours hm Y ⋙ tensorLeft V) := by
  subst hc
  obtain ⟨i⟩ := nonempty_toSheafColours_comp_tensorRight_iso V
  exact ⟨i.symm ≪≫ Functor.isoWhiskerLeft _ (BraidedCategory.tensorLeftIsoTensorRight V).symm⟩

variable {X : Over (Spec (CommRingCat.of k))} {B : Prestack k} {J : Type u}

/-- The class of an exterior product. -/
theorem toSkeleton_exteriorProduct (O : J → ColoursQCoh hm B) (l : List J) :
    toSkeleton ((exteriorProduct (fun i => pullbackColourMap hm (entryValue X B i)) l).obj O) =
      (l.map fun i => pullbackClass (entryValue X B i) (toSkeleton (O i))).prod := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    exact (Skeleton.toSkeleton_tensorObj (C := ColoursQCoh hm (spreadPrestack X B J)) _ _).trans
      (congrArg (· * _) (toSkeleton_colourPullback _ _))

variable [Fintype J] {v : J → SheafClasses B}

/-- **The functor of a family of classes** is the tensor product with the exterior product of
sheaves with these classes. -/
theorem nonempty_spreadFunctor_iso {O : J → ColoursQCoh hm B} (hO : ∀ i, toSkeleton (O i) = v i)
    {l : List J} (hl : l.Nodup) (hl' : ∀ i, i ∈ l) :
    Nonempty (spreadFunctor X v ⋙ toColours hm _ ≅ (sheafPullback (spreadProj X B J) ⋙
      toColours hm _) ⋙ tensorLeft ((exteriorProduct (fun i =>
        pullbackColourMap hm (entryValue X B i)) l).obj O)) := by
  classical
  have h : toSkeleton ((exteriorProduct (fun i => pullbackColourMap hm (entryValue X B i)) l).obj
      O) = spreadClass X v := by
    rw [toSkeleton_exteriorProduct, ← List.prod_toFinset _ hl, spreadClass]
    exact Finset.prod_congr (Finset.eq_univ_of_forall fun i => List.mem_toFinset.2 (hl' i))
      fun i _ => congrArg _ (hO i)
  obtain ⟨i⟩ := nonempty_tensorClass_comp_toColours_iso _ h
  exact ⟨Functor.isoWhiskerLeft (sheafPullback (spreadProj X B J)) i⟩

end SatakeTheory.CoarseFunctor

end
