import Canon.Lemmas.CategoryTheory.Monoidal.GradedSystems
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualisableClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.ForgetPoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.FramedIndex
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Products
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Tuples
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.ConnectiveClasses

/-!
# Colours on framed bundles near finite subsets

On the framed prestacks over a family of finite subsets there are the colours `O ⊗ p^* K` for a
dualisable and connective sheaf `O` and a connective sheaf `K` on the indices.  Exterior products of
such colours have this form again.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.FramedFamily.connectiveColours`: the colours.
* `SatakeTheory.CoarseFunctor.FramedFamily.connectiveColours_tensor`: exterior products.
-/

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral SatakeTheory.Tori FurtherNotions

noncomputable section

namespace SatakeTheory.CoarseFunctor.FramedFamily

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : (algebraPoints X).sections} {W E : Prestack k} (e : E ⟶ W)
  (he : SSet.leftFibrations (Hom.points e))

/-- The colours `O ⊗ p^* K` for a dualisable and connective sheaf `O` and a connective sheaf `K` on
the indices. -/
def connectiveColours (A : FramedFamily x) :
    ObjectProperty (sheafColours ((framedSpreads x e he).obj A)) := fun c =>
  ∃ o ∈ dualisableClasses ((framedSpreads x e he).obj A), o ∈ connectiveClasses _ ∧
    ∃ κ ∈ connectiveClasses ((functorDeRham k).obj A.obj.index),
      toSkeleton c = o * pullbackClass (toIndex e he A) κ

variable {e he}

/-- The unit. -/
theorem connectiveColours_unit (A : FramedFamily x) : connectiveColours e he A (𝟙_ _) :=
  ⟨1, one_mem _, one_mem _, 1, one_mem _, by rw [map_one, mul_one]; rfl⟩

/-- **The colours `O(V) ⊗ p^* K`** of connective representations and crystals on the tuples. -/
theorem connectiveColours_spread {J : Type u} [Fintype J] [Nonempty J] {v : J → SheafClasses W}
    (hv : ∀ i, v i ∈ dualisableClasses W) (hv' : ∀ i, v i ∈ connectiveClasses W)
    {κ : SheafClasses (tuplesDeRham X J)} (hκ : κ ∈ connectiveClasses _)
    {c : sheafColours ((framedSpreads x e he).obj (withPoint x (.tuples X J)))}
    (hc : toSkeleton c = pullbackClass (forgetPoint x e he _ ≫ (tuplesSpreadIso X W J).hom)
      (spreadClass X v * pullbackClass (spreadProj X W J) κ)) : connectiveColours e he _ c := by
  let s := (functorDeRham k).map
    (SubsetFamily.union.snd : (withPoint x (.tuples X J)).obj ⟶ .tuples X J).index
  have h₁ : (tuplesSpreadIso X W J).hom ≫ spreadProj X W J =
      spreadOver.toBase X W _ ≫ (tuplesMarks X J).inv :=
    (Iso.eq_comp_inv (tuplesMarks X J)).2 ((Category.assoc _ _ _).trans
      ((Iso.inv_comp_eq (tuplesSpreadIso X W J)).1 (tuplesSpreadIso_inv_toBase X W J)).symm)
  have h : (forgetPoint x e he _ ≫ (tuplesSpreadIso X W J).hom) ≫ spreadProj X W J =
      toIndex e he (withPoint x (.tuples X J)) ≫ s ≫ (tuplesMarks X J).inv := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)).trans (Category.assoc _ _ _)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (_ ≫ ·) (spreadOver.shrink_toBase W _ SubsetFamily.union.snd.subset_le)
  refine ⟨_, pullbackClass_mem_dualisableClasses (forgetPoint x e he _ ≫
    (tuplesSpreadIso X W J).hom) (spreadClass_mem_dualisableClasses X hv),
      pullbackClass_mem_connectiveClasses _ (Submonoid.prod_mem _ fun i _ =>
        pullbackClass_mem_connectiveClasses (entryValue X W i) (hv' i)), _,
          pullbackClass_mem_connectiveClasses (s ≫ (tuplesMarks X J).inv) hκ, ?_⟩
  rw [hc, map_mul, pullbackClass_pullbackClass, h]
  exact congrArg (_ * ·) (pullbackClass_pullbackClass _ _ κ).symm

/-- **Exterior products of colours.** -/
theorem connectiveColours_tensor
    {F : TensorPullback fun A : FramedFamily x => sheafColours ((framedSpreads x e he).obj A)}
    (hF : ∀ {A A' : FramedFamily x} (f : A ⟶ A'),
      Nonempty (F.map f ≅ colourPullback ((framedSpreads x e he).map f)))
    {A A' : FramedFamily x} {c c'} (hc : connectiveColours e he A c)
    (hc' : connectiveColours e he A' c') : connectiveColours e he (A ⊗ A')
      ((F.map (CartesianMonoidalCategory.fst A A')).obj c ⊗
        (F.map (CartesianMonoidalCategory.snd A A')).obj c') := by
  have hF' {A A' : FramedFamily x} (f : A ⟶ A') (c) : toSkeleton ((F.map f).obj c) =
      pullbackClass ((framedSpreads x e he).map f) (toSkeleton c) :=
    (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨(hF f).some.app c⟩).trans
      (toSkeleton_colourPullback _ c)
  obtain ⟨o, ho, ho', κ, hκ, h⟩ := hc
  obtain ⟨p, hp, hp', l, hl, h'⟩ := hc'
  let f := (framedSpreads x e he).map (CartesianMonoidalCategory.fst A A')
  let g := (framedSpreads x e he).map (CartesianMonoidalCategory.snd A A')
  refine ⟨_, mul_mem (pullbackClass_mem_dualisableClasses f ho)
    (pullbackClass_mem_dualisableClasses g hp), mul_mem (pullbackClass_mem_connectiveClasses f ho')
      (pullbackClass_mem_connectiveClasses g hp'), _, mul_mem
        (pullbackClass_mem_connectiveClasses ((functorDeRham k).map
          (CartesianMonoidalCategory.fst A A').hom.index) hκ)
        (pullbackClass_mem_connectiveClasses ((functorDeRham k).map
          (CartesianMonoidalCategory.snd A A').hom.index) hl), ?_⟩
  rw [Skeleton.toSkeleton_tensorObj, hF', hF', h, h', map_mul, map_mul, map_mul,
    pullbackClass_pullbackClass, pullbackClass_pullbackClass, pullbackClass_pullbackClass,
    pullbackClass_pullbackClass, map_toIndex, map_toIndex, mul_mul_mul_comm]

end SatakeTheory.CoarseFunctor.FramedFamily

end
