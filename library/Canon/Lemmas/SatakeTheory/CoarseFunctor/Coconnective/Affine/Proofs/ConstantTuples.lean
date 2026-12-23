import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.OffPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.HeckeAt
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceUniversal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ProductSlices
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.TupleLevels
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.CutTransport

/-!
# Universal arrows at constant points

Let `T` be a map from a stack `W` of chains to bundles with a tuple of points of the curve, and let
a crystal on `W` have an arrow universal to pullback along `T`.  On the chains whose points are
constant this arrow is universal to pullback along the map to the bundles alone: the points of the
slice over a constant tuple are the bundles.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.withConstant`: the points of a prestack with a constant tuple.
* `SatakeTheory.CoarseFunctor.exists_isUniversalArrowTo_constant`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory
  LanglandsTheory.Hecke DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (sheafPullback pullbackClass sheafClass qcohHo QCoh IsKeptUniversal)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {ι : Type u}
  (x : ι → (testScheme (CommAlgCat.of k k) ⟶ X)) (B : ClassicalPrestack k)

/-- The constant tuple of points. -/
def constantPoints : B.toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory where
  obj b := ⟨B.p.obj b, groundTuple x _⟩
  map f := ⟨B.p.map f, funext (testHom_groundTuple x _)⟩
  map_id _ := CategoryOfElements.ext _ _ _ (B.p.map_id _)
  map_comp _ _ := CategoryOfElements.ext _ _ _ (B.p.map_comp _ _)
  w := rfl

/-- The points of a prestack with a constant tuple of points of the curve. -/
abbrev withConstant : B.toBasedCategory ⥤ᵇ (B.prod (pointsStack X ι)).toBasedCategory :=
  prodLift (.id _) (constantPoints x B)

/-- The points with a tuple that is constant. -/
abbrev constantSlice : ClassicalPrestack k :=
  sliceTotal (fiberProductSnd B.toFinal (pointsStack X ι).toFinal) (groundPoint x)

/-- Every point has the constant tuple. -/
def toConstantSlice : B.toBasedCategory ⥤ᵇ (constantSlice x B).toBasedCategory where
  obj b := ⟨(withConstant x B).obj b, constantMap fun _ => rfl⟩
  map f := ⟨(withConstant x B).map f, CategoryOfElements.ext _ _ _ (by
    exact CommAlgCat.hom_ext (Subsingleton.elim _ _))⟩
  map_id _ := CategoryOfElements.ext _ _ _ ((withConstant x B).map_id _)
  map_comp _ _ := CategoryOfElements.ext _ _ _ ((withConstant x B).map_comp _ _)
  w := rfl

/-- The tuple is forgotten. -/
abbrev fromConstantSlice : (constantSlice x B).toBasedCategory ⥤ᵇ B.toBasedCategory :=
  (elementsProj _ _).comp (fiberProductFst B.toFinal (pointsStack X ι).toFinal)

/-- Maps out of a point over the ground field agree. -/
theorem groundPoint_hom_ext {t : (pointsStack X ι).obj} (f g : groundPoint x ⟶ t) : f = g :=
  CategoryOfElements.ext _ _ _ (CommAlgCat.hom_ext (Subsingleton.elim _ _))

/-- A tuple in the slice is the constant one. -/
def constantCounitApp (z : (constantSlice x B).obj) :
    (toConstantSlice x B).obj ((fromConstantSlice x B).obj z) ⟶ z :=
  ⟨{ fst := 𝟙 _
     snd := ⟨z.1.iso.hom, (funext (testHom_groundTuple x _)).trans (by
       have h := z.2.2
       have e : z.2.1 = CommAlgCat.ofHom (Algebra.ofId k _) :=
         CommAlgCat.hom_ext (Subsingleton.elim _ _)
       rw [e] at h
       exact h)⟩
     w := congrArg (· ≫ z.1.iso.hom) (B.p.map_id _) }, groundPoint_hom_ext x _ _⟩

/-- A tuple in the slice is the constant one. -/
def constantCounit : (fromConstantSlice x B).comp (toConstantSlice x B) ⟶ .id _ where
  app := constantCounitApp x B
  naturality _ _ f := CategoryOfElements.ext _ _ _ (FiberProductPoint.Hom.ext
    ((Category.comp_id _).trans (Category.id_comp _).symm) (CategoryOfElements.ext _ _ _ f.1.w))
  isHomLift' _ := IsHomLift.of_fac' _ _ _ rfl rfl
    ((B.p.map_id _).trans ((Category.id_comp _).trans (Category.id_comp _)).symm)

section Universal

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {ι : Type u}
  (x : ι → (testScheme (CommAlgCat.of k k) ⟶ X)) {B W : ClassicalPrestack k}
  {T : W.toBasedCategory ⥤ᵇ (B.prod (pointsStack X ι)).toBasedCategory}
  (hT : Prestack.IsUniversallyLeftAdjointable (deRhamMap T))

include hT in
/-- **Universal arrows at constant points.** -/
theorem exists_isUniversalArrowTo_constant {P : qcohHo.obj (op W.deRham)}
    {N : qcohHo.obj (op (B.prod (pointsStack X ι)).deRham)}
    {η : P ⟶ (sheafPullback (deRhamMap T)).obj N}
    (hη : (sheafPullback (deRhamMap T)).IsUniversalArrowTo η) :
    ∃ η' : (sheafPullback (deRhamMap (elementsProj W ((T.comp
          (fiberProductSnd B.toFinal (pointsStack X ι).toFinal)).toFunctor ⋙
            coyoneda.obj (op (groundPoint x)))))).obj P ⟶
        (sheafPullback (deRhamMap ((elementsProj W _).comp
          (T.comp (fiberProductFst B.toFinal (pointsStack X ι).toFinal))))).obj
            ((sheafPullback (deRhamMap (withConstant x B))).obj N),
      (sheafPullback _).IsUniversalArrowTo η' := by
  let π := fiberProductSnd B.toFinal (pointsStack X ι).toFinal
  have w := (deRhamMap_sliceChange_comp π T (groundPoint x)).symm
  have hk : IsKeptUniversal w η := isKeptUniversal_of_isPullback_right hT
    (leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_elementsProj _ _))
    (isPullback_points_deRhamMap (t := elementsProj W _) (a := sliceChange π T (groundPoint x))
      (b := T) (s := elementsProj _ _) (isPullback_nerve_elementsBaseMap T.toFunctor
        (π.toFunctor ⋙ coyoneda.obj (op (groundPoint x)))) w) w hη
  -- the slice is the first factor
  let F := fromConstantSlice x B
  let G := toConstantSlice x B
  obtain ⟨β⟩ := Tori.nonempty_sheafPullback_iso (constantCounit x B)
  have hid (C : ClassicalPrestack k) :
      sheafPullback (deRhamMap (BasedFunctor.id C.toBasedCategory)) = 𝟭 _ :=
    (congrArg sheafPullback (show deRhamMap (BasedFunctor.id C.toBasedCategory) = 𝟙 _ from
      rfl)).trans (Prestack.sheafPullback_id _)
  have hcomp {A C D : ClassicalPrestack k} (F : A.toBasedCategory ⥤ᵇ C.toBasedCategory)
      (G : C.toBasedCategory ⥤ᵇ D.toBasedCategory) : sheafPullback (deRhamMap (F.comp G)) =
        sheafPullback (deRhamMap G) ⋙ sheafPullback (deRhamMap F) := by
    rw [Hecke.deRhamMap_comp, Prestack.sheafPullback_comp]
  let i : sheafPullback (deRhamMap G) ⋙ sheafPullback (deRhamMap F) ≅ 𝟭 _ :=
    eqToIso (hcomp F G).symm ≪≫ β ≪≫ eqToIso (hid _)
  have : (sheafPullback (deRhamMap F)).IsEquivalence :=
    .mk' (sheafPullback (deRhamMap G)) (eqToIso ((hcomp G F).symm.trans (hid B))).symm i
  let N' := (sheafPullback (deRhamMap (elementsProj _ (π.toFunctor ⋙
    coyoneda.obj (op (groundPoint x)))))).obj N
  have hN : (sheafPullback (deRhamMap (withConstant x B))).obj N =
      (sheafPullback (deRhamMap G)).obj N' :=
    CategoryTheory.Functor.congr_obj (hcomp G (elementsProj _ _)) N
  have hu := (Functor.IsUniversalArrowTo.postcomp_iff (i.inv.app N') _).2 hk
  rw [hN]
  obtain ⟨η', h⟩ := Tori.exists_isUniversalArrowTo_of_iso (I := 𝟭 _) (Iso.refl _)
    ((hcomp (sliceChange π T (groundPoint x)) F).trans (Functor.comp_id _).symm) hu
  exact ⟨η', h⟩

end Universal

end SatakeTheory.CoarseFunctor

end
