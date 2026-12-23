import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ProductBundle

/-!
# Bundles of classes are trivial on affine prestacks and over the closed point

The bundle of a class on `O × Y` over a derived point `O` is trivial on every affine prestack
over it, and on `pt × Y` along a point of `O` in the closed point.

See more: Ben-Zvi, Francis and Nadler, Proposition 3.10.

## Main results

* `DerivedPoint.IsBundleOfClass.pullback_spec_eq_one`;
* `LanglandsSpectral.RankOne.DerivedPoint.exists_point_eq_one`.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory Opposite SSet InfinityCat
  InfinityCat.Operators InfinityFoundations DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
  DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack
open LanglandsSpectral.RankOne
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne.DerivedPoint

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap
  RK1.preadditive_hoSheaves

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {O : Prestack k} {D : DerivedPoint hm O}
  {W Y : Prestack k} {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}
  {d : colourFromPoint hm D.base L ≅ D.baseTriangle.degree}
  {e : unitSheaf Y ⟶ (hoPullback (toPoint Y)).obj L}

/-- **Bundles of classes are trivial on affine prestacks.** -/
theorem IsBundleOfClass.pullback_spec_eq_one {v : W ⟶ O} {j : W ⟶ Y} {c : SheafClasses W}
    (h : D.IsBundleOfClass d v j e c) (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌)
    (f : Spec A ⟶ W) : pullbackClass f c = 1 := by
  obtain ⟨x, t, rfl, -, -⟩ := h
  obtain ⟨i⟩ := D.nonempty_iso_unit_pullback f (HomInitial.isStronglyInitial_identity A) t
  exact (pullbackClass_sheafClass f x).trans (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨i⟩)

variable (D) in
/-- **A point over which bundles of classes on products are trivial.** -/
theorem exists_point_eq_one :
    ∃ z : Prestack.point k ⟶ O, ∀ (Y : Prestack k)
      (e : unitSheaf Y ⟶ (hoPullback (toPoint Y)).obj L) (c : SheafClasses (Prestack.prod O Y)),
      D.IsBundleOfClass d (Prestack.prod.fst O Y) (Prestack.prod.snd O Y) e c →
        pullbackClass (Prestack.prod.map z (𝟙 Y)) c = 1 := by
  let A : (animatedAlgebras k : SSet.{u + 1}).Subcomplex := ⊥
  let f : (A : SSet.{u + 1}) ⟶ D.base.points :=
    { app := fun _ => ↾fun z => (z.2 : False).elim
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun z => (z.2 : False).elim }
  have sq : CommSq f A.ι D.base.proj (𝟙 _) :=
    ⟨NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun z => (z.2 : False).elim)⟩
  have := D.rlp_monomorphisms_base_proj A.ι (MorphismProperty.monomorphisms.infer_property _)
  obtain ⟨s, hs⟩ : ∃ s : (animatedAlgebras k : SSet.{u + 1}) ⟶ D.base.points,
      s ≫ D.base.proj = 𝟙 _ := ⟨sq.lift, sq.fac_right⟩
  let s' : Prestack.point k ⟶ D.base := ObjectProperty.homMk (Over.homMk s hs)
  refine ⟨s' ≫ D.baseIncl, fun Y e c hc => ?_⟩
  obtain ⟨x, t, rfl, -, -⟩ := hc
  let v := Prestack.prod.fst O Y
  let r := Prestack.prod.map (s' ≫ D.baseIncl) (𝟙 Y)
  let p := Prestack.prod.fst (Prestack.point k) Y
  let q : Prestack.prod (Prestack.point k) Y ⟶ D.closedPoint v := ObjectProperty.homMk (Over.homMk
    ((D.isPullback v).lift (Hom.points (p ≫ s')) (Hom.points r)
      (congrArg Hom.points ((Prestack.prod.map_fst _ _).trans (Category.assoc _ _ _).symm)).symm)
    (((congrArg (_ ≫ ·) (Over.w (D.incl v).hom).symm).trans (Category.assoc _ _ _).symm).trans
      ((congrArg (· ≫ _) ((D.isPullback v).lift_snd _ _ _)).trans (Hom.points_proj r))))
  have hq : q ≫ D.incl v = r :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((D.isPullback v).lift_snd _ _ _))
  have h1 : pullbackClass (D.incl v) (sheafClass x) = 1 :=
    (pullbackClass_sheafClass _ x).trans (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨t⟩)
  change pullbackClass r (sheafClass x) = 1
  rw [← hq, ← pullbackClass_pullbackClass, h1, map_one]

end SatakeTheory.RankOne.LanglandsSpectral.RankOne.DerivedPoint

end
