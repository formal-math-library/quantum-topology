import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ProductBundle

/-!
# Bundles trivial along the closed point of a derived point

A derived point has a closed point, and a line bundle on its product with a prestack that is
trivial along the closed point is the bundle of exactly one class of the prestack over the point.

See more: Ben-Zvi, Francis and Nadler, Proposition 3.10.

## Main results

* `DerivedPoint.exists_point_detecting`: a closed point.
* `DerivedPoint.exists_isBundleOfClass_of_pullback_eq_one`: every such bundle is one of a class.
* `DerivedPoint.IsBundleOfClass.injective`: the class is unique.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory Opposite SSet InfinityCat
  InfinityCat.Operators InfinityFoundations DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
  DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack
open LanglandsSpectral.RankOne
open InfinityCat.SymmetricMonoidalInfinityCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne.DerivedPoint

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap
  RK1.preadditive_hoSheaves

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {O : Prestack k} (D : DerivedPoint hm O)
  {Y : Prestack k} {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}
  {d : colourFromPoint hm D.base L ≅ D.baseTriangle.degree}

/-- **A closed point**: what is trivial along it is trivial on the closed points of products. -/
theorem exists_point_detecting :
    ∃ o : Prestack.point k ⟶ O, ∀ (Y : Prestack k) (c : SheafClasses (Prestack.prod O Y)),
      pullbackClass (Prestack.prod.lift (toPoint Y ≫ o) (𝟙 Y)) c = 1 →
        pullbackClass (D.incl (Prestack.prod.fst O Y)) c = 1 := by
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
  refine ⟨s' ≫ D.baseIncl, fun Y c hc => ?_⟩
  let v := Prestack.prod.fst O Y
  let π := D.incl v ≫ Prestack.prod.snd O Y
  let r := Prestack.prod.lift (toPoint Y ≫ s' ≫ D.baseIncl) (𝟙 Y)
  let q : Y ⟶ D.closedPoint v := ObjectProperty.homMk (Over.homMk
    ((D.isPullback v).lift (Hom.points (toPoint Y ≫ s')) (Hom.points r)
      (congrArg Hom.points ((Prestack.prod.lift_fst _ _).trans (Category.assoc _ _ _).symm)).symm)
    (((congrArg (_ ≫ ·) (Over.w (D.incl v).hom).symm).trans (Category.assoc _ _ _).symm).trans
      ((congrArg (· ≫ _) ((D.isPullback v).lift_snd _ _ _)).trans (Hom.points_proj r))))
  have hq : q ≫ D.incl v = r :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((D.isPullback v).lift_snd _ _ _))
  have hqπ : q ≫ π = 𝟙 Y :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hq).trans (Prestack.prod.lift_snd _ _))
  obtain ⟨x, hx⟩ := exists_sheafClass_eq (pullbackClass (D.incl v) c)
  have := hm.1.1
  have := SSet.quasicategory_of_innerFibration (moduleFamilyProj k)
  have hπ : (hoPullback π).IsEquivalence := isEquivalence_hoFunctor_map
    (isEquivalence_underlyingPullback_of_isEquivalence π
      (D.isEquivalence_points_closedPoint _ _ (isPullback_points_prod O Y)))
  obtain ⟨b, hb⟩ : ∃ b : (QCoh Y : SSet.{u + 1}) _⦋0⦌,
      hoObj b = (hoPullback π).objPreimage (hoObj x) :=
    Truncated.HomotopyCategory.mk_surjective (V := (truncation 2).obj (QCoh Y : SSet.{u + 1})) _
  have hbc : pullbackClass π (sheafClass b) = pullbackClass (D.incl v) c := by
    rw [← hx]
    have key : ∀ {A B : SSet.{u + 1}} (F : A ⟶ B) (w : A _⦋0⦌),
        hoObj (F.app (op ⦋0⦌) w) = (hoFunctor.map F).toFunctor.obj (hoObj w) := fun _ _ => rfl
    let i : hoObj ((underlyingPullback π).app (op ⦋0⦌) b) ≅ hoObj x :=
      eqToIso ((key _ b).trans (congrArg (hoPullback π).obj hb)) ≪≫
        (hoPullback π).objObjPreimageIso _
    exact (pullbackClass_sheafClass π b).trans (sheafClass_eq_iff.2 ⟨i⟩)
  have hb1 : sheafClass b = 1 := by
    have h := congrArg (pullbackClass q) hbc
    rw [pullbackClass_pullbackClass, pullbackClass_pullbackClass, hq, hqπ, hc] at h
    rw [← h, pullbackClass_sheafClass, underlyingPullback_id]
    rfl
  rw [← hbc, hb1, map_one]

/-- **Every line bundle trivial on the closed point is the bundle of a class.** -/
theorem exists_isBundleOfClass_of_pullback_eq_one (d : colourFromPoint hm D.base L ≅
      D.baseTriangle.degree) {c : SheafClasses (Prestack.prod O Y)}
    (hc : pullbackClass (D.incl (Prestack.prod.fst O Y)) c = 1) :
    ∃ e, D.IsBundleOfClass d (Prestack.prod.fst O Y) (Prestack.prod.snd O Y) e c := by
  obtain ⟨x, rfl⟩ := exists_sheafClass_eq c
  let v := Prestack.prod.fst O Y
  rw [pullbackClass_sheafClass] at hc
  obtain ⟨t⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 hc
  let t' : (pullbackColourMap hm (D.incl v)).obj ((hoToColours hm _).obj (hoObj x)) ≅ 𝟙_ _ := t
  let π := D.incl v ≫ Prestack.prod.snd O Y
  have := hm.1.1
  have := SSet.quasicategory_of_innerFibration (moduleFamilyProj k)
  have hπ : (hoPullback π).IsEquivalence := isEquivalence_hoFunctor_map
    (isEquivalence_underlyingPullback_of_isEquivalence π
      (D.isEquivalence_points_closedPoint _ _ (isPullback_points_prod O Y)))
  obtain ⟨a, ha⟩ := (colourClass_bijective hm).2
    (D.cls v t' ≫ inv (degreeMap hm d (D.toBase v)))
  obtain ⟨b, hb⟩ := (hoPullback π).map_surjective
    (eqToHom (hoPullback_obj_unitSheaf π) ≫ a ≫
      eqToHom (hoPullback_obj_base (toPoint_ext (π ≫ toPoint Y) _) L).symm)
  refine ⟨b, x, t', rfl, isLineBundle_of_trivialisation t', ?_⟩
  have hab : RK1.pointClassPullback π b = a := by
    simp only [RK1.pointClassPullback, pullClass]
    rw [hb]
    simp
  rw [productClass, hab, ha]
  simp [v]

variable {D} {e e' : unitSheaf Y ⟶ (hoPullback (toPoint Y)).obj L}
  {c : SheafClasses (Prestack.prod O Y)}

/-- **A bundle has one class.** -/
theorem IsBundleOfClass.injective
    (h : D.IsBundleOfClass d (Prestack.prod.fst O Y) (Prestack.prod.snd O Y) e c)
    (h' : D.IsBundleOfClass d (Prestack.prod.fst O Y) (Prestack.prod.snd O Y) e' c) : e = e' := by
  obtain ⟨c', hc'⟩ := D.exists_isBundleOfClass d (Prestack.prod.fst O Y) (Prestack.prod.snd O Y)
    (-e')
  have h₀ : c * c' = 1 :=
    (h'.mul hc').eq_one_iff_prod.2 (add_neg_cancel e')
  exact add_neg_eq_zero.1 ((h.mul hc').eq_one_iff_prod.1 h₀)

end SatakeTheory.RankOne.LanglandsSpectral.RankOne.DerivedPoint

end
