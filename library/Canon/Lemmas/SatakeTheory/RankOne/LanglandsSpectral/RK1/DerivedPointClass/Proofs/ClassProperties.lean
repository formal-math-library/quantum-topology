import Canon.Lemmas.DerivedGeometry.Proofs.LineBundleTensor
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.BaseDerivation
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.BundleExistence

/-!
# Classes of invertible sheaves over a derived point

For a prestack over a derived point the class is additive for tensor products and vanishes only
for trivial sheaves, so it determines invertible sheaves, and every class is one of an invertible
sheaf, which is connective as it is trivial on the affine prestacks over the base.

See more: Ben-Zvi, Francis and Nadler, Proposition 3.10.

## Main results

* `DerivedPoint.cls_tensor`, `DerivedPoint.nonempty_iso_unit_of_cls_eq_zero`,
  `DerivedPoint.nonempty_iso_of_cls_eq`;
* `DerivedPoint.exists_isLineBundle_cls_eq`: **every class is one of a line bundle.**
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory Opposite SSet InfinityCat
  InfinityCat.Operators InfinityFoundations CommDGAlgCat DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack
open LanglandsSpectral.RankOne
open InfinityCat.SymmetricMonoidalInfinityCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne.DerivedPoint

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap pushLax

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {O : Prestack k} (D : DerivedPoint hm O)
  {W : Prestack k} {v : W ⟶ O}

/-- The trivial sheaf has class zero. -/
theorem cls_unit : D.cls v (Functor.Monoidal.εIso (pullbackColourMap hm (D.incl v))).symm = 0 := by
  rw [cls, UnitTriangle.classOf_unit, zero_comp]

/-- **Classes add.** -/
theorem cls_tensor {M N : ColoursQCoh hm W}
    (tM : (pullbackColourMap hm (D.incl v)).obj M ≅ 𝟙_ _)
    (tN : (pullbackColourMap hm (D.incl v)).obj N ≅ 𝟙_ _) :
    D.cls v (UnitTriangle.tensorTrivialisation tM tN) = D.cls v tM + D.cls v tN := by
  exact (congrArg (· ≫ (D.degreeIso v).inv) ((D.isDerivation_triangle v).classOf_tensor tM
      tN)).trans
    (Preadditive.add_comp _ _ _ _ _ _)

/-- **A sheaf of class zero is trivial.** -/
theorem nonempty_iso_unit_of_cls_eq_zero {M : ColoursQCoh hm W}
    (t : (pullbackColourMap hm (D.incl v)).obj M ≅ 𝟙_ _) (h : D.cls v t = 0) :
    Nonempty (M ≅ 𝟙_ _) := by
  have h₁ : (D.triangle v).classOf t = 0 := zero_of_comp_mono (D.degreeIso v).inv h
  have hproj := D.isIso_projectionMap (hm := hm) v
  exact UnitTriangle.nonempty_iso_unit_of_classOf_eq_zero (D.triangle v) hproj t h₁

/-- **The class determines an invertible sheaf.** -/
theorem nonempty_iso_of_cls_eq {M N N' : ColoursQCoh hm W} (e : N' ⊗ N ≅ 𝟙_ _)
    (tM : (pullbackColourMap hm (D.incl v)).obj M ≅ 𝟙_ _)
    (tN : (pullbackColourMap hm (D.incl v)).obj N ≅ 𝟙_ _) (h : D.cls v tM = D.cls v tN) :
    Nonempty (M ≅ N) :=
  (D.isDerivation_triangle v).nonempty_iso_of_classOf_eq (D.isIso_projectionMap v) e tM tN
    ((cancel_mono (D.degreeIso v).inv).1 h)

/-- **A sheaf trivial on the closed point is trivial on affine prestacks.** -/
theorem nonempty_iso_unit_pullback {W₂ : Prestack k} (f : W₂ ⟶ W) {w : W₂.points _⦋0⦌}
    (hw : IsStronglyInitial w) {M : ColoursQCoh hm W}
    (t : (pullbackColourMap hm (D.incl v)).obj M ≅ 𝟙_ _) :
    Nonempty ((pullbackColourMap hm f).obj M ≅ 𝟙_ _) := by
  let t₂ : (pullbackColourMap hm (D.incl (f ≫ v))).obj ((pullbackColourMap hm f).obj M) ≅ 𝟙_ _ :=
    (D.mapSquare (v := v) f (rfl : f ≫ v = f ≫ v)).app M ≪≫
      (pullbackColourMap hm (D.map (v := v) f (rfl : f ≫ v = f ≫ v))).mapIso t ≪≫
        (Functor.Monoidal.εIso (pullbackColourMap hm (D.map (v := v) f (rfl : f ≫ v = f ≫ v)))).symm
  have h : D.cls (f ≫ v) t₂ = 0 := D.eq_zero_of_hom_closedPoint (f ≫ v) hw _
  exact D.nonempty_iso_unit_of_cls_eq_zero t₂ h

/-- **A sheaf trivial on the closed point is connective.** -/
theorem isConnectiveSheaf_of_trivialisation {x : (QCoh W : SSet.{u + 1}) _⦋0⦌}
    (t : (pullbackColourMap hm (D.incl v)).obj ((hoToColours hm W).obj (hoObj x)) ≅ 𝟙_ _) :
    IsConnectiveSheaf W x := by
  intro y a i hi
  obtain ⟨A, f, y', rfl⟩ := exists_dgPoint_spec y
  let F : hoFunctor.obj (underlyingSSet (qcohMonoidal hm W)) ⥤
      hoFunctor.obj (underlyingSSet (qcohMonoidal hm (Spec A))) :=
    (hoFunctor.map (underlyingPullback f)).toFunctor
  let L := hoToColours hm (Spec A)
  have : L.IsEquivalence := isEquivalence_underlyingToColours _
  let c : (pullbackColourMap hm f).obj ((hoToColours hm W).obj (hoObj x)) ≅
      L.obj (F.obj (hoObj x)) :=
    (underlyingToColoursIso (C := qcohMonoidal hm W) (D := qcohMonoidal hm (Spec A))
      (isSymMonFunctor_pullback hm f)).app (hoObj x)
  obtain ⟨i₁⟩ := D.nonempty_iso_unit_pullback f (HomInitial.isStronglyInitial_identity A) t
  obtain ⟨i₂⟩ := nonempty_objColour_iso_unit (C := qcohMonoidal hm (Spec A))
    (IsUnitVertex.isUnitObject _ (isUnitVertex_structureSheaf (Spec A)))
  let v₀ : (underlyingSSet (qcohMonoidal hm (Spec A)) : SSet.{u + 1}) _⦋0⦌ :=
    structureSheaf (Spec A)
  let i₃ : L.obj (hoObj v₀) ≅ 𝟙_ _ := i₂
  have hconn : IsConnectiveSheaf (Spec A) ((underlyingPullback f).app (op ⦋0⦌) x) :=
    mem_connectiveSheaves_of_iso (F' := structureSheaf (Spec A))
      (L.preimageIso (c.symm ≪≫ i₁ ≪≫ i₃.symm)) (isLineBundle_structureSheaf (Spec A)).1
  have e₁ : (Prestack.evaluation (Spec A) y' ≫ (DerivedGeometry.Mod _).ι).app _
        ((underlyingPullback f).app (op ⦋0⦌) x).1 =
      (Prestack.evaluation W ((dgPointsMap f).app _ y') ≫ (DerivedGeometry.Mod _).ι).app _ x.1 :=
    (NatTrans.comp_app_apply _ _ _ _).symm.trans (ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback_evaluation_ι f y') _) _)
  have hval := hconn y'
  rw [e₁] at hval
  exact hval a i hi

/-- **Every class is one of a line bundle.** -/
theorem exists_isLineBundle_cls_eq (ξ : 𝟙_ (ColoursQCoh hm (D.closedPoint v)) ⟶
      (pullbackColourMap hm (D.toBase v)).obj D.baseTriangle.degree) :
    ∃ (x : (QCoh W : SSet.{u + 1}) _⦋0⦌)
      (t : (pullbackColourMap hm (D.incl v)).obj ((hoToColours hm W).obj (hoObj x)) ≅ 𝟙_ _),
      IsLineBundle W x ∧ D.cls v t = ξ := by
  let L := hoToColours hm W
  have : L.IsEquivalence := isEquivalence_underlyingToColours _
  let I := pullbackColourMap hm (D.incl v)
  have key : ∀ ζ, ∃ (x : (QCoh W : SSet.{u + 1}) _⦋0⦌)
      (t : I.obj (L.obj (hoObj x)) ≅ 𝟙_ _), D.cls v t = ζ := fun ζ => by
    obtain ⟨M, t, ht⟩ := D.exists_cls_eq v ζ
    obtain ⟨x, hx⟩ := Truncated.HomotopyCategory.mk_surjective (L.objPreimage M)
    let e : L.obj (hoObj x) ≅ M := eqToIso (congrArg L.obj hx) ≪≫ L.objObjPreimageIso M
    refine ⟨x, I.mapIso e ≪≫ t, ?_⟩
    rw [← ht, cls, cls]
    congr 1
    exact (D.triangle v).classOf_congr e.hom _ _ rfl
  obtain ⟨x, t, ht⟩ := key ξ
  obtain ⟨x', t', ht'⟩ := key (-ξ)
  obtain ⟨i⟩ := D.nonempty_iso_unit_of_cls_eq_zero (UnitTriangle.tensorTrivialisation t t')
    (by rw [D.cls_tensor, ht, ht', add_neg_cancel])
  exact ⟨x, t, (isLineBundle_iff (isSymmetricMonoidal_qcohProj hm W)).2
    ⟨D.isConnectiveSheaf_of_trivialisation t, x', D.isConnectiveSheaf_of_trivialisation t', ⟨i⟩⟩,
    ht⟩

end SatakeTheory.RankOne.LanglandsSpectral.RankOne.DerivedPoint

end
