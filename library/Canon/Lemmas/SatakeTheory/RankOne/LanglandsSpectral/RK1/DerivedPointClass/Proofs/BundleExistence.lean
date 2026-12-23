import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Existence
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.AffineVanishing
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ClassData

/-!
# Every class over a derived point is one of a sheaf

For a prestack `W` over a derived point and a class `ξ` on its closed point the fibre of the
connecting map less `ξ` is trivial on the closed point, since `ξ` vanishes on the closed points of
the affine prestacks over `W`, and has class `ξ`.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3.1.1.

## Main results

* `LanglandsSpectral.RankOne.isIso_of_forall_spec_pullback`
* `LanglandsSpectral.RankOne.DerivedPoint.exists_cls_eq`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial MonoidalCategory
  Opposite SSet InfinityCat InfinityCat.Operators InfinityFoundations CommDGAlgCat DerivedGeometry
  DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack
open LanglandsSpectral.RankOne SatakeTheory.RankOne.LanglandsSpectral.RankOne
open InfinityCat.SymmetricMonoidalInfinityCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- **Pullbacks to affine prestacks detect isomorphisms** in monoidal homotopy categories. -/
theorem isIso_of_forall_spec_pullback {Y : Prestack k} {M N : ColoursQCoh hm Y} (d : M ⟶ N)
    (h : ∀ (A : (animatedAlgebras k) _⦋0⦌) (s : Spec A ⟶ Y),
      IsIso ((pullbackColourMap hm s).map d)) : IsIso d := by
  let L := hoToColours hm Y
  have : L.IsEquivalence := isEquivalence_underlyingToColours _
  let eM := L.objObjPreimageIso M
  let eN := L.objObjPreimageIso N
  let d₀ : L.objPreimage M ⟶ L.objPreimage N := L.preimage (eM.hom ≫ d ≫ eN.inv)
  have hd : L.map d₀ = eM.hom ≫ d ≫ eN.inv := L.map_preimage _
  suffices IsIso d₀ by
    have : IsIso (eM.hom ≫ d ≫ eN.inv) := hd ▸ (inferInstance : IsIso (L.map d₀))
    have := IsIso.of_isIso_comp_left eM.hom (d ≫ eN.inv)
    exact IsIso.of_isIso_comp_right d eN.inv
  refine isIso_of_forall_pullback_spec hm (W := Y) d₀ fun A s => ?_
  have := h A s
  let F : hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y)) ⥤
      hoFunctor.obj (underlyingSSet (qcohMonoidal hm (Spec A))) :=
    (hoFunctor.map (underlyingPullback s)).toFunctor
  let i : L ⋙ pullbackColourMap hm s ≅ F ⋙ hoToColours hm (Spec A) :=
    underlyingToColoursIso (C := qcohMonoidal hm Y) (D := qcohMonoidal hm (Spec A))
      (isSymMonFunctor_pullback hm s)
  have : IsIso ((L ⋙ pullbackColourMap hm s).map d₀) := by
    change IsIso ((pullbackColourMap hm s).map (L.map d₀))
    rw [hd, Functor.map_comp, Functor.map_comp]
    infer_instance
  have : IsIso ((hoToColours hm (Spec A)).map (F.map d₀)) := (NatIso.isIso_map_iff i d₀).1 this
  have : (hoToColours hm (Spec A)).IsEquivalence := isEquivalence_underlyingToColours _
  exact isIso_of_fully_faithful (hoToColours hm (Spec A)) (F.map d₀)

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne.DerivedPoint

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {O : Prestack k} (D : DerivedPoint hm O)
  {W : Prestack k} (v : W ⟶ O)

/-- There are no classes on the closed point of an affine prestack. -/
theorem eq_zero_of_hom_closedPoint {w : W.points _⦋0⦌} (hw : IsStronglyInitial w)
    (x : 𝟙_ (ColoursQCoh hm (D.closedPoint v)) ⟶
      (pullbackColourMap hm (D.toBase v)).obj D.baseTriangle.degree) : x = 0 := by
  obtain ⟨δ⟩ := D.nonempty_degree_iso
  let F := pullbackColourMap hm (D.toBase v)
  let e : F.obj D.baseTriangle.degree ≅ (𝟙_ (ColoursQCoh hm (D.closedPoint v)))⟦(2 : ℤ)⟧ :=
    F.mapIso δ ≪≫ (F.commShiftIso (2 : ℤ)).app _ ≪≫
      (shiftFunctor _ (2 : ℤ)).mapIso (Functor.Monoidal.εIso F).symm
  rw [← cancel_mono e.hom, zero_comp]
  exact eq_zero_of_hom_unit_shift (D.exists_isStronglyInitial_closedPoint v hw) (by norm_num) _

/-- A map to the closed point lifts to the closed point of its source. -/
theorem exists_comp_map_eq {T : Prestack k} (s : T ⟶ D.closedPoint v) :
    ∃ σ : T ⟶ D.closedPoint ((s ≫ D.incl v) ≫ v), σ ≫ D.map (s ≫ D.incl v) rfl = s := by
  let f := s ≫ D.incl v
  let σ : T ⟶ D.closedPoint (f ≫ v) := ObjectProperty.homMk (Over.homMk
    (Limits.pullback.lift (𝟙 T.points) (Hom.points (s ≫ D.toBase v))
      ((Category.id_comp _).trans (congrArg (fun e => Hom.points s ≫ e) (D.isPullback v).w.symm)))
    (by
      change Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _ ≫ T.proj = T.proj
      rw [pullback.lift_fst_assoc, Category.id_comp]))
  have hσ₁ : Hom.points σ ≫ Hom.points (D.incl (f ≫ v)) = 𝟙 T.points := pullback.lift_fst _ _ _
  have hσ₂ : Hom.points σ ≫ Hom.points (D.toBase (f ≫ v)) = Hom.points (s ≫ D.toBase v) :=
    pullback.lift_snd _ _ _
  refine ⟨σ, ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((D.isPullback v).hom_ext ?_ ?_))⟩
  · exact ((Category.assoc _ _ _).trans (congrArg (Hom.points σ ≫ ·)
      (congrArg Hom.points (D.map_toBase f rfl)))).trans hσ₂
  · exact ((Category.assoc _ _ _).trans (congrArg (Hom.points σ ≫ ·)
      (congrArg Hom.points (D.map_incl f rfl)))).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Hom.points f) hσ₁).trans
          (Category.id_comp _)))

/-- **Every class is one of a sheaf** trivialised on the closed point. -/
theorem exists_cls_eq (ξ : 𝟙_ (ColoursQCoh hm (D.closedPoint v)) ⟶
      (pullbackColourMap hm (D.toBase v)).obj D.baseTriangle.degree) :
    ∃ (M : ColoursQCoh hm W) (t : (pullbackColourMap hm (D.incl v)).obj M ≅ 𝟙_ _),
      D.cls v t = ξ := by
  let ξ' := ξ ≫ (D.degreeIso v).hom
  obtain ⟨M, g, h, hM⟩ :=
    distinguished_cocone_triangle₁ ((D.triangle v).boundary - (D.push v).map ξ')
  suffices IsIso (((D.adj v).homEquiv M _).symm g) by
    refine ⟨M, asIso (((D.adj v).homEquiv M _).symm g), ?_⟩
    rw [cls, (D.triangle v).classOf_asIso hM]
    simp [ξ']
  refine isIso_of_forall_spec_pullback hm _ fun A s => ?_
  let f := s ≫ D.incl v
  let v₂ := f ≫ v
  obtain ⟨σ, hσ⟩ := D.exists_comp_map_eq v s
  have := (D.mapSquare_spec f (rfl : f ≫ v = v₂)).2.2
  have hξ : (pullbackColourMap hm (D.map f (rfl : f ≫ v = v₂))).map ξ' ≫
      (pullbackColourMap hm (D.map f rfl)).map (D.degreeIso v).inv ≫
        (pullbackColourMapOfEq hm (D.map_toBase f rfl)).inv.app D.baseTriangle.degree ≫
          (D.degreeIso v₂).hom = 0 := by
    rw [← cancel_epi (ε (pullbackColourMap hm (D.map f (rfl : f ≫ v = v₂)))),
      ← cancel_mono (D.degreeIso v₂).inv, comp_zero, zero_comp]
    exact D.eq_zero_of_hom_closedPoint v₂ (HomInitial.isStronglyInitial_identity A) _
  have := UnitTriangle.IsBaseChange.isIso_map_symm
    (D.isBaseChange_map f (rfl : f ≫ v = v₂)) hξ hM
  refine (NatIso.isIso_map_iff (pullbackColourMapOfEq hm hσ) _).2 ?_
  exact inferInstanceAs (IsIso ((pullbackColourMap hm σ).map _))

end SatakeTheory.RankOne.LanglandsSpectral.RankOne.DerivedPoint

end
