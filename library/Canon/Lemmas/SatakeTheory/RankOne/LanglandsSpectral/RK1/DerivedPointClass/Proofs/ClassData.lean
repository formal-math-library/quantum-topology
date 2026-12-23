import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.BaseChange
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Tensor
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ClosedPoint
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourInstances
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourSquare
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.PullbackColours

/-!
# Classes of sheaves over a derived point

For a prestack `W` over a derived point `O` the triangle on the unit of the closed point is the
base change of the one of `O`, so sheaves on `W` trivialised on the closed point have classes in
the maps from the unit to the pullback of the degree of `O`, naturally in `W`.

See more: Ben-Zvi, Francis and Nadler, Proposition 3.10 (base change and projection formula).

## Main definitions and results

* `DerivedPoint.triangle v`, `DerivedPoint.cls v t`: the triangle and the class;
* `DerivedPoint.cls_pullback`: naturality.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory Opposite SSet InfinityCat
  InfinityCat.Operators InfinityFoundations CommDGAlgCat DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack
open LanglandsSpectral.RankOne
open InfinityCat.SymmetricMonoidalInfinityCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) {X Y Z : Prestack k} {f : X ⟶ Y} {g : Y ⟶ Z}
  {h : X ⟶ Z}

/-- Pullback along a map equal to a composite. -/
def pullbackColourMapOfEq (e : f ≫ g = h) :
    pullbackColourMap hm h ≅ pullbackColourMap hm g ⋙ pullbackColourMap hm f :=
  eqToIso (congrArg (pullbackColourMap hm) e.symm) ≪≫ (pullbackColourMapComp hm f g).symm

instance (e : f ≫ g = h) : NatTrans.IsMonoidal (pullbackColourMapOfEq hm e).hom := by
  subst e
  simp only [pullbackColourMapOfEq, eqToIso_refl, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    Category.id_comp]
  infer_instance

/-- The comparison of pullbacks along an equation is an equality on colours. -/
theorem exists_pullbackColourMapOfEq_app (e : f ≫ g = h)
    (M : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm Z))) :
    ∃ p, (pullbackColourMapOfEq hm e).hom.app M = eqToHom p := by
  subst e
  obtain ⟨p, hp⟩ := exists_pullbackColourMapComp_app hm f g M
  refine ⟨p.symm, ?_⟩
  simp only [pullbackColourMapOfEq, eqToIso_refl, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    Category.id_comp]
  rw [← IsIso.Iso.inv_hom, NatIso.isIso_inv_app]
  simp [hp]

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {O : Prestack k}

namespace DerivedPoint

variable (D : DerivedPoint hm O) {W W₂ : Prestack k} (v : W ⟶ O) {v₂ : W₂ ⟶ O}

/-- Pushforward from the closed point. -/
def push : ColoursQCoh hm (D.closedPoint v) ⥤ ColoursQCoh hm W :=
  (exists_affineProjection hm (D.incl v) (D.leftFibrations_incl v)
    (D.isAffineMorphism_incl v)).choose

/-- Pullback to the closed point has pushforward as right adjoint. -/
def adj : pullbackColourMap hm (D.incl v) ⊣ D.push v :=
  (exists_affineProjection hm (D.incl v) (D.leftFibrations_incl v)
    (D.isAffineMorphism_incl v)).choose_spec.choose

/-- The projection formula for the closed point. -/
theorem isIso_projectionMap (B A) : IsIso ((D.adj v).projectionMap B A) :=
  (exists_affineProjection hm (D.incl v) (D.leftFibrations_incl v)
    (D.isAffineMorphism_incl v)).choose_spec.choose_spec B A

/-- Pushforward from the slice. -/
def basePush : ColoursQCoh hm D.base ⥤ ColoursQCoh hm O :=
  (exists_affineProjection hm D.baseIncl (pointSlice.leftFibrations_points O D.point)
    (isAffineMorphism_pointSlice_toBase O D.point D.exists_initial)).choose

/-- Pullback to the slice has pushforward as right adjoint. -/
def baseAdj : pullbackColourMap hm D.baseIncl ⊣ D.basePush :=
  (exists_affineProjection hm D.baseIncl (pointSlice.leftFibrations_points O D.point)
    (isAffineMorphism_pointSlice_toBase O D.point D.exists_initial)).choose_spec.choose

/-- A unit triangle of the slice, with degree the unit shifted by two. -/
theorem exists_baseTriangle :
    ∃ T : UnitTriangle D.baseAdj, Nonempty (T.degree ≅ (𝟙_ _)⟦(2 : ℤ)⟧) :=
  letI := (chosenColours hm O).commShift
  haveI := (chosenColours hm O).isTriangulated
  exists_unitTriangle_derivedPoint hm O (hoToColours hm O) rfl (suspensionHoQCoh hm O)
    (fun _ => Iff.rfl) D.initial_proj D.affine D.splits D.isStronglyInitial_dgPoint D.algebra_eq
    D.baseAdj

/-- The triangle on the unit of the derived point. -/
def baseTriangle : UnitTriangle D.baseAdj :=
  D.exists_baseTriangle.choose

/-- The degree of the classes is the shift by two of the unit. -/
theorem nonempty_degree_iso : Nonempty (D.baseTriangle.degree ≅ (𝟙_ _)⟦(2 : ℤ)⟧) :=
  D.exists_baseTriangle.choose_spec

/-- The square of the closed point over the slice. -/
def square : pullbackColourMap hm v ⋙ pullbackColourMap hm (D.incl v) ≅
    pullbackColourMap hm D.baseIncl ⋙ pullbackColourMap hm (D.toBase v) :=
  (exists_baseChangeSquare hm D.baseIncl (pointSlice.leftFibrations_points O D.point)
    (isAffineMorphism_pointSlice_toBase O D.point D.exists_initial) v
    (strictPullback.condition v D.baseIncl _).symm (D.isPullback v)).choose

/-- The square over the slice is monoidal, an equality on colours, and has invertible exchange. -/
theorem square_spec :
    NatTrans.IsMonoidal (D.square v).hom ∧ (∀ A, ∃ h, (D.square v).hom.app A = eqToHom h) ∧
      ∀ M, IsIso (D.baseAdj.exchangeMap (D.adj v) (D.square v).hom M) :=
  let h := (exists_baseChangeSquare hm D.baseIncl (pointSlice.leftFibrations_points O D.point)
    (isAffineMorphism_pointSlice_toBase O D.point D.exists_initial) v
    (strictPullback.condition v D.baseIncl _).symm (D.isPullback v)).choose_spec
  ⟨h.1, h.2.1, h.2.2 D.baseAdj (D.adj v)⟩

/-- The triangle of the slice changes base to the closed point. -/
theorem exists_triangle : ∃ (T : UnitTriangle (D.adj v))
    (l : (pullbackColourMap hm (D.toBase v)).obj D.baseTriangle.degree ≅ T.degree),
      D.baseTriangle.IsBaseChange T (D.square v) l.hom :=
  haveI := (D.square_spec v).1
  haveI := (D.square_spec v).2.2 (𝟙_ _)
  haveI := (D.square_spec v).2.2 D.baseTriangle.degree
  UnitTriangle.exists_isBaseChange (D.square v) D.baseTriangle
    (app_unit_comp_map_η (D.square v).hom)

/-- The triangle on the unit of the closed point. -/
def triangle : UnitTriangle (D.adj v) :=
  (D.exists_triangle v).choose

/-- The degree of the closed point is pulled back from the slice. -/
def degreeIso : (pullbackColourMap hm (D.toBase v)).obj D.baseTriangle.degree ≅
    (D.triangle v).degree :=
  (D.exists_triangle v).choose_spec.choose

/-- The triangle of the closed point is the base change of that of the slice. -/
theorem isBaseChange : D.baseTriangle.IsBaseChange (D.triangle v) (D.square v)
    (D.degreeIso v).hom :=
  (D.exists_triangle v).choose_spec.choose_spec

/-- **The class** of a trivialisation on the closed point. -/
def cls {M : ColoursQCoh hm W} (t : (pullbackColourMap hm (D.incl v)).obj M ≅ 𝟙_ _) :
    𝟙_ (ColoursQCoh hm (D.closedPoint v)) ⟶ (pullbackColourMap hm (D.toBase v)).obj
        D.baseTriangle.degree :=
  (D.triangle v).classOf t ≫ (D.degreeIso v).inv

variable {v} (f : W₂ ⟶ W) (hf : f ≫ v = v₂)

/-- A square of pullbacks between closed points with invertible exchange. -/
theorem exists_mapSquare :
    ∃ c : pullbackColourMap hm f ⋙ pullbackColourMap hm (D.incl v₂) ≅
        pullbackColourMap hm (D.incl v) ⋙ pullbackColourMap hm (D.map f hf),
      NatTrans.IsMonoidal c.hom ∧ (∀ A, ∃ h, c.hom.app A = eqToHom h) ∧
      ∀ M, IsIso ((D.adj v).exchangeMap (D.adj v₂) c.hom M) :=
  let ⟨c, h₁, h₂, h₃⟩ := exists_baseChangeSquare hm (D.incl v) (D.leftFibrations_incl v)
    (D.isAffineMorphism_incl v) f (D.map_incl f hf) (D.isPullback_map f hf)
  ⟨c, h₁, h₂, h₃ (D.adj v) (D.adj v₂)⟩

/-- The square of closed points. -/
def mapSquare : pullbackColourMap hm f ⋙ pullbackColourMap hm (D.incl v₂) ≅
    pullbackColourMap hm (D.incl v) ⋙ pullbackColourMap hm (D.map f hf) :=
  (D.exists_mapSquare f hf).choose

/-- The square between closed points is monoidal, an equality on colours,
and has invertible exchange. -/
theorem mapSquare_spec :
    NatTrans.IsMonoidal (D.mapSquare f hf).hom ∧
      (∀ A, ∃ h, (D.mapSquare f hf).hom.app A = eqToHom h) ∧
      ∀ M, IsIso ((D.adj v).exchangeMap (D.adj v₂) (D.mapSquare f hf).hom M) :=
  (D.exists_mapSquare f hf).choose_spec

/-- The triangle of a prestack mapping to `W` is the base change of that of `W`. -/
theorem isBaseChange_map :
    (D.triangle v).IsBaseChange (D.triangle v₂) (D.mapSquare f hf)
      ((pullbackColourMap hm (D.map f hf)).map (D.degreeIso v).inv ≫
        (pullbackColourMapOfEq hm (D.map_toBase f hf)).inv.app D.baseTriangle.degree ≫
          (D.degreeIso v₂).hom) := by
  have := (D.square_spec v).2.2 (𝟙_ _)
  exact UnitTriangle.IsBaseChange.of_comp_eqToHom (adj := D.baseAdj) (adj' := D.adj v)
    (adj'' := D.adj v₂) (c₁ := D.square v) (c₂ := D.mapSquare f hf) (c₃ := D.square v₂)
    (T₀ := D.baseTriangle) (T₁ := D.triangle v) (T₂ := D.triangle v₂) (l₁ := D.degreeIso v)
    (l₃ := D.degreeIso v₂) (D.isBaseChange v) (D.isBaseChange v₂)
    (pullbackColourMapOfEq hm hf) (pullbackColourMapOfEq hm (D.map_toBase f hf))
    (D.square_spec v).2.1 (D.mapSquare_spec f hf).2.1 (D.square_spec v₂).2.1
    (exists_pullbackColourMapOfEq_app hm hf)
    (exists_pullbackColourMapOfEq_app hm (D.map_toBase f hf))

/-- **The class is natural.** -/
theorem cls_pullback {M : ColoursQCoh hm W}
    (t : (pullbackColourMap hm (D.incl v)).obj M ≅ 𝟙_ _) :
    D.cls v₂ ((D.mapSquare f hf).app M ≪≫ (pullbackColourMap hm (D.map f hf)).mapIso t ≪≫
        (Functor.Monoidal.εIso (pullbackColourMap hm (D.map f hf))).symm) =
      ε (pullbackColourMap hm (D.map f hf)) ≫ (pullbackColourMap hm (D.map f hf)).map (D.cls v t) ≫
        (pullbackColourMapOfEq hm (D.map_toBase f hf)).inv.app D.baseTriangle.degree := by
  exact (D.isBaseChange_map f hf).classOf_comp_inv _ t

end DerivedPoint

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
