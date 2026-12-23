import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.PowerParts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.PowerCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.PulledVectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.ConstantTuples

/-!
# Colours with poles at a point, as framed sheaves

Let `x` be a point of a proper curve.  A subset of the curve with a frame at `x`, made from one
further point, has this point and the value there.  Sheaves with poles at `x` on the curve and
sheaves for representations on the target pull back to these subsets.  The pushforwards of their
products to all subsets with a frame are colours with poles at `x`.

## Main definitions

* `SatakeTheory.CoarseFunctor.FramedFamily.freePoint`: the further points.
* `SatakeTheory.CoarseFunctor.FramedFamily.freeValue`: the value at a further point.
* `SatakeTheory.CoarseFunctor.framedPolar`: the colours with poles at `x`.

## Main results

* `SatakeTheory.CoarseFunctor.FramedFamily.isPullback_freePoint`: the fibre where the further points
  are `x`.
* `SatakeTheory.CoarseFunctor.hasOperator_framedPolar`: operators on the colours.
* `SatakeTheory.CoarseFunctor.hasSteps_framedPolar`: raising the bound for the poles.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DerivedGeometry
open DerivedGeometry.Prestack InfinityCat LanglandsSpectral LanglandsSpectral.RankOne
open LanglandsStatement Limits FurtherNotions AlgebraicGeometry.BeilinsonDrinfeld
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] uniqueLabels

/-- A tuple with one entry is a point of the curve. -/
instance isIso_tupleEntry {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} :
    IsIso (tupleEntry (X := X) (0 : Fin 1)) := by
  have h : IsIso (coord (𝟙 (power X (Labels.{u} 0))) ⟨0⟩) :=
    ⟨tuple fun _ => 𝟙 X, power_hom_ext fun i => by
      rw [coord_comp, coord_tuple, Category.comp_id, Subsingleton.elim i ⟨0⟩], by
      rw [← coord_comp, Category.comp_id, coord_tuple]⟩
  exact IsIso.comp_isIso' (tuplesPowerIso X (Labels.{u} 0)).isIso_hom
    (Functor.map_isIso (schemeDeRham k) (coord (𝟙 (power X (Labels.{u} 0))) ⟨0⟩))

namespace FramedFamily

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {x : (algebraPoints X).sections}
  {W E : Prestack k} (e : E ⟶ W) (he : SSet.leftFibrations (Prestack.Hom.points e)) (ι : Type u)
  [Finite ι] [Nonempty ι]

theorem forgetTuples_spreadProj : forgetTuples ι e he ≫ spreadProj X W ι =
    ((forgetFrame _ (pointValue x W) e he).app _ ≫ spreadOver.toBase X W _) ≫
      (functorDeRham k).map (SubsetFamily.union.snd : (withPoint x (.tuples X ι)).obj ⟶ _).index ≫
        (tuplesMarks X ι).inv := by
  have h₁ : (tuplesSpreadIso X W ι).hom ≫ spreadProj X W ι =
      spreadOver.toBase X W _ ≫ (tuplesMarks X ι).inv :=
    ((Iso.comp_inv_eq (tuplesMarks X ι)).2 (((Iso.inv_comp_eq (tuplesSpreadIso X W ι)).1
      (tuplesSpreadIso_inv_toBase X W ι)).trans (Category.assoc _ _ _).symm)).symm
  have h₂ := spreadOver.shrink_toBase W
    (SubsetFamily.union.snd : (withPoint x (.tuples X ι)).obj ⟶ _).index
    (SubsetFamily.union.snd : (withPoint x (.tuples X ι)).obj ⟶ _).subset_le
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ((Category.assoc _ _ _).trans
    (Eq.trans ?_ (Category.assoc _ _ _).symm)))
  refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans
    (Category.assoc _ _ _)))

/-- **The framed tuple with all entries `x`** is the fibre of framed tuples over this point. -/
theorem isPullback_constantTuple :
    IsPullback (Prestack.Hom.points (Prestack.toPoint ((framedSpreads x e he).obj (𝟙_ _))))
      (Prestack.Hom.points ((framedSpreads x e he).map (constantTuple x ι)))
      (Prestack.Hom.points (constantPoint ι x))
      (Prestack.Hom.points (forgetTuples ι e he ≫ spreadProj X W ι)) := by
  have h {Y Z : Prestack k} (i : Y ≅ Z) : IsIso (Prestack.Hom.points i.hom) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map i.hom))
  let f := constantTuple x ι
  have hf : f.hom.index ≫ (withPoint x (.tuples X ι)).obj.subset = (point x).obj.subset := by
    ext R
    exact Subtype.ext ((congrArg ({x.1 R} ∪ ·) Set.range_const).trans (Set.union_self _))
  have sq₁ := isPullback_forgetFrame (pointValue x W) e he f
  have sq₂ := spreadOver.isPullback_shrink_toBase W f.hom.index hf f.hom.subset_le
  have sq₃ : IsPullback f.hom.index (𝟙 _)
      (SubsetFamily.union.snd : (withPoint x (.tuples X ι)).obj ⟶ _).index
      (pointTuple x ι).index :=
    IsPullback.of_forall_isPullback_app fun R => (Types.isPullback_iff _ _ _ _).2
      ⟨rfl, fun _ _ _ => rfl, fun p q h => ⟨PUnit.unit, Prod.ext rfl h.symm, rfl⟩⟩
  have sq₄ : IsPullback (Prestack.Hom.points ((functorDeRham k).map (pointTuple x ι).index))
      (Prestack.Hom.points (pointDeRham x).hom) (Prestack.Hom.points (tuplesMarks X ι).inv)
      (Prestack.Hom.points (constantPoint ι x)) :=
    @IsPullback.of_vert_isIso _ _ _ _ _ _ _ _ _ _ (h (pointDeRham x)) (h (tuplesMarks X ι).symm)
      ⟨congrArg Prestack.Hom.points ((pointDeRham x).hom_inv_id_assoc
        ((functorDeRham k).map (pointTuple x ι).index ≫ (tuplesMarks X ι).inv)).symm⟩
  have sq := ((sq₁.paste_vert sq₂).paste_vert ((Prestack.isPullback_functorDeRham sq₃).paste_vert
    sq₄)).flip
  rw [forgetTuples_spreadProj]
  have e' := Prestack.toPoint_ext (((forgetFrame _ (pointValue x W) e he).app (point x) ≫
    spreadOver.toBase X W _) ≫ (functorDeRham k).map (𝟙 _) ≫ (pointDeRham x).hom)
      (Prestack.toPoint _)
  rw [show Prestack.toPoint ((framedSpreads x e he).obj (𝟙_ _)) = _ from e'.symm]
  exact sq

/-- The frame at the point `x`, if there are no further points. -/
def framePoint : (framedSpreads x e he).obj (𝟙_ (FramedFamily x)) ⟶ E :=
  liftedPoint _ (pointValue x W) e he _

variable {ι} {Y : Prestack k} (r : tuplesDeRham X ι ⟶ Y)

/-- **The further points** of a subset with a frame, as points of a prestack `Y`. -/
def freePoint : (framedSpreads x e he).obj (withPoint x (.tuples X ι)) ⟶ Y :=
  forgetTuples ι e he ≫ spreadProj X W ι ≫ r

/-- The value at a further point. -/
def freeValue (i : ι) : (framedSpreads x e he).obj (withPoint x (.tuples X ι)) ⟶ W :=
  forgetTuples ι e he ≫ Tori.entryValue X W i

theorem framePoint_comp_eq (i : ι) : framePoint e he ≫ e =
    (framedSpreads x e he).map (constantTuple x ι) ≫ freeValue e he i :=
  (constantSpread_entryValue ι e he i).symm.trans (Category.assoc _ _ _)

variable {r} {z : Prestack.point k ⟶ Y} (hz : constantPoint ι x ≫ r = z)

include hz

theorem toPoint_comp_eq : Prestack.toPoint _ ≫ z =
    (framedSpreads x e he).map (constantTuple x ι) ≫ freePoint e he r := by
  subst hz
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ r) (constantSpread_spreadProj ι e he).symm).trans (Category.assoc _ _ _))

variable [IsIso r]

/-- The framed tuple is the fibre over its point. -/
theorem isPullback_freePoint :
    IsPullback (Prestack.Hom.points (Prestack.toPoint ((framedSpreads x e he).obj (𝟙_ _))))
      (Prestack.Hom.points ((framedSpreads x e he).map (constantTuple x ι)))
      (Prestack.Hom.points z) (Prestack.Hom.points (freePoint e he r)) := by
  have : IsIso (Prestack.Hom.points r) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map r))
  have sq : IsPullback (𝟙 _) (Prestack.Hom.points (constantPoint ι x)) (Prestack.Hom.points z)
      (Prestack.Hom.points r) :=
    .of_horiz_isIso ⟨(Category.id_comp _).trans (congrArg Prestack.Hom.points hz.symm)⟩
  have h := (isPullback_constantTuple (x := x) e he ι).paste_horiz sq
  rw [Category.comp_id] at h
  exact h

/-- The point of the curve is a universally left adjointable left fibration. -/
theorem isUniversallyLeftAdjointable_curvePoint [CharZero k] [IsProper X.hom] :
    IsUniversallyLeftAdjointable z ∧ SSet.leftFibrations (Prestack.Hom.points z) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have h : IsIso (Prestack.Hom.points (inv r)) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map (inv r)))
  have h' : IsIso (Prestack.Hom.points r) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map r))
  have hr : IsPointwiseEquivalence (inv r) :=
    isPointwiseEquivalence_of_rlp (MorphismProperty.rlp_of_isIso _ _)
  refine ⟨(isUniversallyLeftAdjointable_toTuples X (constantPoint ι x)).of_square
    (isPointwiseEquivalence_id _) hr ((Category.id_comp _).trans ((IsIso.eq_comp_inv _).2 hz)), ?_⟩
  rw [← hz]
  exact MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _ (leftFibrations_toTuples X _)
    (MorphismProperty.rlp_of_isIso _ _)

end FramedFamily

section Vectors

open FramedFamily

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours commShiftPullback
  isTriangulated_pullbackColourMap linearColours monoidalLinearColours linear_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] {x : (algebraPoints X).sections} {W E : Prestack k} (e : E ⟶ W)
  (he : SSet.leftFibrations (Prestack.Hom.points e)) {ι : Type u} [Finite ι] [Nonempty ι]
  {Y : Prestack k} {r : tuplesDeRham X ι ⟶ Y} {z : Prestack.point k ⟶ Y}
  (hz : constantPoint ι x ≫ r = z)

section Universal

variable [IsIso r] {s : ColoursQCoh hm Y} {u : 𝟙_ _ ⟶ (pullbackColourMap hm z).obj s}
  (hu : (pullbackColourMap hm z).IsUniversalArrowTo u)

include hu in
/-- **Universal vectors** at the point are universal for framed tuples, also after tensor
products. -/
theorem isUniversalArrowTo_freePoint
    (K : ColoursQCoh hm ((framedSpreads x e he).obj (withPoint x (.tuples X ι)))) :
    (pullbackColourMap hm ((framedSpreads x e he).map (constantTuple x ι))).IsUniversalArrowTo
      (pullVector (toPoint_comp_eq e he hz) u ▷
        (pullbackColourMap hm ((framedSpreads x e he).map (constantTuple x ι))).obj K ≫
          Functor.LaxMonoidal.μ (pullbackColourMap hm
            ((framedSpreads x e he).map (constantTuple x ι))) _ K) :=
  let ⟨h₁, h₂⟩ := isUniversallyLeftAdjointable_curvePoint hz
  isUniversalArrowTo_pullVector _ h₁ h₂ (isPullback_freePoint e he hz) hu K

variable (i : ι) {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R : RepresentationVectors (pullbackColourMap hm e) k H} {V : FDComod.{u, u} k H} {n : ℕ}
  {b : Module.Basis (Fin n) k V}
  (hR : ∀ M, Function.Bijective
    fun (g : (pullbackColourMap hm e).obj (R.obj V) ⟶ M) j => R.vector V (b.coord j) ≫ g)

include hu hR in
/-- **Maps from a bundle at the point** are given by their values at the point. -/
theorem bijective_comp_freePoint
    (M : ColoursQCoh hm ((framedSpreads x e he).obj (withPoint x (.tuples X ι)))) :
    Function.Bijective fun (φ : (R.pull (framePoint_comp_eq e he i)).obj V ⊗
        (pullbackColourMap hm (freePoint e he r)).obj s ⟶ M) j =>
      vectorMul (pullbackColourMap hm ((framedSpreads x e he).map (constantTuple x ι)))
        ((R.pull (framePoint_comp_eq e he i)).vector V (b.coord j))
          (pullVector (toPoint_comp_eq e he hz) u) ≫
        (pullbackColourMap hm ((framedSpreads x e he).map (constantTuple x ι))).map φ :=
  RepresentationVectors.bijective_pull _ hR (isUniversalArrowTo_freePoint e he hz hu) M

end Universal

attribute [local instance] commShiftLeftColours isTriangulatedLeftColours commShiftToColours
  isTriangulated_toColours Hom.monoid Hom.commMonoid

variable {H : Type u} [CommRing H] [HopfAlgebra k H] (i : ι)
  (R : RepresentationVectors (pullbackColourMap hm e) k H)
  (D : PoleVectors (pullbackColourMap hm z))

/-- **The colours with poles at the point**, as framed sheaves. -/
def framedPolar : PolarColours k H
    (StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (all x)))) :=
  .ofPush (F := framedPullbacks hm e he) (E' := toColours hm _) (hasPush_tuples e he ι hm)
    (constantTuple_comp_toAll x ι) (toAll_mul_self _) (R.pull (framePoint_comp_eq e he i))
      (D.pull (toPoint_comp_eq e he hz))

theorem framedPolar_eq : framedPolar e he hz i R D =
    .ofPush (F := framedPullbacks hm e he) (E' := toColours hm _) (hasPush_tuples e he ι hm)
      (constantTuple_comp_toAll x ι) (toAll_mul_self _) (R.pull (framePoint_comp_eq e he i))
        (D.pull (toPoint_comp_eq e he hz)) :=
  rfl

variable {D}

/-- Operators on sheaves with poles are operators on the colours. -/
theorem hasOperator_framedPolar {m : ℤ → ℤ → k} {n : ℕ} (h : D.HasOperator m n) :
    (framedPolar e he hz i R D).HasOperator m n := by
  rw [framedPolar_eq]
  exact PolarColours.hasOperator_ofVectors _ _ _ _ (h.pull (toPoint_comp_eq e he hz))

variable {R} [IsIso r] {s : ColoursQCoh hm Y} {u : 𝟙_ _ ⟶ (pullbackColourMap hm z).obj s}
  (hu : (pullbackColourMap hm z).IsUniversalArrowTo u) (hD : D.HasSteps u) {V : FDComod.{u, u} k H}
  {n : ℕ} (b : Module.Basis (Fin n) k V)
  (hR : ∀ M, Function.Bijective
    fun (g : (pullbackColourMap hm e).obj (R.obj V) ⟶ M) j => R.vector V (b.coord j) ≫ g)

include hu hD hR in
/-- **Raising the bound for the poles** of the colours. -/
theorem hasSteps_framedPolar : (framedPolar e he hz i R D).HasSteps b := by
  rw [framedPolar_eq]
  exact PolarColours.hasSteps_ofPush (F := framedPullbacks hm e he) (E' := toColours hm _)
    (hasPush_tuples e he ι hm) (constantTuple_comp_toAll x ι) (hD.pull (toPoint_comp_eq e he hz)) b
      (fun N => bijective_comp_freePoint e he hz hu i hR _) (toAll_mul_self _)

end Vectors

end SatakeTheory.CoarseFunctor

end
