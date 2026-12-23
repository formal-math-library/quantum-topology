import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.RelativeProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.AffineCohomology
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ImageUnit

/-!
# Cohomology of tensor products with inverse images of crystals

Let a prestack map to another one, and let `M` be a crystal on the second one that is a module in
one degree on a chart.  Then the cohomology modules of `M ⊗ F`, for the inverse image of `M`, are on
a chart that is smooth over the first one the products of those of `F` with the module.

## Main results

* `SatakeTheory.Transforms.exists_tensorProducts`: tensor products of crystals.
* `SatakeTheory.Transforms.exists_pullProducts`: products with inverse images.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsSpectral
  SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open DerivedCategory (singleFunctor)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SmoothCrystals (inverseImage functionsModule)
open MonoidalCategory (tensor)

noncomputable section

namespace SatakeTheory.Transforms

section Abstract

variable {V S J : Type*} [Category* V] [MonoidalCategory V] [BraidedCategory V] [Category* S]
  [Category* J] (L : S ⥤ V) [L.IsEquivalence] (N : J ⥤ V)

open MonoidalCategory in
/-- The braiding with a family of objects. -/
def braidingFamilyIso :
    N.prod (𝟭 V) ⋙ tensor V ≅ CategoryTheory.Prod.swap J V ⋙ (𝟭 V).prod N ⋙ tensor V :=
  NatIso.ofComponents (fun p => β_ (N.obj p.1) p.2) fun f =>
    BraidedCategory.braiding_naturality (N.map f.1) f.2

/-- Tensor products with a family of objects, in terms of an equivalent category. -/
def tensorFamilyIso : (N.prod (𝟭 V) ⋙ tensor V ⋙ L.inv) ⋙ L ≅
    CategoryTheory.Prod.swap J V ⋙ (L.inv ⋙ L).prod ((N ⋙ L.inv) ⋙ L) ⋙ tensor V :=
  Functor.isoWhiskerLeft (N.prod (𝟭 V) ⋙ tensor V) L.asEquivalence.counitIso ≪≫
    braidingFamilyIso N ≪≫ Functor.isoWhiskerLeft (CategoryTheory.Prod.swap J V)
      (Functor.isoWhiskerRight (NatIso.prod L.asEquivalence.counitIso.symm
        (Functor.isoWhiskerLeft N L.asEquivalence.counitIso.symm)) (tensor V))

end Abstract

variable {k : Type u} [Field k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

section Flat

attribute [local instance] functionsModule

variable {X : ClassicalPrestack k} {w : X.obj} [Algebra.Smooth k (X.p.obj w)] {n : ℕ}
  (c : CoordinateSystem k (X.p.obj w) (Fin n)) {J : Type*} [Category* J] {M : J ⥤ Crystals X}
  {κ : J ⥤ ModuleCat.{u} (differentialOperators k (X.p.obj w))}
  (hκ : ∀ j, Module.Projective (X.p.obj w) (κ.obj j))
  {d : ℤ} (β : M ⋙ Crystals.toStable X ⋙ chartComplex w ≅ κ ⋙ singleFunctor _ d) {i i' : ℤ}
  (hi : i' + d = i)

open MonoidalCategory in
include c hκ β hi in
/-- **Cohomology of tensor products on a chart** with crystals that are flat modules there. -/
theorem exists_tensorProducts :
    ∃ τ : ∀ (j : J) (F : Crystals X), (pointCohomology w i').obj F →+ κ.obj j →+
        (pointCohomology w i).obj (M.obj j ⊗ F),
      (∀ {j j' : J} (f : j ⟶ j') {F F' : Crystals X} (g : F ⟶ F') x (y : κ.obj j),
        (pointCohomology w i).map (M.map f ⊗ₘ g) (τ j F x y) =
          τ j' F' ((pointCohomology w i').map g x) (κ.map f y)) ∧
      ∀ j F, IsOperatorProduct (τ j F) := by
  have := quasicategory_dgAlgebra k
  let E := crystal k (X.p.obj w)
  let β' : (M ⋙ Crystals.toStable X) ⋙ chartRestriction w ≅ κ ⋙ singleFunctor _ d ⋙ E :=
    Functor.isoWhiskerLeft (M ⋙ Crystals.toStable X ⋙ chartRestriction w)
      E.asEquivalence.counitIso.symm ≪≫ Functor.isoWhiskerRight β E
  exact exists_chartProducts (isCoCartesianFamily_moduleFamilyProj k)
    (tensorFamilyIso (Crystals.ofStable X) M) c hκ β' hi

end Flat

section Pull

variable {X Y : ClassicalPrestack k} (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) {b : Y.obj}
  {w : X.obj} [Algebra.Smooth k (Y.p.obj b)] [Algebra.Smooth k (X.p.obj w)] (m : b ⟶ f.obj w)
  (hm : (imageMap f m).hom.toRingHom.Smooth) {J : Type*} [Category* J] {M : J ⥤ Crystals Y}
  {μ : J ⥤ ModuleCat.{u} (differentialOperators k (Y.p.obj b))}
  {d : ℤ} (β : M ⋙ Crystals.toStable Y ⋙ chartComplex b ≅ μ ⋙ singleFunctor _ d)

include hm β in
/-- **Inverse images of crystals that are modules on a chart**, along a smooth map of charts. -/
theorem nonempty_pull_single_iso :
    letI := (imageMap f m).hom.toRingHom.toAlgebra
    haveI : IsScalarTower k (Y.p.obj b) (X.p.obj w) :=
      IsScalarTower.of_algebraMap_eq fun c => ((imageMap f m).hom.commutes c).symm
    Nonempty ((M ⋙ Crystals.pull f) ⋙ Crystals.toStable X ⋙ chartComplex w ≅
      (μ ⋙ inverseImage k (Y.p.obj b) (X.p.obj w)) ⋙ singleFunctor _ d) := by
  let := (imageMap f m).hom.toRingHom.toAlgebra
  have : IsScalarTower k (Y.p.obj b) (X.p.obj w) :=
    IsScalarTower.of_algebraMap_eq fun c => ((imageMap f m).hom.commutes c).symm
  have : Algebra.Smooth (Y.p.obj b) (X.p.obj w) := hm
  have : Module.Flat (Y.p.obj b) (X.p.obj w) := inferInstance
  obtain ⟨_, _⟩ := SmoothCrystals.preservesFiniteLimits_colimits_inverseImage (k := k)
    (R := Y.p.obj b) (S := X.p.obj w)
  obtain ⟨e⟩ := nonempty_chartComplex_pull f m
  obtain ⟨j⟩ := IsDerivedInverseImage.nonempty_iso_mapDerivedCategory
    (isInverseImageAlong_derivedPullback (imageMap f m).hom)
  let I := inverseImage k (Y.p.obj b) (X.p.obj w)
  exact ⟨Functor.isoWhiskerLeft M e.symm ≪≫ Functor.isoWhiskerRight β (derivedPullback _) ≪≫
    Functor.isoWhiskerLeft (μ ⋙ singleFunctor _ d) j ≪≫
      Functor.isoWhiskerLeft μ (I.mapDerivedCategorySingleFunctor d)⟩

variable {n : ℕ} (c : CoordinateSystem k (X.p.obj w) (Fin n)) {i i' : ℤ} (hi : i' + d = i)

open MonoidalCategory in
include hm c β hi in
/-- **Cohomology of tensor products with inverse images** of crystals that are flat modules on a
chart. -/
theorem exists_pullProducts
    (hμ : ∀ j, @Module.Projective (Y.p.obj b) _ (μ.obj j) _ (functionsModule (μ.obj j))) :
    ∃ ℓ : ∀ (j : J) (F : Crystals X), (pointCohomology w i').obj F →+ μ.obj j →+
        (pointCohomology w i).obj ((Crystals.pull f).obj (M.obj j) ⊗ F),
      (∀ {j j' : J} (a : j ⟶ j') {F F' : Crystals X} (g : F ⟶ F') x (y : μ.obj j),
        (pointCohomology w i).map ((Crystals.pull f).map (M.map a) ⊗ₘ g) (ℓ j F x y) =
          ℓ j' F' ((pointCohomology w i').map g x) (μ.map a y)) ∧
      ∀ j F, IsRelativeProduct (imageMap f m).hom (ℓ j F) := by
  let := (imageMap f m).hom.toRingHom.toAlgebra
  have : IsScalarTower k (Y.p.obj b) (X.p.obj w) :=
    IsScalarTower.of_algebraMap_eq fun c => ((imageMap f m).hom.commutes c).symm
  refine (nonempty_pull_single_iso f m hm β).elim fun β' => ?_
  exact exists_relativeProducts (H := pointCohomology w i')
    (P := ((M ⋙ Crystals.pull f).prod (𝟭 _) ⋙ tensor (Crystals X)) ⋙ pointCohomology w i)
    (exists_tensorProducts c (M := M ⋙ Crystals.pull f)
      (κ := μ ⋙ inverseImage k (Y.p.obj b) (X.p.obj w))
        (fun j => projective_inverseImage (hμ j)) β' hi)

omit M μ β in
open MonoidalCategory in
include hm c hi in
/-- Products with the inverse image of one crystal that is a flat module on a chart. -/
theorem exists_objectProducts {K : Crystals Y}
    {N : ModuleCat.{u} (differentialOperators k (Y.p.obj b))}
    (hN : @Module.Projective (Y.p.obj b) _ N _ (functionsModule N))
    (β : (chartComplex b).obj ((Crystals.toStable Y).obj K) ≅ (singleFunctor _ d).obj N) :
    ∃ ℓ : ∀ F : Crystals X, (pointCohomology w i').obj F →+ N →+
        (pointCohomology w i).obj ((Crystals.pull f).obj K ⊗ F),
      (∀ {F F' : Crystals X} (g : F ⟶ F') x (y : N),
        (pointCohomology w i).map (_ ◁ g) (ℓ F x y) =
          ℓ F' ((pointCohomology w i').map g x) y) ∧
      ∀ F, IsRelativeProduct (imageMap f m).hom (ℓ F) := by
  let M : Discrete PUnit.{1} ⥤ Crystals Y := Functor.fromPUnit K
  let μ : Discrete PUnit.{1} ⥤ ModuleCat.{u} (differentialOperators k (Y.p.obj b)) :=
    Functor.fromPUnit N
  let β' : M ⋙ Crystals.toStable Y ⋙ chartComplex b ≅ μ ⋙ singleFunctor _ d :=
    Discrete.natIso fun _ => β
  refine (exists_pullProducts f m hm β' c hi fun _ => hN).elim fun ℓ h =>
    ⟨ℓ ⟨⟨⟩⟩, fun {F F'} g x y => ?_, fun F => h.2 _ F⟩
  have h' : (Crystals.pull f).obj K ◁ g = (Crystals.pull f).map (𝟙 K) ⊗ₘ g :=
    (id_tensorHom _ g).symm.trans (congrArg (· ⊗ₘ g) ((Crystals.pull f).map_id K).symm)
  exact (congrArg (fun φ => (pointCohomology w i).map φ (ℓ ⟨⟨⟩⟩ F x y)) h').trans
    (h.1 (𝟙 (⟨⟨⟩⟩ : Discrete PUnit.{1})) g x y)

end Pull

end SatakeTheory.Transforms

end
