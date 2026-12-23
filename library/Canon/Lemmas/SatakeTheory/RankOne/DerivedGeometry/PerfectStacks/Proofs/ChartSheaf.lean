import Canon.Lemmas.CategoryTheory.Monoidal.IdempotentObject
import Canon.Lemmas.DerivedGeometry.DGModule.UnitScalars
import Canon.Lemmas.DerivedGeometry.PerfectStacks.ScalarSections
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.PointFunctor

/-!
# The structure sheaf of an affine open, pushed forward

On a prestack with affine diagonal the pushforward of the structure sheaf of an affine open is an
idempotent commutative algebra in the monoidal homotopy category of sheaves.  Its sections are the
functions on the open: at every point of the open the unit is inverted, and the section of a
function has the value the image of the function times that of the unit.

See more: Ben-Zvi–Francis–Nadler, Proposition 3.19.

## Main definitions and results

* `DerivedGeometry.PerfectStacks.chartSheaf`, `chartUnit`: the sheaf and its unit.
* `DerivedGeometry.PerfectStacks.chartSectionsEquiv`: its sections.
* `DerivedGeometry.PerfectStacks.pointFunctor_map_chartSectionsEquiv`: their values at points.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory InfinityCat
  InfinityCat.Operators
open scoped MonObj

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

open _root_.DerivedGeometry _root_.DerivedGeometry.PerfectStacks
open _root_.DerivedGeometry.Prestack

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Prestack k}
  (hY : IsSymmetricMonoidal (qcohProj X))

/-- Along an edge of dg points over `φ` the module at the end is the base change of that at the
start. -/
theorem nonempty_pointFunctor_edgeIso {y z : (dgPoints X : SSet.{u + 1}) _⦋0⦌}
    {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : (dgPoints.algebra X).app _ y = algebraVertex R)
    (hS : (dgPoints.algebra X).app _ z = algebraVertex S) (φ : R.1 ⟶ S.1) (e : SSet.Edge y z)
    (he : (dgPoints.algebra X).app _ e.edge = (algebraEdge φ).edge) :
    Nonempty (pointFunctor hY hS ≅
      pointFunctor hY hR ⋙ (hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor) := by
  have := quasicategory_moduleCategory S
  have := isEquivalence_underlyingToColours (qcohTensorCategory X hY)
  have := quasicategory_dgAlgebra k
  have := (qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
    exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
    exists_adjunction_baseChange X).1.quasicategory
  obtain ⟨i⟩ :=
    (areNaturallyEquivalent_pointValue φ hR hS e he).nonempty_iso_hoFunctor
  let i' : (hoFunctor.map (Prestack.pointValue hS)).toFunctor ≅
      (hoFunctor.map (Prestack.pointValue hR)).toFunctor ⋙
        (hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor :=
    i ≪≫ eqToIso (congrArg Cat.Hom.toFunctor
      (hoFunctor.map_comp (Prestack.pointValue hR) (moduleCategoryBaseChange φ)))
  unfold pointFunctor
  exact ⟨Functor.isoWhiskerLeft (underlyingToColours (qcohTensorCategory X hY)).inv i' ≪≫
    (Functor.associator _ _ _).symm⟩

variable (hdiag : HasAffineDiagonal X.proj) {y : (dgPoints X : SSet.{u + 1}) _⦋0⦌}
  (hy : IsAffineOpenPoint X y.1.1)

/-- The pushforward from the affine open. -/
def chartPushforward : Colours (isOperatorCategory_homotopyIndex
    (moduleTensorCategoryAt ((dgPoints.algebra X).app _ y))) ⥤ HomotopyQCoh X hY :=
  (exists_chartReflection hY hdiag hy).choose

/-- Pushforward is right adjoint to evaluation. -/
def chartAdjunction : evaluationColours hY y ⊣ chartPushforward hY hdiag hy :=
  (exists_chartReflection hY hdiag hy).choose_spec.choose

instance : (chartPushforward hY hdiag hy).Full :=
  (exists_chartReflection hY hdiag hy).choose_spec.choose_spec.1

instance : (chartPushforward hY hdiag hy).Faithful :=
  (exists_chartReflection hY hdiag hy).choose_spec.choose_spec.2.1

/-- The product of a sheaf local for the open with any sheaf is local. -/
theorem isIso_chartAdjunction_unit_tensor (W M : HomotopyQCoh X hY)
    (hW : IsIso ((chartAdjunction hY hdiag hy).unit.app W)) :
    IsIso ((chartAdjunction hY hdiag hy).unit.app (W ⊗ M)) :=
  (exists_chartReflection hY hdiag hy).choose_spec.choose_spec.2.2 W M hW

/-- The pushforward of the structure sheaf of the open. -/
def chartSheaf : HomotopyQCoh X hY :=
  (chartPushforward hY hdiag hy).obj (𝟙_ _)

/-- The restriction to the open. -/
def chartUnit : 𝟙_ (HomotopyQCoh X hY) ⟶ chartSheaf hY hdiag hy :=
  (chartAdjunction hY hdiag hy).unitAdjunct

/-- The structure sheaf of the open is idempotent. -/
theorem isIdempotentObject_chartUnit : IsIdempotentObject (chartUnit hY hdiag hy) :=
  (chartAdjunction hY hdiag hy).isIdempotentObject_unitAdjunct
    (isIso_chartAdjunction_unit_tensor hY hdiag hy)

instance : MonObj (chartSheaf hY hdiag hy) :=
  (isIdempotentObject_chartUnit hY hdiag hy).existsUnique_monObj.choose

/-- The unit of the algebra is the restriction. -/
theorem chartSheaf_one : η[chartSheaf hY hdiag hy] = chartUnit hY hdiag hy :=
  (isIdempotentObject_chartUnit hY hdiag hy).existsUnique_monObj.choose_spec.1

instance : IsCommMonObj (chartSheaf hY hdiag hy) :=
  (isIdempotentObject_chartUnit hY hdiag hy).isCommMonObj (chartSheaf_one hY hdiag hy)

instance : IsIso ((evaluationColours hY y).map η[chartSheaf hY hdiag hy]) := by
  rw [chartSheaf_one]
  exact (chartAdjunction hY hdiag hy).isIso_map_unitAdjunct

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (hR : (dgPoints.algebra X).app _ y = algebraVertex R)

/-- The module at the initial point is bijective on maps into a local sheaf. -/
theorem bijective_pointFunctor_map (A : HomotopyQCoh X hY) {W : HomotopyQCoh X hY}
    (hW : IsIso ((chartAdjunction hY hdiag hy).unit.app W)) :
    Function.Bijective fun f : A ⟶ W => (pointFunctor hY hR).map f := by
  obtain ⟨K, hK, ⟨i⟩, -⟩ := exists_pointFunctor_iso hY hR
  have := hK
  rw [show (fun f : A ⟶ W => (pointFunctor hY hR).map f) =
    (fun g => i.inv.app A ≫ g ≫ i.hom.app W) ∘ K.map ∘ (evaluationColours hY y).map from
      funext fun f => (NatIso.naturality_1 i f).symm]
  exact ((Iso.homCongr (i.app A) (i.app W)).bijective).comp
    (Function.Bijective.comp ⟨K.map_injective, K.map_surjective⟩
      ((chartAdjunction hY hdiag hy).bijective_map_of_local A))

include hR in
/-- The unit is inverted at every point of the open. -/
theorem isIso_pointFunctor_map_chartUnit {z : (dgPoints X : SSet.{u + 1}) _⦋0⦌}
    {S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hS : (dgPoints.algebra X).app _ z = algebraVertex S) (φ : R.1 ⟶ S.1) (e : SSet.Edge y z)
    (he : (dgPoints.algebra X).app _ e.edge = (algebraEdge φ).edge) :
    IsIso ((pointFunctor hY hS).map η[chartSheaf hY hdiag hy]) := by
  obtain ⟨K, -, ⟨i⟩, -⟩ := exists_pointFunctor_iso hY hR
  obtain ⟨j⟩ := nonempty_pointFunctor_edgeIso hY hR hS φ e he
  have : IsIso ((pointFunctor hY hR).map η[chartSheaf hY hdiag hy]) := by
    rw [← NatIso.naturality_1 i, Functor.comp_map]
    infer_instance
  rw [← NatIso.naturality_2 j, Functor.comp_map]
  infer_instance

variable [Preadditive (HomotopyQCoh X hY)] [MonoidalPreadditive (HomotopyQCoh X hY)]
  [HasBinaryBiproducts (HomotopyQCoh X hY)]

omit [MonoidalPreadditive (HomotopyQCoh X hY)] in
include hdiag hy in
/-- The module at the initial point is additive. -/
theorem additive_pointFunctor
    [Preadditive (hoFunctor.obj (moduleCategory R))] : (pointFunctor hY hR).Additive := by
  obtain ⟨K, hK, ⟨i⟩, -⟩ := exists_pointFunctor_iso hY hR
  have := hK
  have : (evaluationColours hY y).IsLeftAdjoint := (chartAdjunction hY hdiag hy).isLeftAdjoint
  have : (pointFunctor hY hR).IsLeftAdjoint := Functor.isLeftAdjoint_of_iso i
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (pointFunctor hY hR)
  exact Functor.additive_of_preservesBinaryBiproducts _

/-- The sections of the structure sheaf are the scalars, read at the initial point. -/
theorem exists_chartScalarSections :
    ∃ θ : R.1.zeroHomology ≃+* Sections (chartSheaf hY hdiag hy), ∀ t,
      (pointFunctor hY hR).map
          (show 𝟙_ (HomotopyQCoh X hY) ⟶ chartSheaf hY hdiag hy from θ t) =
        scalarEnd t _ ≫ (pointFunctor hY hR).map η[chartSheaf hY hdiag hy] := by
  have := quasicategory_dgAlgebra k
  have hst : IsStableCategory (moduleCategory R) := isStableCategory_moduleCategory R
  have := hst.quasicategory
  let : Preadditive (hoFunctor.obj (moduleCategory R)) := hoPreadditive hst
  have := hasFiniteBiproducts_hoFunctor hst
  have : HasBinaryBiproducts (hoFunctor.obj (moduleCategory R)) :=
    hasBinaryBiproducts_of_finite_biproducts _
  have := additive_pointFunctor hY hdiag hy hR
  obtain ⟨K, hK, ⟨i⟩, ⟨u⟩⟩ := exists_pointFunctor_iso hY hR
  -- the value of the unit is the algebra
  let v : (pointFunctor hY hR).obj (𝟙_ (HomotopyQCoh X hY)) ≅ hoObj (unitObject R) :=
    (i.app _).symm ≪≫ K.mapIso (Functor.Monoidal.εIso (evaluationColours hY y)).symm ≪≫ u
  have hσ : Function.Bijective fun t =>
      (scalarCenter R t).app ((pointFunctor hY hR).obj (𝟙_ (HomotopyQCoh X hY))) := by
    have h := (Iso.homCongr v.symm v.symm).bijective.comp (bijective_scalarEnd_unitObject (R := R))
    refine (congrArg Function.Bijective (funext fun t => ?_)).mp h
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ v.inv)
      (scalarEnd_naturality t v.hom)).trans (by simp; rfl))
  have hP := bijective_pointFunctor_map hY hdiag hy hR (𝟙_ (HomotopyQCoh X hY))
    (W := chartSheaf hY hdiag hy)
    (inferInstanceAs (IsIso ((chartAdjunction hY hdiag hy).unit.app
      ((chartPushforward hY hdiag hy).obj (𝟙_ _)))))
  have hη : IsIso ((pointFunctor hY hR).map η[chartSheaf hY hdiag hy]) := by
    rw [← NatIso.naturality_1 i, Functor.comp_map]
    infer_instance
  exact ⟨scalarSectionsEquiv (pointFunctor hY hR) (scalarCenter R) hP hη hσ,
    map_scalarSectionsEquiv (pointFunctor hY hR) (scalarCenter R) hP hη hσ⟩

/-- **The sections of the structure sheaf are the functions on the open.** -/
def chartSectionsEquiv : R.1.zeroHomology ≃+* Sections (chartSheaf hY hdiag hy) :=
  (exists_chartScalarSections hY hdiag hy hR).choose

/-- **The value of the section of a function at a point of the open** is the restriction of the
function times the value of the unit. -/
theorem pointFunctor_map_chartSectionsEquiv {z : (dgPoints X : SSet.{u + 1}) _⦋0⦌}
    {S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hS : (dgPoints.algebra X).app _ z = algebraVertex S) (φ : R.1 ⟶ S.1) (e : SSet.Edge y z)
    (he : (dgPoints.algebra X).app _ e.edge = (algebraEdge φ).edge) (t : R.1.zeroHomology) :
    (pointFunctor hY hS).map (show 𝟙_ (HomotopyQCoh X hY) ⟶ chartSheaf hY hdiag hy from
        chartSectionsEquiv hY hdiag hy hR t) =
      scalarEnd (CommDGAlgCat.zeroHomologyMap φ t) _ ≫
        (pointFunctor hY hS).map η[chartSheaf hY hdiag hy] := by
  obtain ⟨j⟩ := nonempty_pointFunctor_edgeIso hY hR hS φ e he
  have h₁ : (pointFunctor hY hR).map (show 𝟙_ (HomotopyQCoh X hY) ⟶ chartSheaf hY hdiag hy
      from chartSectionsEquiv hY hdiag hy hR t) =
        scalarEnd t _ ≫ (pointFunctor hY hR).map η[chartSheaf hY hdiag hy] :=
    (exists_chartScalarSections hY hdiag hy hR).choose_spec t
  rw [← NatIso.naturality_2 j, ← NatIso.naturality_2 j, Functor.comp_map, Functor.comp_map,
    h₁, Functor.map_comp, map_baseChange_scalarEnd, Category.assoc]
  have hn : j.hom.app (𝟙_ (HomotopyQCoh X hY)) ≫
      scalarEnd (CommDGAlgCat.zeroHomologyMap φ t) ((hoFunctor.map
        (moduleCategoryBaseChange φ)).toFunctor.obj ((pointFunctor hY hR).obj (𝟙_ _))) =
      scalarEnd (CommDGAlgCat.zeroHomologyMap φ t) _ ≫ j.hom.app (𝟙_ (HomotopyQCoh X hY)) :=
    scalarEnd_naturality (CommDGAlgCat.zeroHomologyMap φ t) (j.hom.app _)
  rw [reassoc_of% hn]

end SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

end
