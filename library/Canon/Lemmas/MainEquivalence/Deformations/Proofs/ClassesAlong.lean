import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ClassAlong
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.DerivationClasses
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.DerivedThickening
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.PointClassesOfCurve
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.SectionsInClasses
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ShiftDerivedPoint
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.VectorsOfProducts

/-!
# Classes along deformations as operators at a point of the curve

Let an operator on a sheaf on local systems continue the universal derivation of representations at
a point of the curve.  Then it gives the class of the sheaf along each deformation of degree one of
a point, by one map of its coefficients, which gives the classes of all representations, too.

## Main results

* `SatakeTheory.MainEquivalence.exists_classAlong_thickening`: first-order thickenings of a family.
* `SatakeTheory.MainEquivalence.exists_classAlong`: deformations of a point.
* `SatakeTheory.MainEquivalence.exists_isClassAlong`: sections that these classes kill.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial AlgebraicGeometry DerivedGeometry InfinityCat
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne
  SatakeTheory.Tori SatakeTheory.CoarseFunctor HopfAlgebra Functor.OplaxMonoidal
open SSet (edgeClass hoObj Quasicategory)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- The universal derivation reaches the Lie algebra. -/
theorem NaturalDerivation.IsUniversal.reachesLieAlgebra {k A : Type u} [Field k] [CommRing A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    {w : NaturalDerivation (𝟭 (FDComod.{u, u} k A)) (coadjointComodule k A)} (hw : w.IsUniversal) :
    w.ReachesLieAlgebra :=
  fun ξ => ⟨Module.Dual.eval k (PointDerivation k A) ξ, fun V v => hw V ξ v⟩

/-- Maps with coefficients along a composite of monoidal functors. -/
private theorem withCoefficients_eq_of_iso {K C C' : Type*} [Category* K] [Category* C]
    [Category* C'] [MonoidalCategory K] [MonoidalCategory C] [MonoidalCategory C'] {W : K ⥤ C}
    [W.Monoidal] {W' : K ⥤ C'} [W'.Monoidal] {G : C ⥤ C'} [G.Monoidal] (e : W' ≅ W ⋙ G)
    [NatTrans.IsMonoidal e.hom] {M N t : K} {L : C} {L' : C'} (θ : M ⟶ N ⊗ t) (κ : W.obj t ⟶ L)
    (l : G.obj L ⟶ L') :
    withCoefficients W' θ (e.hom.app t ≫ G.map κ ≫ l) =
      e.hom.app M ≫ G.map (withCoefficients W θ κ) ≫ δ G _ _ ≫ (e.inv.app N ⊗ₘ l) := by
  let e' : 𝟭 K ⋙ W' ≅ W ⋙ G := W'.leftUnitor ≪≫ e
  have : NatTrans.IsMonoidal e'.hom :=
    inferInstanceAs (NatTrans.IsMonoidal (W'.leftUnitor.hom ≫ e.hom))
  simpa [e'] using withCoefficients_baseChange e' θ κ l

/-- The slice under an edge, in the slice under its start, maps to the slice under its end. -/
private theorem exists_toSlice_edgeVertex {k : Type u} [CommRing k] {Y : Prestack k}
    {x σ : Y.points _⦋0⦌} (e : SSet.Edge x σ) :
    ∃ u : pointSlice (pointSlice Y x) (altSlice.edgeVertex x e) ⟶ pointSlice Y σ,
      u ≫ pointSlice.toBase Y σ = pointSlice.toBase _ _ ≫ pointSlice.toBase Y x ∧
        (Hom.points u).app _ (pointSlice.identityPoint _ _) = pointSlice.identityPoint Y σ ∧
          InfinityCat.IsEquivalence (Hom.points u) := by
  have := pointSlice.quasicategory_base Y
  have := pointSlice.quasicategory_base (pointSlice Y x)
  let z : (pointSlice Y x).points _⦋0⦌ := altSlice.edgeVertex x e
  let t := pointSlice.toBase (pointSlice Y x) z ≫ pointSlice.toBase Y x
  have ht : SSet.leftFibrations (Hom.points t) :=
    SSet.leftHornInclusions.{u + 1}.rlp.comp_mem _ _ (pointSlice.leftFibrations_points _ _)
      (pointSlice.leftFibrations_points _ _)
  have hz := HomInitial.isStronglyInitial_identity z
  obtain ⟨f, hf, hfz⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial
    (pointSlice.leftFibrations_points Y σ) (Hom.points t) hz (pointSlice.identityPoint Y σ)
    (((congrArg ((Hom.points (pointSlice.toBase Y x)).app _)
      (pointSlice.toBase_identityPoint _ z)).trans
        ((SSet.yonedaEquiv_const σ).trans (SSet.yonedaEquiv_const σ).symm)).symm)
  refine ⟨ObjectProperty.homMk (Over.homMk f ?_), ObjectProperty.hom_ext _
    (Over.OverMorphism.ext hf), hfz, ?_⟩
  · exact (congrArg (f ≫ ·) (Hom.points_proj (pointSlice.toBase Y σ))).symm.trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ Y.proj) hf).trans (Hom.points_proj t)))
  · exact SSet.leftFibrations.isEquivalence_of_isStronglyInitial ht
      (pointSlice.leftFibrations_points Y σ) _ hf hz
      (hfz ▸ HomInitial.isStronglyInitial_identity σ)

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback

section Restriction

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {P O S Y : Prestack k} {u : P ⟶ S} {σ : S ⟶ Y}
  {ι : P ⟶ O} {f : O ⟶ Y} (hu : u ≫ σ = ι ≫ f) {L : ColoursQCoh hm S} {T : ColoursQCoh hm Y}

/-- All maps of coefficients are restricted ones along an equivalence. -/
private theorem exists_restrictedCoefficients_eq (hu' : InfinityCat.IsEquivalence (Hom.points u))
    {N : ColoursQCoh hm P} (l : (pullbackColourMap hm u).obj L ≅ N)
    (κ' : (pullbackColourMap hm f ⋙ pullbackColourMap hm ι).obj T ⟶ N) :
    ∃ κ : (pullbackColourMap hm σ).obj T ⟶ L, restrictedCoefficients hu l.hom κ = κ' := by
  have := isEquivalence_pullbackColourMap hm u hu'
  obtain ⟨κ, hκ⟩ := (pullbackColourMap hm u).map_surjective
    ((pullbackSquare hm hu).inv.app T ≫ κ' ≫ l.inv)
  refine ⟨κ, ?_⟩
  rw [restrictedCoefficients, hκ, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Iso.hom_inv_id_app_assoc]

/-- An operator that gives a class by restricted coefficients, on the other family. -/
theorem GivesClass.isDeformationClass_restrict {G : ColoursQCoh hm P ⥤ ColoursQCoh hm O}
    {adj : pullbackColourMap hm ι ⊣ G} {U : UnitTriangle adj} {A : Type*} [Category* A]
    {R : A ⥤ ColoursQCoh hm O} {M : ColoursQCoh hm Y} {b : M ⟶ M ⊗ T}
    {κ : (pullbackColourMap hm σ).obj T ⟶ L} {l : (pullbackColourMap hm u).obj L ⟶ U.degree}
    (h : GivesClass U R (pullbackColourMap hm f) (restrictedCoefficients hu l κ) b) :
    IsDeformationClass U R (M := (pullbackColourMap hm f).obj M)
      ((pullbackSquare hm hu).hom.app M ≫ (pullbackColourMap hm u).map
        (withCoefficients (pullbackColourMap hm σ) b κ) ≫ δ _ _ _ ≫
          ((pullbackSquare hm hu).inv.app M ⊗ₘ l)) :=
  withCoefficients_eq_of_iso (pullbackSquare hm hu) b κ l ▸ h

end Restriction

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {G : (TrivialTorsors.sections k H : SSet.{u + 1}) ⟶ (QCohTensor BG : SSet.{u + 1})}
  (hH : IsReductive k H) (hη : IsClassifyingStack k H η) (hG : IsRealisation η G)
  {K : CommAlgCat.{u} k} (hK : Function.Bijective (algebraMap k K))
  {w : NaturalDerivation (𝟭 (FDComod.{u, u} k H)) (coadjointComodule k H)} (hw : w.IsUniversal)
  {z : point k ⟶ tuplesDeRham X PUnit.{u + 1}} {F : sheafColours (tuplesDeRham X PUnit.{u + 1})}
  {ℓ : sheafColours (point k)} {τ : 𝟙_ _ ⟶ F} {χ : F ⟶ (constantColour _).obj ℓ}
  (hℓ : Nonempty (ℓ ≅ (MainEquivalence.toColours _).obj ((hoObj (structureSheaf (point k)) :
    StableHomotopy (isStableCategory_qcoh (point k)))⟦(2 : ℤ)⟧)))
  (hz : IsPointClass z τ χ)
  {γ : (ColourProduct.pointValues X hG.sheaves).obj (coadjointComodule k H) ⟶
    (LanglandsSpectral.colourPullback (forgetTuple X BG PUnit)).obj (pointCoefficients z ℓ
      ((ColourProduct.pointValues X hG.sheaves).obj (coadjointComodule k H)))}
  (hγ : IsPointGysin z τ χ γ) {M : ColoursQCoh hm (localSystems X BG)}
  {b : M ⟶ M ⊗ pointCoefficients z ℓ
    ((ColourProduct.pointValues X hG.sheaves).obj (coadjointComodule k H))}
  (hb : ContinuesDerivation hG.sheaves w γ b)

include hH hη hw hℓ hz hγ hb

/-- **The class along a first-order thickening** of a family in degree two, as an operator at the
point `z` of the curve.  There this operator gives the classes of all representations. -/
theorem exists_classAlong_thickening {S : Prestack k} {σ : S ⟶ localSystems X BG}
    (hM : HasVectorsFrom (Set.range fun i : ℤ => (MainEquivalence.toColours _).obj
      ((hoObj (structureSheaf (localSystems X BG)))⟦i⟧)) (fun _ g => IsOperatorOn
        (fun U => withCoefficients (ColourProduct.pointValues X hG.sheaves) (w.app U) γ) g)
      (pullbackColourMap hm σ) M) {L : ColoursQCoh hm S} (hL : Nonempty (L ≅ (𝟙_ _)⟦(2 : ℤ)⟧))
    {O : Prestack k} (D : SplitThickening hm O) (hD : IsPointwiseEquivalence (toPoint D.closed))
    (hD' : Nonempty (D.triangle.degree ≅ (𝟙_ _)⟦(2 : ℤ)⟧)) {f : O ⟶ localSystems X BG}
    {u : D.closed ⟶ S} (hu : u ≫ σ = D.incl ≫ f) (hu' : InfinityCat.IsEquivalence (Hom.points u)) :
    ∃ (l : (pullbackColourMap hm u).obj L ≅ D.triangle.degree)
      (κ : (pullbackColourMap hm σ).obj (pointCoefficients z ℓ
        ((ColourProduct.pointValues X hG.sheaves).obj (coadjointComodule k H))) ⟶ L),
      (∀ U, D.GivesClassOver f (restrictedCoefficients hu l.hom κ) (tuplesDeRham X PUnit)
        (withCoefficients (ColourProduct.pointValues X hG.sheaves) (w.app U) γ)) ∧
        IsDeformationClass D.triangle (pullbackColourMap hm D.retraction)
          (M := (pullbackColourMap hm f).obj M)
          ((pullbackSquare hm hu).hom.app M ≫ (pullbackColourMap hm u).map
            (withCoefficients (pullbackColourMap hm σ) b κ) ≫ δ _ _ _ ≫
              ((pullbackSquare hm hu).inv.app M ⊗ₘ l.hom)) := by
  obtain ⟨i⟩ := hL
  obtain ⟨l⟩ : Nonempty ((pullbackColourMap hm u).obj L ≅ D.triangle.degree) :=
    hD'.map fun j => (pullbackColourMap hm u).mapIso i ≪≫
      ((pullbackColourMap hm u).commShiftIso (2 : ℤ)).app _ ≪≫
        (shiftFunctor _ (2 : ℤ)).mapIso (Functor.Monoidal.εIso (pullbackColourMap hm u)).symm ≪≫
          j.symm
  have := hH.isSemisimple_comod
  have : Functor.Additive (D := ColoursQCoh hm BG) hG.sheaves :=
    additive_repColours hG.isSymMon hG.isEquivalence
  obtain ⟨κ', hκ'⟩ := IsPointGysin.exists_forall_givesClassOver hz hG.sheaves (hm := hm)
    (fun U => mem_bundleClasses_of_isRepresentationClass hη (hG.isRepresentationClass_sheaves U))
    hw.reachesLieAlgebra hγ D hD hℓ hD' f
  obtain ⟨κ, rfl⟩ := exists_restrictedCoefficients_eq hu hu' l κ'
  exact ⟨l, κ, hκ',
    GivesClass.isDeformationClass_restrict hu (hb.givesClass hκ' (hM.restrict hu' hu.symm))⟩

variable {σ : (localSystems X BG).points _⦋0⦌}
  (hM : HasVectorsFrom (Set.range fun i : ℤ => (MainEquivalence.toColours _).obj
    ((hoObj (structureSheaf (localSystems X BG)))⟦i⟧)) (fun _ g => IsOperatorOn
      (fun U => withCoefficients (ColourProduct.pointValues X hG.sheaves) (w.app U) γ) g)
    (pullbackColourMap hm (pointSlice.toBase _ σ)) M)
  {L : ColoursQCoh hm (pointSlice (localSystems X BG) σ)} (hL : Nonempty (L ≅ (𝟙_ _)⟦(2 : ℤ)⟧))

include hK hM hL

/-- **The class along a deformation of a point**, as an operator at the point `z` of the curve.
There this operator gives the classes of all representations. -/
theorem exists_classAlong (d : ShiftDeformation K (Fin 1 → K) σ) :
    ∃ (e : SSet.Edge (resolvedDGPoint d.point).1.1 σ)
      (D : DerivedPoint hm (pointSlice (localSystems X BG) (resolvedDGPoint d.point).1.1))
      (u : D.base ⟶ pointSlice (localSystems X BG) σ)
      (hu : u ≫ pointSlice.toBase _ σ = D.baseIncl ≫ pointSlice.toBase _ _)
      (l : (pullbackColourMap hm u).obj L ≅ D.baseTriangle.degree)
      (κ : (pullbackColourMap hm (pointSlice.toBase _ σ)).obj (pointCoefficients z ℓ
        ((ColourProduct.pointValues X hG.sheaves).obj (coadjointComodule k H))) ⟶ L),
      edgeClass e = d.map ∧ D.point = altSlice.edgeVertex _ e ∧
        (Hom.points u).app _ (pointSlice.identityPoint _ D.point) = pointSlice.identityPoint _ σ ∧
        InfinityCat.IsEquivalence (Hom.points u) ∧
        (∀ U, (derivedThickening D).GivesClassOver (pointSlice.toBase _ _)
          (restrictedCoefficients hu l.hom κ) (tuplesDeRham X PUnit)
          (withCoefficients (ColourProduct.pointValues X hG.sheaves) (w.app U) γ)) ∧
        IsDeformationClass D.baseTriangle (pullbackColourMap hm (toPoint _))
          (M := (pullbackColourMap hm (pointSlice.toBase _ _)).obj M)
          ((pullbackSquare hm hu).hom.app M ≫ (pullbackColourMap hm u).map (withCoefficients
            (pullbackColourMap hm (pointSlice.toBase _ σ)) b κ) ≫ δ _ _ _ ≫
              ((pullbackSquare hm hu).inv.app M ⊗ₘ l.hom)) := by
  obtain ⟨e, D, he, hD⟩ := exists_derivedPoint_shiftDeformation hK hm d
  obtain ⟨u, hu, hu₀, hu'⟩ : ∃ u : D.base ⟶ pointSlice (localSystems X BG) σ,
      u ≫ pointSlice.toBase _ σ = D.baseIncl ≫ pointSlice.toBase _ _ ∧
        (Hom.points u).app _ (pointSlice.identityPoint _ D.point) = pointSlice.identityPoint _ σ ∧
          InfinityCat.IsEquivalence (Hom.points u) := by
    have h := exists_toSlice_edgeVertex e
    rwa [← hD] at h
  obtain ⟨l, κ, h, h'⟩ := exists_classAlong_thickening hH hη hG hw hℓ hz hγ hb hM hL
    (derivedThickening D) (isPointwiseEquivalence_toPoint_base D) D.nonempty_degree_iso hu hu'
  exact ⟨e, D, u, hu, l, κ, he, hD, hu₀, hu', h, h'⟩

/-- **The class along a deformation of a point** as an operator at the point `z` of the curve that
dies on the sections whose traces vanish on the deformation. -/
theorem exists_isClassAlong {g : schemeDeRham X ⟶ tuplesDeRham X PUnit.{u + 1}}
    (hg : g ≫ entryPoint X PUnit.unit = 𝟙 _) (d : ShiftDeformation K (Fin 1 → K) σ) :
    ∃ κ : (pullbackColourMap hm (pointSlice.toBase _ σ)).obj (pointCoefficients z ℓ
        ((ColourProduct.pointValues X hG.sheaves).obj (coadjointComodule k H))) ⟶ L,
      IsClassAlong d (withCoefficients (pullbackColourMap hm (pointSlice.toBase _ σ)) b κ) ∧
        ∀ s : 𝟙_ _ ⟶ (pullbackColourMap hm (prod.map (pointSlice.toBase (localSystems X BG) σ)
            (𝟙 (tuplesDeRham X PUnit.{u + 1})))).obj
            ((pullbackColourMap hm (restrictToTuple X BG PUnit.{u + 1} ≫
              entryValue X BG PUnit.unit)).obj (hG.sheaves.obj (coadjointComodule k H))),
          (∀ e : SSet.Edge (resolvedDGPoint d.point).1.1 σ, edgeClass e = d.map →
            TracesVanishOn hm hG (systemVector (pointSlice.toBase (localSystems X BG) σ) hg s)
              (pointSlice.toBase _ (resolvedDGPoint d.point).1.1) (altSlice.edgeVertex _ e)) →
            s ≫ mapOnFamily (pointSlice.toBase _ σ) γ ≫
              (pullbackColourMap hm (prod.fst _ _)).map κ = 0 := by
  obtain ⟨e, D, u, hu, l, κ, he, hD, hu₀, hu', h, h'⟩ :=
    exists_classAlong hH hη hG hK hw hℓ hz hγ hb hM hL d
  refine ⟨κ, ⟨e, D, u, hu, l, he, hD, hu₀, h'⟩, fun s hs => ?_⟩
  have hs' := @hs e he
  rw [← hD] at hs'
  exact comp_mapOnFamily_eq_zero hH hG hw (derivedThickening D) hu hu' l h hg s (hs' hu hu₀)

end SatakeTheory.MainEquivalence

end
