import Canon.Lemmas.MainEquivalence.Atlas.Proofs.StructureComplex
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.ValueDegrees
import Canon.Lemmas.MainEquivalence.LineImages.ConeTargets
import Canon.Lemmas.MainEquivalence.LineImages.Proofs.InfinityPart
import Canon.Lemmas.MainEquivalence.LineImages.Proofs.LineImage
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.ExternalComparison
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.GraphMaps

/-!
# The direct image of the unit along an affine line

The direct image along one affine line carries the unit to the unit in the degree `-2`.  The
completed line has two charts.  The part at infinity of the structure sheaf has a universal arrow to
the structure sheaf, and maps of inverse images over the punctured line are known: this determines
the target of the universal arrow from the other part.

## Main results

* `SatakeTheory.MainEquivalence.isUnitIn_lineImage`: the direct image of the unit.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Polynomial Pretriangulated DerivedGeometry
  LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (deRhamMap ofFunctor ofFunctorMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor (hoPull_obj_unitObject)
open SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

namespace CompletedLine

attribute [local instance] CoarseFunctor.commShiftHoPull

variable (L : CompletedLine k) [∀ (R : Type u) [CommRing R] [Algebra k R],
  HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

open LaurentPolynomial in
/-- **Maps between inverse images on the punctured line.** -/
theorem exists_bijective_punctured [Algebra.Smooth k k[T;T⁻¹]]
    {Q : AffineCrystals k k ⥤ AffineCrystals k k[T;T⁻¹]} [Q.CommShift ℤ] [Q.Additive] [Q.Linear k]
    (hQ : Q = inverse (pointsMap (specMap
      (((toLaurentAlg (R := k)).restrictScalars k).comp CAlgHom))))
    (N : AffineCrystals k k) :
    ∃ i : (freeCrystal k k ⟶ N) → (Q.obj (freeCrystal k k) ⟶ Q.obj (N⟦(1 : ℤ)⟧)),
      (∀ x (t : N ⟶ N), i (x ≫ t) = i x ≫ Q.map (t⟦(1 : ℤ)⟧' )) ∧
        Function.Bijective fun p : (freeCrystal k k ⟶ N⟦(1 : ℤ)⟧) × (freeCrystal k k ⟶ N) =>
          Q.map p.1 + i p.2 := by
  obtain ⟨u, φ, d, s, δ, T, hu, hs, hd⟩ :=
    exists_isPuncturedPullback (isLaurentPair_toLaurentAlg (k := k)) (fun _ => rfl) hQ
  obtain ⟨i, hi⟩ := (isFreeGenerator_crystalUnit k k).exists_bijective_coprod
    (isFreeGenerator_crystalUnit k k[T;T⁻¹]) u hu T hs hd (AlgHom.id k (End N))
  exact ⟨i, fun x t => (congrArg i (ActionHom.tmul_one_smul (A := End N) t x).symm).trans
    ((i.map_smul _ x).trans (ActionHom.tmul_one_smul (A := End N) t (i x))), hi⟩

/-- **The target of the universal arrow** from the part away from infinity. -/
theorem nonempty_iso_of_isUniversalArrowTo {A J : Crystals L.points}
    {a : A ⟶ (inverse (toFinalPoints L.points)).obj (freeCrystal k k)}
    {b : (inverse (toFinalPoints L.points)).obj (freeCrystal k k) ⟶ J} {d : J ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk a b d ∈ distTriang _)
    (ha : (inverse (toFinalPoints L.points)).IsUniversalArrowTo a) {E : AffineCrystals k k}
    {η : J ⟶ (inverse (toFinalPoints L.points)).obj E}
    (hη : (inverse (toFinalPoints L.points)).IsUniversalArrowTo η) :
    Nonempty ((freeCrystal k k)⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧ ≅ E) := by
  obtain ⟨P⟩ := L.nonempty_gluedPair (isLaurentPair_toLaurentAlg (k := k) (R := k))
  have (i : Fin 2) : (inverse (L.schemeChart i)).IsLeftAdjoint :=
    L.isLeftAdjoint_inverse_schemeChart i
  have (i : Fin 2) : (inverse (L.schemeChart i)).IsTriangulated :=
    CoarseFunctor.isTriangulated_hoPull _
  have h₀ (i : Fin 2) (N : AffineCrystals k k) : Function.Bijective fun y : freeCrystal k k ⟶ N =>
      (inverse (L.schemeChart i)).map ((inverse (toFinalPoints L.points)).map y) := by
    have h₁ := bijective_inverse_specMap_C (k := k) (R := k) (freeCrystal k k) N
    rw [← L.inverse_comp_schemeChart i] at h₁
    exact h₁
  have hQ : inverse (toFinalPoints L.points) ⋙ inverse (L.schemeChart 0) ⋙
      inverse (pointsMap (specMap ((toLaurentAlg (R := k)).restrictScalars k))) =
        inverse (pointsMap (specMap (((toLaurentAlg (R := k)).restrictScalars k).comp
          CAlgHom))) := by
    rw [← inverse_comp, ← inverse_comp]
    exact congrArg inverse (toFinalPoints_ext _ _)
  exact P.nonempty_iso_shift (fun N => (h₀ 0 N).2) (fun N => (h₀ 1 N).2)
    (exists_bijective_punctured hQ) hT ha hη

end CompletedLine

/-- The free crystal over the ground field is the structure sheaf. -/
theorem nonempty_unitObject_iso_freeCrystal [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] :
    Nonempty ((baseCrystals k).obj (CoarseFunctor.unitObject _) ≅ freeCrystal k k) := by
  obtain ⟨i⟩ := nonempty_chartComplex_base_iso (k := k)
  let r := chartRestriction (X := ClassicalPrestack.base k) (CommAlgCat.of k k)
  let j : (complexCrystal k k).inv.obj (r.obj (CoarseFunctor.unitObject _)) ≅
    DerivedCategory.freeObject _ := i
  exact ⟨eqToIso ((hoPull_obj_unitObject _).trans (hoPull_obj_unitObject _).symm) ≪≫
    ((complexCrystal k k).asEquivalence.counitIso.app _).symm ≪≫ (complexCrystal k k).mapIso j⟩

/-- The structure sheaf is the unit of the tensor product. -/
theorem nonempty_toSheafColours_unitObject_iso (Y : Prestack k) :
    Nonempty ((toSheafColours Y).obj (CoarseFunctor.unitObject Y) ≅ 𝟙_ _) :=
  InfinityCat.Operators.nonempty_objColour_iso_unit (C := sheafTensor Y)
    ((Prestack.isUnitVertex_structureSheaf _).isUnitObject (sheafTensor _).isSymmetricMonoidal)

namespace CompletedLine

variable (L : CompletedLine k)

/-- A crystal whose restriction to infinity is zero vanishes at infinity. -/
theorem vanishesAtInfinity_of_isZero {J : Crystals L.points} (hJ : IsZero (L.atInfinity.obj J)) :
    L.vanishesAtInfinity (ClassicalPrestack.base k) ((toSheafColours _).obj J) := by
  let c : StableHomotopy (isStableCategory_qcoh (ClassicalPrestack.base k).deRham) ⥤
    sheafColours (ClassicalPrestack.base k).deRham := toSheafColours _
  have : c.IsEquivalence := isEquivalence_toSheafColours _
  have h : IsZero (c.obj (L.atInfinity.obj J)) :=
    IsZero.of_full_of_faithful_of_isZero c.inv _ (hJ.of_iso (c.asEquivalence.unitIso.app _).symm)
  exact h.of_iso ((toSheafColoursIso (deRhamMap (L.lineSection 1 (zeroSection
    (ClassicalPrestack.base k))))).app J).symm

/-- Inverse image along the projection, through the functor with one point. -/
theorem baseCrystals_comp_inverse : baseCrystals k ⋙ inverse (toFinalPoints L.points) =
    pullbackCrystals (timesFunctorProj (ClassicalPrestack.base k) L.points) :=
  pullbackCrystals_comp (X := ofFunctor L.points) (Y := ofFunctor (finalPoints k))
    (F := ofFunctorMap (toFinalPoints L.points)) rfl

/-- A universal arrow between the colours gives one between the crystals. -/
theorem exists_isUniversalArrowTo {J : Crystals L.points}
    {E : StableHomotopy (isStableCategory_qcoh (ClassicalPrestack.base k).deRham)}
    {N : sheafColours (ClassicalPrestack.base k).deRham} (e : N ≅ (toSheafColours _).obj E)
    {θ : (toSheafColours _).obj J ⟶
      (colourPullback (deRhamMap (timesFunctorProj (ClassicalPrestack.base k) L.points))).obj N}
    (hθ : (colourPullback (deRhamMap (timesFunctorProj (ClassicalPrestack.base k)
      L.points))).IsUniversalArrowTo θ) :
    ∃ η : J ⟶ (inverse (toFinalPoints L.points)).obj ((baseCrystals k).obj E),
      (inverse (toFinalPoints L.points)).IsUniversalArrowTo η := by
  let P := ClassicalPrestack.base k
  let q : StableHomotopy (isStableCategory_qcoh P.deRham) ⥤ Crystals L.points :=
    pullbackCrystals (timesFunctorProj P L.points)
  obtain ⟨ζ, hζ⟩ : ∃ ζ : J ⟶ q.obj E, q.IsUniversalArrowTo ζ := by
    let c : StableHomotopy (isStableCategory_qcoh P.deRham) ⥤ sheafColours P.deRham :=
      toSheafColours _
    let c' : Crystals L.points ⥤ sheafColours (timesFunctor P L.points).deRham := toSheafColours _
    have : c.IsEquivalence := isEquivalence_toSheafColours _
    have : c'.IsEquivalence := isEquivalence_toSheafColours _
    let e' : q ⋙ c' ≅ c ⋙ colourPullback (deRhamMap (timesFunctorProj P L.points)) :=
      toSheafColoursIso _
    exact hθ.exists_of_equiv e' e
  have := (isEquivalence_baseCrystals k).1
  let e : q ⋙ 𝟭 _ ≅ baseCrystals k ⋙ inverse (toFinalPoints L.points) :=
    Functor.rightUnitor _ ≪≫ eqToIso L.baseCrystals_comp_inverse.symm
  exact ⟨_, (Functor.IsUniversalArrowTo.map_equivalence_iff e ζ).2 hζ⟩

/-- The restriction to the affine line of the part away from infinity of the structure sheaf. -/
theorem nonempty_chart_iso_unit [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] {J : Crystals L.points}
    {b : (inverse (toFinalPoints L.points)).obj (freeCrystal k k) ⟶ J}
    (hb : IsIso ((inverse (L.chart 0)).map b)) :
    Nonempty ((colourPullback (deRhamMap (timesFunctorIncl (ClassicalPrestack.base k)
      (L.chart 0)))).obj ((toSheafColours _).obj J) ≅ 𝟙_ _) := by
  let P := ClassicalPrestack.base k
  let F := inverse (toFinalPoints L.points)
  let c₀ : Crystals (forget (CommAlgCat.{u} k)) ⥤ sheafColours (timesFunctor P (forget _)).deRham :=
    toSheafColours _
  obtain ⟨i₁⟩ := nonempty_unitObject_iso_freeCrystal (k := k)
  obtain ⟨i₂⟩ := nonempty_toSheafColours_unitObject_iso
    (ofFunctor (forget (CommAlgCat.{u} k))).deRham
  have h : (inverse (L.chart 0)).obj (F.obj ((baseCrystals k).obj (CoarseFunctor.unitObject _))) =
      CoarseFunctor.unitObject _ :=
    (congrArg (fun M => (inverse (L.chart 0)).obj (F.obj M)) (hoPull_obj_unitObject _)).trans
      ((congrArg (inverse (L.chart 0)).obj (hoPull_obj_unitObject _)).trans
        (hoPull_obj_unitObject _))
  let i₃ := eqToIso h.symm ≪≫ (F ⋙ inverse (L.chart 0)).mapIso i₁ ≪≫
    asIso ((inverse (L.chart 0)).map b)
  exact ⟨((toSheafColoursIso (deRhamMap (timesFunctorIncl P (L.chart 0)))).app J).symm ≪≫
    c₀.mapIso i₃.symm ≪≫ i₂⟩

end CompletedLine

/-- A crystal whose inverse image is the free crystal moved by two degrees is the structure sheaf
in the degree `-2`. -/
theorem nonempty_shift_iso_unitObject [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {E : StableHomotopy (isStableCategory_qcoh (ClassicalPrestack.base k).deRham)}
    (l : (freeCrystal k k)⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧ ≅ (baseCrystals k).obj E) :
    Nonempty (E⟦(-2 : ℤ)⟧ ≅ CoarseFunctor.unitObject _) := by
  obtain ⟨j⟩ := nonempty_unitObject_iso_freeCrystal (k := k)
  have := (isEquivalence_baseCrystals k).1
  let C := StableHomotopy (isStableCategory_qcoh (ClassicalPrestack.base k).deRham)
  let O : C := CoarseFunctor.unitObject _
  let B : C ⥤ AffineCrystals k k := baseCrystals k
  have : B.CommShift ℤ := CoarseFunctor.commShiftHoPull _
  let m : O⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧ ≅ E := B.preimageIso ((B.commShiftIso (1 : ℤ)).app _ ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso ((B.commShiftIso (1 : ℤ)).app O ≪≫
      (shiftFunctor _ (1 : ℤ)).mapIso j) ≪≫ l)
  exact ⟨(shiftFunctor C (-2 : ℤ)).mapIso (m.symm ≪≫
    (shiftFunctorAdd' C (1 : ℤ) 1 2 rfl).symm.app O) ≪≫
      (shiftFunctorCompIsoId C (2 : ℤ) (-2) rfl).app O⟩

/-- **The direct image of the unit** along one affine line is the unit in the degree `-2`. -/
theorem isUnitIn_lineImage {R : sheafColours
      (timesFunctor (ClassicalPrestack.base k) (forget (CommAlgCat.{u} k))).deRham ⥤
    sheafColours (ClassicalPrestack.base k).deRham} (hR : (unionLine k).IsLineImage R) :
    IsUnitIn (-2) (R.obj (𝟙_ _)) := by
  have : ∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R)) :=
    fun R _ _ => (DerivedCategory.nonempty_hasDerivedCategory _).some
  let L := unionLine k
  obtain ⟨η, hη⟩ := hR
  obtain ⟨A, J, a, b, d, hT, ha, hJ, hb⟩ := L.exists_infinityTriangle (freeCrystal k k)
  obtain ⟨i⟩ := L.nonempty_chart_iso_unit hb
  let c : StableHomotopy (isStableCategory_qcoh (ClassicalPrestack.base k).deRham) ⥤
    sheafColours (ClassicalPrestack.base k).deRham := toSheafColours _
  have : c.IsEquivalence := isEquivalence_toSheafColours _
  let e := c.objObjPreimageIso (R.obj (𝟙_ _))
  obtain ⟨η', hη'⟩ := L.exists_isUniversalArrowTo (R.mapIso i ≪≫ e.symm)
    (hη ⟨_, L.vanishesAtInfinity_of_isZero hJ⟩)
  obtain ⟨l⟩ := L.nonempty_iso_of_isUniversalArrowTo hT ha hη'
  obtain ⟨m⟩ := nonempty_shift_iso_unitObject l
  obtain ⟨j⟩ := nonempty_toSheafColours_unitObject_iso (ClassicalPrestack.base k).deRham
  exact ⟨_, ⟨e⟩, ⟨c.mapIso m ≪≫ j⟩⟩

end SatakeTheory.MainEquivalence

end
