import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.FactorFibres
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.IsotypicValues
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.PerverseValues
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.SatakeUnits
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.SatakeWeights
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.StepLoops
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.TwistMaps
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.TwistedSums
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.UnitCrystals
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.VanishingFibres
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.WeightWindows

/-!
# Maps from the values of a Satake functor to the value at the unit

Over an affine open of the curve with a coordinate there are no maps from the value of a Satake
functor at a nontrivial irreducible representation to that at the trivial one.  On the open the
first value is a coproduct of products of D-modules with half-twisted crystals of intersection
cohomology.  For nonzero weights these have no maps to the unit.  The product of a D-module with the
unit is a summand of the value only if the D-module has no fibres, by the weights at the rational
points, and then it has no maps to the functions.

## Main results

* `SatakeTheory.isZero_pullback_of_retract_unit`: products with the unit that are summands.
* `SatakeTheory.OpenWindow.subsingleton_hom_of_retract`: maps to a crystal with windows.
* `SatakeTheory.OpenWindow.subsingleton_satake`: **there are no maps to the unit**.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra LanglandsStatement LanglandsSpectral
  DerivedGeometry LanglandsTheory SSet InfinityCat Simplicial MonoidalCategory
open ClassicalLanglands hiding schemePrestack
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (pullbackClass sheafClass exists_sheafClass_eq
  pullbackClass_pullbackClass pullbackClass_sheafClass sheafClass_eq_iff
  sheafClass_structureSheaf)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open LanglandsTheory.UnitAssociative (steps)
open LanglandsStatement.FactorisationOperation (identity)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open SatakeTheory.OneLabel SatakeTheory.LocalHecke

namespace SatakeTheory

/-- Summands are retracts of a coproduct. -/
theorem nonempty_retract_of_isColimit {C J : Type*} [Category* C] [HasZeroMorphisms C] {M : J → C}
    {B : C} {m : ∀ j, M j ⟶ B} (hm : IsColimit (Cofan.mk B m)) (i : J) :
    Nonempty (Retract (M i) B) := by
  classical
  exact ⟨m i, Cofan.IsColimit.desc hm fun j => if h : j = i then eqToHom (congrArg M h) else 0,
    (Cofan.IsColimit.fac hm _ i).trans (by simp)⟩

section Weights

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : IsReductive k H) [InnerFibration (automorphicFamily.proj k H X)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {A : Type u} [CommRing A] [HopfAlgebra k A] [ConnectedSpace (PrimeSpectrum A)]
  {Pd : BorelTorus k A (Module.Dual ℤ Λ)} {V : X.left.Opens}
  {F G : OneLabelFunctor (FDComod.{u, u} k A) (twistedIndex k H X)}
  (hF : F.HasWeights P Pd) (hG : G.HasWeights P Pd) (hA : IsReductive k A)

include hH hF hG hA in
/-- **Factors of the unit without fibres.**  If a product of the value at the trivial
representation with a crystal on the open is a retract of the value at another irreducible
representation, then the crystal has no fibres at the rational points. -/
theorem isZero_pullback_of_retract_unit {W : FDComod.{u, u} k A} [Simple W]
    (hW : IsEmpty (W ≅ 𝟙_ _)) {K : HoCrystals (chainsIn hL V)}
    {B : (Prestack.QCoh (schemePrestack (openOver V)).deRham : SSet.{u + 1}) _⦋0⦌}
    (hK : sheafClass K.as.as = pullbackClass (curveIn hL V) (sheafClass B) *
      classIn hL V (G.toFiber.obj (𝟙_ _)))
    (r : Retract K ((crystalsIn hL V).obj (F.toFiber.obj W)))
    {Y : Over (Spec (CommRingCat.of k))} (y : Y ⟶ openOver V) [IsIso Y.hom] :
    IsZero ((SSet.hoFunctor.map (Prestack.underlyingPullback
      ((Prestack.schemeDeRham k).map y))).toFunctor.obj (hoObj B)) := by
  obtain ⟨-, hμ, hiso, -⟩ := representationsOfReductiveGroups_proved k A _ hA Pd
  obtain ⟨l, hl, -⟩ := (hμ W inferInstance).2.1
  obtain ⟨m, hm, -⟩ := (hμ (𝟙_ _) inferInstance).2.1
  exact isZero_pullback_of_retract hL hH
    (fun h => hW.elim ((hiso W _ inferInstance inferInstance l m hl hm).2
      (LinearMap.toAddMonoidHom_injective h)).some)
    (fun x => hF inferInstance hl rfl (nerveEquiv.injective (F.obj_eq W)) x)
    (fun x => hG inferInstance hm rfl (nerveEquiv.injective (G.obj_eq _)) x) hK r y

end Weights

section Values

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {A : Type u} [CommRing A] [HopfAlgebra k A] {Pd : BorelTorus k A (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k A ⟶ BG.obj}
  {R : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (representationFamily.proj X BG))}
  (hR : ∀ V : FDComod.{u, u} k A, ∃ v : (representationFamily X BG) _⦋0⦌,
    R.toFunctor.obj V = HomotopyCategory.mk v ∧
      IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v)
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : HasSatakeValues P Pd η S)
  {hT : mapHomotopyCategory ((truncation 2).map S) ⋙ twistedIndex k H X =
    indexFunctor (representationFamily.proj X BG)} {hk hP hQ}

include hS hR in
/-- **The values of a Satake functor** at irreducible representations have their highest weights. -/
theorem hasWeights_satake : (R.map hT hk hP hQ).HasWeights P Pd := by
  intro V μ M hV hμ hM hM' x
  obtain ⟨v, hv, hv'⟩ := hR V
  have h : (HomotopyCategory.mk (S.app _ v) : TwistedHo k H X) = HomotopyCategory.mk M :=
    (congrArg (mapHomotopyCategory ((truncation 2).map S)).obj hv).symm.trans hM
  obtain rfl : S.app _ v = M := congrArg (fun y : TwistedHo k H X => y.as.as) h
  exact hS.2.2.2.1 V μ v hV hμ hv' hM' x

end Values

namespace OpenWindow

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  preadditiveCrystals

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens}
  {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s} {hH : IsReductive k H}
  {𝒜 : HalfFormAtlas X} {F : AdjointForm k H}
  {hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {σ : MatrixRealisation k H}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    HoCrystals (schemePrestack Y.obj)}
  (hE₀ : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, Nonempty ((E Y).obj
    ((DerivedCategory.singleFunctor _ 0).obj (DModule.structureSheaf Y.obj)) ≅
      hoObj (Prestack.structureSheaf (schemePrestack Y.obj).deRham)))

include hE₀ in
/-- The product of a crystal with the functions is the crystal. -/
theorem nonempty_openTwists_structureSheaf_iso
    (J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))) :
    Nonempty ((hoPullback (openChains hL hH 𝒜 F)).obj ((hoPullback (chainsInι hL V)).obj J) ≅
      (openTwists hV hH 𝒜 F E J).obj (DModule.structureSheaf (openSmooth hV).obj)) := by
  refine sheafClass_eq_iff.1 (Eq.trans ?_ (sheafClass_openTwists J _).symm)
  rw [← sheafClass_eq_dModuleClass_iff.2 ((hE₀ (openSmooth hV)).map Iso.symm),
    sheafClass_structureSheaf, map_one, one_mul]
  rfl

variable [Algebra.FinitePresentation k H] (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (Prestack.underlyingPullback
          ((Prestack.schemeDeRham k).map f.hom))).toFunctor))
  (hext : TakesExternalFunctors E) (hσ : IsSelfDual σ)
  (hdec : σ.IsSumOfIntersectionCohomologyAtLevels P)

include hE₀ hE hloc hpull hext hdec in
/-- **Maps to a crystal with the windows of one weight.**  There are none from a perverse crystal
over an open when the products of D-modules with the first crystal that are summands of the second
are products with D-modules without maps to the functions. -/
theorem subsingleton_hom_of_retract
    {J : {l : Λ →+ ℤ // P.IsDominant l} → HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))}
    (hJ : ∀ l, HasWeightWindows hV hs hH 𝒜 F hL P hσ E (J l) l.1)
    (hJ' : ∀ l, IsPerverseIn V hH 𝒜 F hL (J l))
    {B : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))}
    (hB : IsPerverseIn V hH 𝒜 F hL B) (o : {l : Λ →+ ℤ // P.IsDominant l})
    (h0 : ∀ (M : DModule (openSmooth hV).obj) (K : HoCrystals (chainsIn hL V)),
      sheafClass K.as.as = pullbackClass (curveIn hL V) (dModuleClass E (X := openSmooth hV) M 0) *
        sheafClass ((hoPullback (chainsInι hL V)).obj (J o)).as.as →
      Nonempty (Retract K ((hoPullback (chainsInι hL V)).obj B)) →
        ∀ g : M ⟶ DModule.structureSheaf (openSmooth hV).obj, g = 0) :
    Subsingleton ((hoPullback (chainsInι hL V)).obj B ⟶
      (hoPullback (chainsInι hL V)).obj (J o)) := by
  obtain ⟨M, φ, -, hφ⟩ := exists_isColimit_openTwists hE hloc hpull hext hσ hdec hJ hJ' hB
  choose K hK using fun l => exists_sheafClass_eq (pullbackClass (curveIn hL V)
    (dModuleClass E (X := openSmooth hV) (M l) 0) *
      sheafClass ((hoPullback (chainsInι hL V)).obj (J l)).as.as)
  have e (l) : Nonempty ((hoPullback (openChains hL hH 𝒜 F)).obj (hoObj (K l)) ≅
      (openTwists hV hH 𝒜 F E (J l)).obj (M l)) := by
    refine sheafClass_eq_iff.1 ((((pullbackClass_sheafClass _ _).symm.trans
      (congrArg _ (hK l))).trans ?_).trans (sheafClass_openTwists (J l) (M l)).symm)
    rw [map_mul, pullbackClass_pullbackClass, curveIn_eq hL hV]
    exact congrArg _ (pullbackClass_sheafClass _ _)
  obtain ⟨m, ⟨hm⟩⟩ := exists_isColimit_openChains hL hH 𝒜 F hV hs hB.hasChartBound
    (by simpa using hB.subsingleton_hom) hφ e
  have h0 := h0 (M o) (hoObj (K o)) (hK o) (nonempty_retract_of_isColimit hm o)
  obtain ⟨i⟩ := nonempty_openTwists_structureSheaf_iso (hV := hV) (hH := hH) (𝒜 := 𝒜) (F := F) hE₀
    (J o)
  have key (l) : Subsingleton ((openTwists hV hH 𝒜 F E (J l)).obj (M l) ⟶
      (openTwists hV hH 𝒜 F E (J o)).obj (DModule.structureSheaf (openSmooth hV).obj)) :=
    HasWeightWindows.subsingleton_hom l.2 o.2 (fun h => by
      obtain rfl := Subtype.ext h
      exact h0) hE hext (hJ l) (hJ o) (hJ' l) (hJ' o)
  refine ⟨fun f g => (bijective_hoPullback_openChains_of_mem hL hH 𝒜 F hV hs
    (𝒩 := {N | HasChartBound (chartedOpen V 𝒜 F hH) 1 N})
    (M := ((hoPullback (chainsInι hL V)).obj B).as.as)
    (N := ((hoPullback (chainsInι hL V)).obj (J o)).as.as)
    (fun J N N' hN ⟨c, ⟨hc⟩⟩ => hasChartBound_of_isColimit hN hc)
    (fun N N' hN hN' => HasChartBound.of_isSuspension hN hN') (fun N hN N' hN' => ?_)
    (hJ' o).hasChartBound).1 (Cofan.IsColimit.hom_ext hφ.some _ _ fun l => ?_)⟩
  · exact hB.subsingleton_hom N' ((hasChartBound_iff_of_isSuspension hN').1
      ((sub_add_cancel (1 : ℤ) 1).symm ▸ hN))
  · exact (cancel_mono i.hom).1 (Subsingleton.elim _ _)

variable {L : LatticeCrystals σ (P := σ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (σ.ambientInclusion N k))
    fun _ _ => LanglandsSatake.isSatakeModule_pushforward σ hH}
  (hLE : L.crystal = levelCrystal σ P E) [InnerFibration (automorphicFamily.proj k H X)]
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  {A : Type u} [CommRing A] [HopfAlgebra k A] {Pd : BorelTorus k A (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k A ⟶ BG.obj}
  {R : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (representationFamily.proj X BG))}
  (hR : ∀ V : FDComod.{u, u} k A, ∃ v : (representationFamily X BG) _⦋0⦌,
    R.toFunctor.obj V = HomotopyCategory.mk v ∧
      IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v)
  {S S₀ : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : HasSatakeValues P Pd η S) (hS₀ : HasSatakeValues P Pd η S₀)
  {hT : mapHomotopyCategory ((truncation 2).map S) ⋙ twistedIndex k H X =
    indexFunctor (representationFamily.proj X BG)} {hk hP hQ}
  {hT₀ : mapHomotopyCategory ((truncation 2).map S₀) ⋙ twistedIndex k H X =
    indexFunctor (representationFamily.proj X BG)} {hk₀ hP₀ hQ₀}

variable (hHd : HopfAlgebra.IsReductive k A) [ConnectedSpace (PrimeSpectrum A)]
  (hη : IsClassifyingStack k A η)
  (hval : ∀ l, P.IsDominant l → ∃ (W : FDComod.{u, u} k A) (N : σ.SatakeCategory P)
    (e : (mapHomotopyCategory ((truncation 2).map (automorphicFamily k H X).ι)).obj
      ((R.map hT₀ hk₀ hP₀ hQ₀).toFunctor.obj W) ≅ (stepSheaf hH 𝒜 F hL).obj
        ((L.toCrystals (.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k).obj N)),
    Simple W ∧ σ.IsIntersectionCohomologySystem P l N ∧
      (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps.{u + 1} 1)) e.hom)
  (hone : ∃ (N : σ.SatakeCategory P)
    (e : (mapHomotopyCategory ((truncation 2).map (automorphicFamily k H X).ι)).obj
      ((R.map hT₀ hk₀ hP₀ hQ₀).toFunctor.obj (𝟙_ _)) ≅ (stepSheaf hH 𝒜 F hL).obj
        ((L.toCrystals (.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k).obj N)),
    σ.IsIntersectionCohomologySystem P 0 N ∧
      (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps.{u + 1} 1)) e.hom)

include hE₀ hE hloc hpull hext hσ hdec hLE hR hS hS₀ hHd hη hval hone in
/-- **There are no maps over an open** from the value of a Satake functor at a nontrivial
irreducible representation to that at the trivial one. -/
theorem subsingleton_satake (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
    (W : FDComod.{u, u} k A) [Simple W] (hW : IsEmpty (W ≅ 𝟙_ _)) :
    Subsingleton ((crystalsIn hL V).obj ((R.map hT hk hP hQ).toFiber.obj W) ⟶
      (crystalsIn hL V).obj ((R.map hT hk hP hQ).toFiber.obj (𝟙_ _))) := by
  have hval' (l : {l : Λ →+ ℤ // P.IsDominant l}) : ∃ (W : FDComod.{u, u} k A)
      (N : σ.SatakeCategory P)
      (e : (mapHomotopyCategory ((truncation 2).map (automorphicFamily k H X).ι)).obj
        ((R.map hT₀ hk₀ hP₀ hQ₀).toFunctor.obj W) ≅ (stepSheaf hH 𝒜 F hL).obj
          ((L.toCrystals (.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k).obj N)),
      (l.1 = 0 → W = 𝟙_ _) ∧ σ.IsIntersectionCohomologySystem P l.1 N ∧
        (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
          (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps.{u + 1} 1)) e.hom := by
    by_cases h : l.1 = 0
    · obtain ⟨N, e, hN, he⟩ := hone
      exact ⟨_, N, e, fun _ => rfl, h ▸ hN, he⟩
    · obtain ⟨W, N, e, -, hN, he⟩ := hval l.1 l.2
      exact ⟨W, N, e, fun h' => absurd h' h, hN, he⟩
  choose W' N e hW' hN he using hval'
  obtain ⟨i⟩ := nonempty_iso_of_isChainUnit
    (isChainUnit_satake hL hH hS hη hR (hT := hT) (hk := hk) (hP := hP) (hQ := hQ))
    (isChainUnit_satake hL hH hS₀ hη hR (hT := hT₀) (hk := hk₀) (hP := hP₀) (hQ := hQ₀))
    (negatedSteps_stepCrystals hL hH _) (negatedSteps_stepCrystals hL hH _)
  have hB := isPerverseIn_satake (hT := hT) (hk := hk) (hP := hP) (hQ := hQ) (hH := hH) (𝒜 := 𝒜)
    (F := F) (hL := hL) hV hR hS W
  let o : {l : Λ →+ ℤ // P.IsDominant l} := ⟨0, fun _ _ => le_rfl⟩
  have h := subsingleton_hom_of_retract hE₀ hE hloc hpull hext hσ hdec
    (J := fun l => (stepCrystals hL).obj ((R.map hT₀ hk₀ hP₀ hQ₀).toFiber.obj (W' l)))
    (fun l => (hasWeightWindows_rootedCrystals hV hs hH 𝒜 F hL P L hσ (hN l) hLE).of_iso
      (nonempty_stepCrystals_iso _ (e l) (he l)).some.symm)
    (fun l => isPerverseIn_satake hV hR hS₀ (W' l)) hB o (fun M K hK ⟨r⟩ => ?_)
  · rw [hW' o rfl] at h
    exact @Equiv.subsingleton _ _ ((hoPullback (chainsInι hL V)).mapIso i).homToEquiv h
  · refine eq_zero_of_isZero_pullback_points hE hloc hpull (X := openSmooth hV) (n := 0)
      (fun Y y _ => ?_)
    obtain ⟨B, ⟨j⟩⟩ := exists_nonempty_hoObj_iso
      ((E (openSmooth hV)).obj ((DerivedCategory.singleFunctor _ 0).obj M))
    rw [← sheafClass_eq_dModuleClass_iff.2 ⟨j⟩, hW' o rfl] at hK
    exact (isZero_pullback_of_retract_unit hL hH (hasWeights_satake hR hS)
      (hasWeights_satake hR hS₀) hHd hW hK r y.hom).of_iso (Functor.mapIso _ j.symm)

end OpenWindow

end SatakeTheory
