import Canon.Lemmas.SatakeTheory.IntermediateClauses
import Canon.Lemmas.SatakeTheory.Unique.OpenModules.FixedFactors
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.TwistedCrystals

/-!
# Maps between products of half-twisted crystals with D-modules on the curve

Over an affine open of the curve take products of D-modules on the open with the half-twisted
crystals of the intersection cohomology of two dominant weights.  At a window they are external
products, so there are no maps between them if the weights are different, and none for one weight
when there are none between the D-modules.

## Main results

* `SatakeTheory.OpenWindow.HasWeightWindows.subsingleton_hom`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra LanglandsStatement LanglandsSpectral
  DerivedGeometry LanglandsTheory InfinityCat
open ClassicalLanglands hiding schemePrestack
open DerivedCategory (singleFunctor)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open LanglandsSatake (externalProduct)
open LanglandsStatement.FactorisationOperation (identity)
open SatakeTheory.LocalHecke SatakeTheory.OneLabel

namespace SatakeTheory

attribute [local instance] preadditiveCrystals
attribute [local instance high] containsZero_isQuasicoherentDModule

/-- There are no maps from a supported crystal to a negated one when there are none between the
objects that they are at a window. -/
theorem IsCrystalWindow.subsingleton_hom {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {P : ClassicalPrestack k} {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory.{w} A]
    {Q : Type*} [Category* Q] {c : CatCenter (HoCrystals P)} {S : ObjectProperty (HoCrystals P)}
    {U : HoCrystals P ⥤ Q} {C : ObjectProperty A} {V : DerivedCategory A ⥤ Q} {d : ℤ}
    (h : IsCrystalWindow c S U C V d) {𝒜 : Type*} [Category* 𝒜] {T T' : 𝒜 ⥤ HoCrystals P}
    {Y Y' : 𝒜 ⥤ A} {n : ℤ} (hY : Nonempty (T ⋙ U ≅ Y ⋙ singleFunctor A n ⋙ V))
    (hY' : Nonempty (T' ⋙ U ≅ Y' ⋙ singleFunctor A n ⋙ V)) {M M' : 𝒜} (hM : C (Y.obj M))
    (hM₀ : S (T.obj M)) (hM' : negatedCrystals c (T'.obj M'))
    (h0 : ∀ f : Y.obj M ⟶ Y'.obj M', f = 0) : Subsingleton (T.obj M ⟶ T'.obj M') := by
  have : Subsingleton (Y.obj M ⟶ Y'.obj M') := ⟨fun f f' => (h0 f).trans (h0 f').symm⟩
  let e : U.obj (T.obj M) ≅ V.obj ((singleFunctor A n).obj (Y.obj M)) := hY.some.app M
  let e' : U.obj (T'.obj M') ≅ V.obj ((singleFunctor A n).obj (Y'.obj M')) := hY'.some.app M'
  have hs := (h.bijective_window (L := (singleFunctor A n).obj (Y'.obj M'))
    ((withCohomology_singleFunctor_iff h.of_mono n).2 hM)).2
  refine ⟨fun f f' => (h.bijective_source hM₀ hM').1 ?_⟩
  obtain ⟨g, hg⟩ := hs (e.inv ≫ U.map f ≫ e'.hom)
  obtain ⟨g', hg'⟩ := hs (e.inv ≫ U.map f' ≫ e'.hom)
  obtain ⟨a, rfl⟩ := (singleFunctor A n).map_surjective g
  obtain ⟨a', rfl⟩ := (singleFunctor A n).map_surjective g'
  rw [← cancel_epi e.inv, ← cancel_mono e'.hom, Category.assoc, Category.assoc, ← hg, ← hg',
    Subsingleton.elim a a']

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

/-- Intermediate extensions are coherent. -/
theorem isCoherentDModule_of_isIntermediateExtension {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom] {Y : Set X.left}
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (h : IsIntermediateExtensionOfStructure X Y M) : IsCoherentDModule M :=
  (isHolonomic_of_isIntermediateExtension h).1

section External

variable {k : Type u} [Field k] [CharZero k] {X Y : (smoothSeparatedFiniteType k).FullSubcategory}
  {M M' : DModule X.obj} {N N' : DModule Y.obj}

/-- Maps between external products of quasi-coherent D-modules vanish when those between the
D-modules do. -/
theorem externalRight_hom_eq_zero
    (h : ∀ g : ((externalProduct X.obj Y.obj).obj M.obj).obj N.obj ⟶
      ((externalProduct X.obj Y.obj).obj M'.obj).obj N'.obj, g = 0)
    (f : (externalRight N).obj M ⟶ (externalRight N').obj M') : f = 0 := by
  let e := (nonempty_externalRight_comp_ι_iso (X := X) N).some.app M
  let e' := (nonempty_externalRight_comp_ι_iso (X := X) N').some.app M'
  refine ObjectProperty.hom_ext _ ((cancel_epi e.inv).1 ((cancel_mono e'.hom).1 ?_))
  exact (h _).trans (h _).symm

variable [IsAffine X.obj.left] (hN : IsCoherentDModule N.obj)

include hN

/-- There are no maps between external products with two D-modules if there are none between
these. -/
theorem externalRight_hom_eq_zero_of_right (h : ∀ g : N.obj ⟶ N'.obj, g = 0)
    (f : (externalRight N).obj M ⟶ (externalRight N').obj M') : f = 0 :=
  have : QuasiCompact Y.obj.hom := Y.property.2.2
  externalRight_hom_eq_zero (externalProduct_hom_eq_zero_of_isAffine hN N'.property h M M') f

/-- There are no maps between external products with one D-module if there are none between the
other factors. -/
theorem externalRight_hom_eq_zero_of_left (hk : ∀ g : N.obj ⟶ N.obj, ∃ r : k, g = r • 𝟙 N.obj)
    (hN₀ : ¬ IsZero N.obj) (h : ∀ g : M ⟶ M', g = 0)
    (f : (externalRight N).obj M ⟶ (externalRight N).obj M') : f = 0 := by
  have : QuasiCompact Y.obj.hom := Y.property.2.2
  have hs := (bijective_externalProduct_map_of_isAffine hN hk hN₀ M M').2
  refine externalRight_hom_eq_zero (fun g => ?_) f
  obtain ⟨a, ha⟩ := hs g
  obtain ⟨b, hb⟩ := hs 0
  exact ha.symm.trans ((congrArg _ ((h a).trans (h b).symm)).trans hb)

end External

namespace OpenWindow

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V}
  {hs : IsCoordinate X.hom s} {hH : IsReductive k H} {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ} {σ : MatrixRealisation k H}
  {l l' : Λ →+ ℤ} (hl : T.IsDominant l) (hl' : T.IsDominant l')
  {M M' : DModule (openSmooth hV).obj} (h0 : l = l' → ∀ g : M ⟶ M', g = 0)

include hH hl hl' h0

/-- **Maps between external products with intersection cohomology.**  There are none for different
weights, and for one weight they are the maps between the first factors. -/
theorem exists_level_forall_hom_eq_zero : ∃ (N : ℕ) (I I' : DModule (ambientSmooth σ N).obj),
    σ.IsIntersectionCohomology T N l I.obj ∧ σ.IsIntersectionCohomology T N l' I'.obj ∧
      ∀ f : (externalRight (X := openSmooth hV) I).obj M ⟶ (externalRight I').obj M', f = 0 := by
  have : Algebra.Smooth k H := hH.1
  have : IsAffine (openSmooth hV).obj.left := hV
  obtain ⟨n, hn⟩ := σ.exists_isBounded (T.loopPoint l)
  obtain ⟨n', hn'⟩ := σ.exists_isBounded (T.loopPoint l')
  let N := max n n'
  obtain ⟨A, -, hA⟩ := σ.exists_isIntersectionCohomology_stableFrom hH T hl
    (hn.mono (le_max_left n n'))
  obtain ⟨A', -, hA'⟩ := σ.exists_isIntersectionCohomology_stableFrom hH T hl'
    (hn'.mono (le_max_right n n'))
  have hI := hA N le_rfl
  have hI' := hA' N le_rfl
  have hc := isCoherentDModule_of_isIntermediateExtension hI.2
  by_cases hll : l = l'
  · subst hll
    obtain ⟨hq, hS⟩ := MatrixRealisation.IsIntersectionCohomology.isSimpleDModule hH T σ hl hI
    exact ⟨N, ⟨_, hq⟩, ⟨_, hq⟩, hI, hI, externalRight_hom_eq_zero_of_left hc
      (exists_eq_smul_id_of_isIntermediateExtension (σ.isLocallyClosed_schubertCell T _)
        (σ.isIrreducible_schubertCell hH T hl hI.1) hI.2)
      (fun h => Simple.not_isZero (⟨_, hq⟩ : DModule (ambientSmooth σ N).obj)
        (IsZero.of_full_of_faithful_of_isZero (isQuasicoherentDModule _).ι _ h)) (h0 rfl)⟩
  · have hc' := isCoherentDModule_of_isIntermediateExtension hI'.2
    refine ⟨N, ⟨_, isQuasicoherent_of_isCoherent hc⟩, ⟨_, isQuasicoherent_of_isCoherent hc'⟩, hI,
      hI', externalRight_hom_eq_zero_of_right hc fun g => ?_⟩
    by_contra hg
    have := MatrixRealisation.IsIntersectionCohomology.isIso_of_ne_zero hH T σ hl hl' hI hI' hg
    exact hll (MatrixRealisation.IsIntersectionCohomology.eq_of_iso hH T σ hl hl' hI hI' (asIso g))

variable [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] {𝒜 : HalfFormAtlas X}
  {F : AdjointForm k H} {hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {hσ : IsSelfDual σ}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    HoCrystals (schemePrestack Y.obj)}
  (hE : ∀ Y, IsCrystalComparison Y (E Y)) (hext : TakesExternalFunctors E)
  {J J' : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))}
  (h : HasWeightWindows hV hs hH 𝒜 F hL T hσ E J l)
  (h' : HasWeightWindows hV hs hH 𝒜 F hL T hσ E J' l') (hJ : IsPerverseIn V hH 𝒜 F hL J)
  (hJ' : IsPerverseIn V hH 𝒜 F hL J')

include hE hext h h' hJ hJ'

/-- **Maps between products of half-twisted crystals with D-modules on an open.**  There are none
for different weights, and none for one weight if there are none between the D-modules. -/
theorem HasWeightWindows.subsingleton_hom : Subsingleton
    ((openTwists hV hH 𝒜 F E J).obj M ⟶ (openTwists hV hH 𝒜 F E J').obj M') := by
  obtain ⟨N, I, I', hI, hI', h0⟩ := exists_level_forall_hom_eq_zero (σ := σ) (hH := hH) hl hl' h0
  have hβ : restrictCentre (isChartedIn.map hH) (openSign H V) *
      restrictCentre (isChartedIn.map hH) (openSign H V) =
        (1 : (chartedOpen V 𝒜 F hH).baseCenter) :=
    (map_mul _ _ _).symm.trans ((congrArg _ ((map_mul _ _ _).symm.trans
      ((congrArg _ (grassmannianSign_mul_self 0)).trans (map_one _)))).trans (map_one _))
  have := Prestack.quasicategory_qcoh (chartedOpen V 𝒜 F hH).deRham
  exact ((openSchemeWindow hV hs hH 𝒜 F T hσ N).isCrystalWindow (hE (openAmbientSmooth V σ N hV))
    hβ).subsingleton_hom (h.nonempty_openTwists_iso hext hI) (h'.nonempty_openTwists_iso hext hI')
      (dModulesOff_externalRight hH hl hI M)
      (negatedCrystalsOff_moduleTwists M hβ _ ⟨hJ.negated, h.mem_zeroCrystals hI.1⟩)
      (negatedCrystalsOff_moduleTwists M' hβ _ ⟨hJ'.negated, h'.mem_zeroCrystals hI'.1⟩).1 h0

end OpenWindow

end SatakeTheory
