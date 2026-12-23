import Canon.Lemmas.SatakeTheory.PointWindow.LevelExhaustion
import Canon.Lemmas.SatakeTheory.Unique.OpenModules.UniversalSums
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.TwistedCrystals
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.WindowModules
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.WindowSums

/-!
# Perverse crystals over an open of the curve as coproducts of products

Over an affine open of the curve with a coordinate, let a crystal on the chains of one step be
given for each dominant weight that has the windows of this weight.  Every half-twisted perverse
crystal on the chains is there a coproduct of products of these crystals with D-modules on the open:
at the windows of the levels the D-modules of the crystal are families of big Satake modules.

## Main definitions and results

* `SatakeTheory.IsSumOfUniversal`: coproducts of universal maps from the values of functors.
* `SatakeTheory.OpenWindow.isSumOfUniversal_homology`: the D-modules of a crystal at a window.
* `SatakeTheory.OpenWindow.exists_isColimit_openTwists`: **perverse crystals are coproducts**.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra LanglandsStatement DerivedGeometry
  LanglandsTheory LanglandsSatake
open ClassicalLanglands hiding schemePrestack
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (pullbackClass sheafClass)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsStatement.FactorisationOperation (identity)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open SatakeTheory.OneLabel SatakeTheory.LocalHecke
open scoped ZeroObject

namespace SatakeTheory

/-- An object is the coproduct of its universal maps from the values of functors. -/
def IsSumOfUniversal {𝒜 𝒟 ι : Type*} [Category* 𝒜] [Category* 𝒟] (Y : ι → 𝒜 ⥤ 𝒟) (M : 𝒟) : Prop :=
  ∀ (A : ι → 𝒜) (u : ∀ i, (Y i).obj (A i) ⟶ M),
    (∀ i A', Function.Bijective fun f : A' ⟶ A i => (Y i).map f ≫ u i) →
      Nonempty (IsColimit (Cofan.mk M u))

variable {k : Type u} [Field k] [CharZero k]

/-- The values of the functor are the external products with the module. -/
structure IsExternalRight {U A : Over (Spec (CommRingCat.of k))} [Smooth U.hom] [Smooth A.hom]
    (N : SheafOfModules.{u} (differentialOperatorSheaf A)) (Y : DModule U ⥤ DModule (U ⨯ A)) :
    Prop where
  /-- The modules of the values. -/
  nonempty_iso : Nonempty (Y ⋙ ObjectProperty.ι _ ≅
    ObjectProperty.ι _ ⋙ (externalProduct U A).flip.obj N)

section External

attribute [local instance] smooth_of_fullSubcategory

/-- The external products with a module on smooth schemes. -/
theorem isExternalRight_externalRight {X Y : (smoothSeparatedFiniteType k).FullSubcategory}
    (N : DModule Y.obj) : IsExternalRight N.obj (externalRight (X := X) N) :=
  ⟨nonempty_externalRight_comp_ι_iso N⟩

end External

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {T : BorelTorus k H Λ} {σ : MatrixRealisation k H} {N : ℕ}

section Family

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient smooth_prod

/-- Families of big Satake modules are coproducts of their universal maps. -/
theorem isSumOfUniversal_of_isBigSatakeFamily (hH : IsReductive k H)
    (hdec : σ.IsSumOfIntersectionCohomologyAtLevels T)
    {U : Over (Spec (CommRingCat.of k))} [IsAffine U.left] [Smooth U.hom]
    {M : DModule (U ⨯ σ.latticeAmbient N k)} (hM : IsBigSatakeFamily σ T N U M.obj)
    {J : Type*} {l : J → Λ →+ ℤ} (hl : Function.Injective l)
    (hl' : Set.range l = {ν | T.IsDominant ν ∧ σ.IsBounded N (T.loopPoint ν)})
    {I : J → SheafOfModules.{u} (differentialOperatorSheaf (σ.latticeAmbient N k))}
    (hI : ∀ j, σ.IsIntersectionCohomology T N (l j) (I j))
    {Y : J → DModule U ⥤ DModule (U ⨯ σ.latticeAmbient N k)}
    (hY : ∀ j, IsExternalRight (I j) (Y j)) : IsSumOfUniversal Y M :=
  fun _ _ => nonempty_isColimit_of_universal hH hdec hM hl hl' hI fun j => (hY j).nonempty_iso

end Family

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

namespace OpenWindow

/-- The dominant weights with their first levels and the intersection cohomology there. -/
theorem exists_dominantLevels (hH : IsReductive k H) :
    ∃ (n₀ : {l : Λ →+ ℤ // T.IsDominant l} → ℕ)
      (I : {l : Λ →+ ℤ // T.IsDominant l} → ∀ N, DModule (ambientSmooth σ N).obj),
      (∀ N, {l | n₀ l ≤ N}.Finite ∧ Set.range (fun j : {l // n₀ l ≤ N} => j.1.1) =
        {ν | T.IsDominant ν ∧ σ.IsBounded N (T.loopPoint ν)}) ∧
        ∀ l N, n₀ l ≤ N → σ.IsIntersectionCohomology T N l.1 (I l N).obj := by
  classical
  have h (l : {l : Λ →+ ℤ // T.IsDominant l}) (N : ℕ) : ∃ I : DModule (ambientSmooth σ N).obj,
      σ.IsBounded N (T.loopPoint l.1) → σ.IsIntersectionCohomology T N l.1 I.obj := by
    by_cases h : σ.IsBounded N (T.loopPoint l.1)
    · obtain ⟨A, hA⟩ := σ.exists_isIntersectionCohomology hH T l.2 h
      exact ⟨⟨A, (MatrixRealisation.IsIntersectionCohomology.isSimpleDModule hH T σ l.2 hA).1⟩,
        fun _ => hA⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose I hI using h
  have hb (l : {l : Λ →+ ℤ // T.IsDominant l}) : ∃ N, σ.IsBounded N (T.loopPoint l.1) :=
    σ.exists_isBounded _
  have hn₀ (l : {l : Λ →+ ℤ // T.IsDominant l}) (N : ℕ) :
      Nat.find (hb l) ≤ N ↔ σ.IsBounded N (T.loopPoint l.1) :=
    ⟨fun h => isBounded_mono σ h (Nat.find_spec (hb l)), fun h => Nat.find_min' (hb l) h⟩
  have hr (N : ℕ) : Set.range (fun j : {l // Nat.find (hb l) ≤ N} => j.1.1) =
      {ν | T.IsDominant ν ∧ σ.IsBounded N (T.loopPoint ν)} := by
    refine Set.ext fun ν => ⟨?_, fun h => ⟨⟨⟨ν, h.1⟩, (hn₀ _ _).2 h.2⟩, rfl⟩⟩
    rintro ⟨j, rfl⟩
    exact ⟨j.1.2, (hn₀ _ _).1 j.2⟩
  refine ⟨fun l => Nat.find (hb l), I, fun N => ⟨?_, hr N⟩, fun l N h => hI l N ((hn₀ l N).1 h)⟩
  refine Set.Finite.of_finite_image ?_ Subtype.val_injective.injOn
  refine (σ.finite_setOf_isBounded_loopPoint hH T (N := N)).subset ?_
  rintro _ ⟨l, hl, rfl⟩
  exact (hn₀ l N).1 hl

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens}
  {hV : IsAffineOpen V} {hH : IsReductive k H}

/-- Families of big Satake modules over an open are coproducts of their universal maps. -/
theorem isSumOfUniversal_externalRight (hH : IsReductive k H)
    (hdec : σ.IsSumOfIntersectionCohomologyAtLevels T)
    {M : DModule (openAmbientSmooth V σ N hV).obj}
    (hM : IsBigSatakeFamily σ T N (openCurve V) M.obj) {ι : Type*} {l : ι → Λ →+ ℤ}
    (hl : Function.Injective l)
    (hl' : Set.range l = {ν | T.IsDominant ν ∧ σ.IsBounded N (T.loopPoint ν)})
    {I : ι → DModule (ambientSmooth σ N).obj}
    (hI : ∀ i, σ.IsIntersectionCohomology T N (l i) (I i).obj) :
    IsSumOfUniversal (𝒜 := DModule (openSmooth hV).obj) (fun i => externalRight (I i)) M := by
  have : IsAffine (openCurve V).left := hV
  have : Smooth (openCurve V).hom := (openSmooth hV).property.1
  exact isSumOfUniversal_of_isBigSatakeFamily hH hdec hM hl hl' hI
    fun i => isExternalRight_externalRight (X := openSmooth hV) (I i)

variable [Algebra.FiniteType k H] {s : Γ(X.left, V)} {hs : IsCoordinate X.hom s}
  {𝒜 : HalfFormAtlas X} {F : AdjointForm k H}
  {hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    HoCrystals (schemePrestack X.obj)}

/-- The classes of the products of a crystal with the D-modules on the open. -/
theorem sheafClass_openTwists (J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0))))
    (M : DModule (openSmooth hV).obj) :
    sheafClass ((openTwists hV hH 𝒜 F E J).obj M).as.as =
      pullbackClass (deRhamMap ((openChains hL hH 𝒜 F).comp (openLabel hL V)))
        (dModuleClass E (X := openSmooth hV) M 0) *
      sheafClass ((hoPullback (openChains hL hH 𝒜 F)).obj
        ((hoPullback (chainsInι hL V)).obj J)).as.as :=
  sheafClass_moduleTwists_obj M _ _

variable [Algebra.FinitePresentation k H] (hE : ∀ X, IsCrystalComparison X (E X))
  (hloc : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat X.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)))
  (hpull : ∀ {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (f : Y ⟶ X),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y ≅
      ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙
        (SSet.hoFunctor.map (Prestack.underlyingPullback
          ((Prestack.schemeDeRham k).map f.hom))).toFunctor))
  (hext : TakesExternalFunctors E) (hσ : IsSelfDual σ)
  (hdec : σ.IsSumOfIntersectionCohomologyAtLevels T)

include hE hloc hpull hdec in
/-- The cohomology at a window of a crystal on the chains is the coproduct of its universal maps. -/
theorem isSumOfUniversal_homology {K : DerivedCategory (DModule (openAmbientSmooth V σ N hV).obj)}
    (hK : withCohomology (dModulesOff (openAmbientSmooth V σ N hV) (openCompl V σ N)) K)
    {B : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))}
    (e : (hoPullback (openSchemeWindow hV hs hH 𝒜 F T hσ N).toPoints).obj
        ((hoPullback (openChains hL hH 𝒜 F)).obj ((hoPullback (chainsInι hL V)).obj B)) ≅
      (hoPullback (openSchemeWindow hV hs hH 𝒜 F T hσ N).toScheme).obj
        ((E (openAmbientSmooth V σ N hV)).obj K)) (d : ℤ) {ι : Type*} {l : ι → Λ →+ ℤ}
    (hl : Function.Injective l)
    (hl' : Set.range l = {ν | T.IsDominant ν ∧ σ.IsBounded N (T.loopPoint ν)})
    {I : ι → DModule (ambientSmooth σ N).obj}
    (hI : ∀ i, σ.IsIntersectionCohomology T N (l i) (I i).obj) :
    IsSumOfUniversal (𝒜 := DModule (openSmooth hV).obj) (fun i => externalRight (I i))
      ((DerivedCategory.homologyFunctor (DModule (openAmbientSmooth V σ N hV).obj) d).obj K) :=
  isSumOfUniversal_externalRight hH hdec
    (isBigSatakeFamily_homology hV hs hH 𝒜 F T hL hE hloc hpull hσ hK
      (eqToIso (hoPullback_windowChains_obj hV hs hH 𝒜 F hL T hσ N B) ≪≫ e) d) hl hl' hI

include hE hloc hpull hext hdec in
/-- **Perverse crystals over an open are coproducts** of products of D-modules on the open with
crystals that have the windows of the dominant weights. -/
theorem exists_isColimit_openTwists
    {J : {l : Λ →+ ℤ // T.IsDominant l} → HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))}
    (hJ : ∀ l, HasWeightWindows hV hs hH 𝒜 F hL T hσ E (J l) l.1)
    (hJ' : ∀ l, IsPerverseIn V hH 𝒜 F hL (J l))
    {B : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))}
    (hB : IsPerverseIn V hH 𝒜 F hL B) :
    ∃ (M : {l : Λ →+ ℤ // T.IsDominant l} → DModule (openSmooth hV).obj)
      (φ : ∀ l, (openTwists hV hH 𝒜 F E (J l)).obj (M l) ⟶
        (hoPullback (openChains hL hH 𝒜 F)).obj ((hoPullback (chainsInι hL V)).obj B)),
      (∀ l A, Function.Bijective fun f : A ⟶ M l => (openTwists hV hH 𝒜 F E (J l)).map f ≫ φ l) ∧
        Nonempty (IsColimit (Cofan.mk _ φ)) := by
  obtain ⟨n₀, I, hn₀, hI⟩ := exists_dominantLevels (σ := σ) (T := T) hH
  have hsum {N K} hK e := isSumOfUniversal_homology (hV := hV) (hs := hs) (hH := hH) (𝒜 := 𝒜)
    (F := F) (B := B) (N := N) (K := K) hE hloc hpull hσ hdec hK e
    ((openSchemeWindow hV hs hH 𝒜 F T hσ N).dim - 1) (fun _ _ h => Subtype.ext (Subtype.ext h))
    (hn₀ N).2 (I := fun j => I j.1 N) fun j => hI _ _ j.2
  have hβ : restrictCentre (isChartedIn.map hH) (openSign H V) *
      restrictCentre (isChartedIn.map hH) (openSign H V) =
        (1 : (chartedOpen V 𝒜 F hH).baseCenter) :=
    (map_mul _ _ _).symm.trans ((congrArg _ ((map_mul _ _ _).symm.trans
      ((congrArg _ (grassmannianSign_mul_self 0)).trans (map_one _)))).trans (map_one _))
  have hadj (l : {l : Λ →+ ℤ // T.IsDominant l}) :
      (externalRight (X := openSmooth hV) (I l (n₀ l))).IsLeftAdjoint :=
    isLeftAdjoint_externalRight _
  refine exists_isColimit_of_windows (P := chartedOpen V 𝒜 F hH) (s := 1) (n₀ := n₀)
    (𝒲 := openSchemeWindow hV hs hH 𝒜 F T hσ) (E := fun N => E (openAmbientSmooth V σ N hV))
    (Y := fun l N => externalRight (I l N)) (T := fun l => openTwists hV hH 𝒜 F E (J l)) hβ
    (fun a => (chartedMovingClass hV hs hH 𝒜 F).exists_level σ
      (exists_loopTorsorClass_eq_movingClass hV hs hH 𝒜 F a)) (fun N => hE _)
    (fun l N hN => (hJ l).nonempty_openTwists_iso hext (hI l N hN)) ?_ (fun N => (hn₀ N).1) hadj
    hB.negated hB.hasChartBound (by simpa using hB.subsingleton_hom) ?_
  · exact fun l N hN A => ⟨dModulesOff_externalRight hH l.2 (hI l N hN) A,
      negatedCrystalsOff_moduleTwists A hβ _
        ⟨(hJ' l).negated, (hJ l).mem_zeroCrystals ((hn₀ N).2.subset ⟨⟨l, hN⟩, rfl⟩).2⟩⟩
  · rintro N K hK - ⟨e⟩
    exact hsum hK e

end OpenWindow

end SatakeTheory

end
