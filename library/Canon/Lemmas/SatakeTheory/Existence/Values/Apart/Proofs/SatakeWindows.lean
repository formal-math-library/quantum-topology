import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.LatticeModules
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ExternalFactors
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ExternalProducts
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ModuleWindows
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.StepRestriction
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.OpenValues

/-!
# The values of objects of the Satake category are D-modules on windows

The half-twisted sheaf over one step of an object of the Satake category restricts to a crystal on
the Grassmannian that is, over affine opens of the curve with a coordinate, the inverse image of the
D-module of the object along the projection to the lattice ambient.

## Main result

* `SatakeTheory.isModuleInWindows_satake`
-/

noncomputable section

universe u w

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra DerivedGeometry LanglandsStatement SSet
  Simplicial
open ClassicalLanglands (pushforwardDModule)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open SSet.Truncated (HomotopyCategory)
open SatakeTheory.OneLabel

namespace SatakeTheory

open OpenWindow

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ)
  {ρ : MatrixRealisation k H}

omit [IsAlgClosed k] in
/-- The pullback of a crystal is a D-module on a window if it is so as a pullback to the points with
a root. -/
theorem SchemeWindow.reads_of_iso {Q T : ClassicalPrestack k} {β : Q.baseCenter}
    {V : SchemeWindow Q β} [HasDerivedCategory.{w} (DModule V.scheme.obj)]
    {E : DerivedCategory (DModule V.scheme.obj) ⥤ HoCrystals (schemePrestack V.scheme.obj)} {n : ℤ}
    {K : Q.toBasedCategory ⥤ᵇ T.toBasedCategory} {J : HoCrystals T}
    (h : ZeroOver V.off ((crystalPullback K).obj J)) {C : HoCrystals (schemePrestack V.scheme.obj)}
    (i : Nonempty ((crystalPullback (V.toPoints.comp K)).obj J ≅
      (crystalPullback V.toScheme).obj C))
    (hC : ∃ M, dModulesOff V.scheme V.compl M ∧
      Nonempty (C ≅ E.obj ((DerivedCategory.singleFunctor _ n).obj M))) :
    V.Reads E n ((crystalPullback K).obj J) := by
  refine ⟨mem_zeroCrystals_iff.2 h, ?_⟩
  obtain ⟨M, hM, ⟨j⟩⟩ := hC
  obtain ⟨i⟩ := i
  exact ⟨M, hM, ⟨eqToIso (Functor.congr_obj (crystalPullback_comp V.toPoints K) J).symm ≪≫ i ≪≫
    (crystalPullback V.toScheme).mapIso j⟩⟩

/-- Satake modules vanish off the lattices of loops. -/
theorem dModulesOff_satakeModule {N : ℕ} (M : (ρ.IsSatakeModule P N).FullSubcategory) :
    dModulesOff (ambientSmooth ρ N)
      ⟨(closure (ρ.levelPoints N Set.univ))ᶜ, isClosed_closure.isOpen_compl⟩
        ((ObjectProperty.ιOfLE (isSatakeModule_le ρ P N)).obj M) := by
  obtain ⟨S, hS⟩ := M.property.2.1
  have h (l : Λ →+ ℤ) : ρ.schubertVariety P N l ⊆ closure (ρ.levelPoints N Set.univ) :=
    closure_mono (Set.image_mono fun _ hg => ⟨hg.1, Set.mem_univ _⟩)
  exact dModulesOff_iff_isZeroOn.2 (hS _ (Set.disjoint_compl_left_iff_subset.2
    (Set.iUnion₂_subset fun l _ => h l)))

omit [IsAlgClosed k] [CharZero k] in
/-- The dimension of the ambient of one moving label. -/
theorem openDim_sub_one (N : ℕ) : (openDim ρ N : ℤ) - 1 = levelDegree ρ N := by
  simp only [openDim, levelDegree, mul_pow, Finset.mul_sum]
  push_cast
  ring

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    DerivedCategory (DModule Y.obj) ⥤ HoCrystals (schemePrestack Y.obj)}
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (Prestack.underlyingPullback
          ((Prestack.schemeDeRham k).map f.hom))).toFunctor))

include hloc hpull

omit X [IsAlgClosed k] in
/-- **The pullbacks of crystals of D-modules** along smooth maps are D-modules. -/
theorem exists_smoothPullback {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Y ⟶ Z)
    [Smooth f.hom.left] {C : Type*} [Category* C] {G : C ⥤ HoCrystals (schemePrestack Z.obj)}
    {K : C ⥤ DModule Z.obj} {n : ℤ} (hG : G = K ⋙ DerivedCategory.singleFunctor _ n ⋙ E Z) {c : C}
    {U : Z.obj.left.Opens} (hc : dModulesOff Z U (K.obj c)) {m : ℤ} (hm : m = n) :
    ∃ M, dModulesOff Y (f.hom.left ⁻¹ᵁ U) M ∧
      Nonempty ((crystalPullback (ClassicalPrestack.ofFunctorMap
          ((Scheme.schemePoints (.of k)).map f.hom))).obj (G.obj c) ≅
        (E Y).obj ((DerivedCategory.singleFunctor _ m).obj M)) := by
  subst hG hm
  refine ⟨(transferDModule f.hom).obj (K.obj c), dModulesOff_transferDModule f.hom hc, ?_⟩
  obtain ⟨j⟩ := nonempty_singleCrystal_pullback_iso f (hloc _) (hpull f).some m
  exact ⟨j.app (K.obj c)⟩

variable [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) (hρ : IsSelfDual ρ)

variable (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}

/-- **The values of objects of the Satake category are D-modules on the windows.** -/
theorem isModuleInWindows_satake (hLE : L.crystal = levelCrystal ρ P E)
    (A : ρ.SatakeCategory P) {M : (localHeckeSheaves k H X) _⦋0⦌}
    (e : (stepSheaf hH 𝒜 F hL).obj ((L.toCrystals
      (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k).obj A) =
        HomotopyCategory.mk M) (hM) :
    IsModuleInWindows hH 𝒜 F P hρ E (hoObj (grassmannianRestriction M hM)) := by
  rw [grassmannianRestriction_stepSheaf hH 𝒜 F hL e hM]
  intro V s hV hs
  have hc {K} : (hoPullback (chartedOpenι hH 𝒜 F V)).obj
      ((crystalPullback (grassmannianRooted hL 0)).obj K) =
        (crystalPullback ((chartedOpenι hH 𝒜 F V).comp (grassmannianRooted hL 0))).obj K :=
    (Functor.congr_obj (crystalPullback_comp _ _) K).symm
  rw [hc]
  obtain ⟨N, hN⟩ : ∃ N, LevelFunctors.start A ≤ N := ⟨_, le_rfl⟩
  obtain ⟨α⟩ := nonempty_openLoops_hom hH 𝒜 F hL hV hs
  have h₀ := zeroOver_pullback_toCrystals hH 𝒜 F hasOneLabel_identity hL
    startEnd ((chartedOpenι hH 𝒜 F V).comp (grassmannianRooted hL 0)) (fun a => a.property) α L
      (R := k) hN (β := restrictCentre (isChartedIn.map hH) (openSign H V))
      (isDoubleCover_canonicalRoots hH (spinorRootChain hH 𝒜 F)
        (((chartedOpenι hH 𝒜 F V).comp (grassmannianRooted hL 0)).toFunctor ⋙
          Functor.Fiber.fiberInclusion) (fun a => a.property) (Iso.refl _)
            fun a => isNegation_grassmannianSign a.obj.obj)
  have i := nonempty_openValue_iso hV hs hH 𝒜 F hL P L (R := k) hρ hN
  let f : (openSchemeWindow hV hs hH 𝒜 F P hρ N).scheme ⟶ ambientSmooth ρ N :=
    ObjectProperty.homMk (prod.snd : openAmbient V ρ N ⟶ _)
  have : Smooth f.hom.left := by
    have : Smooth (openCurve V).hom := (smoothSeparatedFiniteType_openCurve V hV).1
    exact MorphismProperty.of_isPullback (P := @Smooth) (LanglandsSatake.isPullback_prod_left _ _)
      this
  have h := exists_smoothPullback hloc hpull f (G := L.crystal N) (congrFun hLE N)
    (c := ⟨_, LevelFunctors.mem hN⟩) (dModulesOff_satakeModule P ⟨_, LevelFunctors.mem hN⟩)
      (openDim_sub_one N)
  have h' := SchemeWindow.reads_of_iso h₀ i h
  exact ⟨N, h'⟩

end SatakeTheory

end
