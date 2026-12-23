import Canon.Lemmas.SatakeTheory.Existence.InverseImage.Proofs.ClosedClasses
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.FibreCodimension
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.LatticeSupports
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.ChartCrystals
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.PairClasses
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.LatticeModules

/-!
# Products of values of Satake modules on charts of pairs of lattices

Let a crystal on the pairs of lattices come from the product of the values of two objects of the
Satake category on framed chains.  On a chart it is the crystal of the external product of two
members.

## Main results

* `SatakeTheory.OneLabel.sheafClass_crystal`: the classes of the crystals of Satake modules.
* `SatakeTheory.OneLabel.isCrystalOfModule_pairs`: the crystal on a chart.
-/

noncomputable section

universe w u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedGeometry LanglandsStatement
  LanglandsSatake HopfAlgebra
open ClassicalLanglands (IsZeroOn IsHolonomicDModule pushforwardDModule)
open DerivedGeometry.ClassicalPrestack (deRhamMap restrictPointsι)
open DerivedGeometry.ClosedSupport (pointRange)
open DerivedGeometry.Prestack (QCoh SheafClasses pullbackClass schemeDeRham sheafClass
  underlyingPullback)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)

namespace SatakeTheory.OneLabel

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H) {P : BorelTorus k H X}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))
  (hET : TakesExternalProducts E) (hρ : IsSelfDual ρ)
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  (hLE : L.crystal = levelCrystal ρ P E)

omit [IsAlgClosed k] in
/-- The class of the crystal of a D-module. -/
theorem sheafClass_single {Y : (smoothSeparatedFiniteType k).FullSubcategory} (M : DModule Y.obj)
    (n : ℤ) : sheafClass ((E Y).obj ((DerivedCategory.singleFunctor _ n).obj M)).as.as =
      dModuleClass E M n :=
  sheafClass_eq_dModuleClass_iff.2 ⟨Iso.refl _⟩

/-- Satake modules as D-modules. -/
abbrev satakeModule {n : ℕ} (M : (ρ.IsSatakeModule P n).FullSubcategory) :
    DModule (ambientSmooth ρ n).obj :=
  ⟨M.obj, isSatakeModule_le ρ P n _ M.property⟩

/-- Objects under a composite functor. -/
theorem obj_eq_of_eq_comp {𝒜 ℬ 𝒞 𝒟 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒞] [Category* 𝒟]
    {K : 𝒜 ⥤ 𝒟} {F : 𝒜 ⥤ ℬ} {S : ℬ ⥤ 𝒞} {G : 𝒞 ⥤ 𝒟} (h : K = F ⋙ S ⋙ G) {M : 𝒜} {N : ℬ}
    (hN : F.obj M = N) : K.obj M = G.obj (S.obj N) := by
  subst h hN
  rfl

omit [ConnectedSpace (PrimeSpectrum H)] in
include hLE in
/-- The crystals of Satake modules. -/
theorem crystal_obj_eq {n : ℕ} (M : (ρ.IsSatakeModule P n).FullSubcategory) :
    (L.crystal n).obj M = (E (ambientSmooth ρ n)).obj
      ((DerivedCategory.singleFunctor _ (levelDegree ρ n)).obj (satakeModule M)) :=
  obj_eq_of_eq_comp ((congrFun hLE n).trans (levelCrystal_eq ρ P E n)) rfl

omit [ConnectedSpace (PrimeSpectrum H)] in
include hLE in
/-- The classes of the crystals of Satake modules. -/
theorem sheafClass_crystal {n : ℕ} (M : (ρ.IsSatakeModule P n).FullSubcategory) :
    sheafClass ((L.crystal n).obj M).as.as =
      dModuleClass E (X := ambientSmooth ρ n) (satakeModule M) (levelDegree ρ n) := by
  rw [crystal_obj_eq hLE]
  exact sheafClass_single _ _

variable {a N : ℕ} {l l' : X →+ ℤ} (hlN : ρ.IsBounded N (P.loopPoint l)) {A B : ρ.SatakeCategory P}
  (hA : LevelFunctors.start A ≤ a + N) (hB : LevelFunctors.start B ≤ a)
  (hA' : ρ.IsIntersectionCohomology P (a + N) l (StableSystem.obj A.obj (a + N)))
  (hB' : ρ.IsIntersectionCohomology P a l' (StableSystem.obj B.obj a))

/-- The direct image of a Satake module in the fibres of a chart. -/
def fibreModule (c : PairChart ρ a N) (M : (ρ.IsSatakeModule P a).FullSubcategory) :
    DModule (ambientSmooth ρ (a + N)).obj :=
  ⟨(pushforwardDModule c.fibre).obj M.obj,
    ClassicalLanglands.isQuasicoherentDModule_pushforwardModules
      (ClassicalLanglands.hasTransferCharts c.fibre) (isSatakeModule_le ρ P a _ M.property)⟩

include hH hE hloc hpull hET hρ hLE hlN hA' hB' in
/-- **The crystal of a pair of lattices on a chart.** -/
theorem isCrystalOfModule_pairs {K : Crystals (framedChains k H 2)} (hK : sheafClass K.as.as =
      pullbackClass (deRhamMap (firstPair k H)) (sheafClass ((L.toCrystals
          (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k).obj A).as.as) *
        pullbackClass (deRhamMap (lastPair k H)) (sheafClass ((L.toCrystals
          (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k).obj B).as.as))
    {M : Crystals (schemeFunctor (pairAmbient ρ (a + N)))}
    (hM : ZeroOver {x | pointRange x ⊆ (framedPairLocus ρ a N).compl} M)
    (e : Nonempty ((crystalPullback (framedPairPoint ρ a N).functor).obj M ≅
      (crystalPullback (restrictPointsι (framedChains k H 2) (pairLevel ρ a N)
        pairLevel_of_hom)).obj K)) (c : PairChart ρ a N)
    (hc : (c.lattice.left ⁻¹' latticeLocus ρ N (a + N)).Nonempty) :
    IsCrystalOfModule E (X := smoothProd c.baseSmooth (ambientSmooth ρ (a + N)))
      (c.chartModule (satakeModule ⟨_, LevelFunctors.mem hA⟩)
        (fibreModule c ⟨_, LevelFunctors.mem hB⟩)) (levelDegree ρ (a + N) + levelDegree ρ (a + N))
      ((Prestack.sheafPullback ((schemeDeRham k).map c.pairs)).obj M).as.as := by
  have h₀ : IsZeroOn (StableSystem.obj B.obj a) (latticeLocus ρ a a).compl :=
    isZeroOn_compl_latticeLocus hH hB'.1 hB'
  have h₁ := c.pullbackClass_loops_eq L (R := k) hA hB hK e
  rw [sheafClass_crystal hLE, sheafClass_crystal hLE] at h₁
  have h₂ := pullCrystalClass_dModuleClass_pushforward hE hloc hpull (Y := ambientSmooth ρ a)
    (Z := ambientSmooth ρ (a + N)) c.fibre (d := levelDegree ρ a) (d' := levelDegree ρ (a + N))
    (M := satakeModule ⟨_, LevelFunctors.mem hB⟩) (fun W hW V hV => h₀ V (hV.trans fun x hx hxl =>
      hW.le_bot ⟨hx, latticeLocus_subset_dimensionPairLocus hρ c hc hxl⟩))
    (N := fibreModule c ⟨_, LevelFunctors.mem hB⟩) ⟨Iso.refl _⟩ (m := levelDegree ρ (a + N))
    (n := levelDegree ρ a) (add_comm _ _)
  exact ⟨c.nonempty_crystal_iso hE hloc hpull hET hH P (isZeroOn_compl_latticeLocus hH hlN hA')
    (fun W hW => (ClassicalLanglands.isZeroOn_pushforwardDModule_iff c.fibre _).2 fun V hV =>
      h₀ V (hV.trans hW)) h₂ hM h₁⟩

end SatakeTheory.OneLabel

end
