import Canon.Lemmas.MainEquivalence.Exchange.Proofs.FrameFreeModules
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.LatticeWindow
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.PairMaps
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.PairMembers
import Canon.Lemmas.SatakeTheory.Unique.BigModules.Socle
import Canon.Lemmas.SatakeTheory.Unique.Values.WindowCones

/-!
# Maps from the crystals of simple objects

A crystal on chains of two bundles that has on the affine Grassmannian the bound zero and no lower
one has lowest cohomology at the lattices of a level.  There it does not see frames, so it is a big
Satake module and contains the module of a simple object of the Satake category.

## Main results

* `SatakeTheory.MainEquivalence.exists_pairCrystal_hom_ne_zero`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsSatake
  HopfAlgebra
open ClassicalLanglands (pushforwardDModule)
open DerivedGeometry.SmoothCrystals (qcQuasiIso fromKFlat)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open SatakeTheory.OneLabel

namespace SatakeTheory.MainEquivalence

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  preadditiveCrystals

/-- Maps to the lowest cohomology are seen in the complex. -/
theorem nontrivial_singleFunctor_hom {A : Type*} [Category* A] [Abelian A]
    [HasDerivedCategory.{w} A] {K : DerivedCategory A} {d : ℤ} [K.IsGE d] {M : A}
    {g : M ⟶ (DerivedCategory.homologyFunctor A d).obj K} (hg : g ≠ 0) :
    Nontrivial ((DerivedCategory.singleFunctor A d).obj M ⟶ K) := by
  obtain ⟨τ, -, hτ⟩ := exists_lowestCohomology_lifts K d
  refine ⟨(DerivedCategory.singleFunctor A d).map g ≫ τ, 0, fun h => hg
    ((DerivedCategory.singleFunctor A d).map_injective (hτ _ ?_ (h.trans ?_)))⟩
  · exact DerivedCategory.TStructure.t.isLE_of_le _ d _ (lt_add_one d).le
  · simp

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H) {P : BorelTorus k H X}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (Prestack.QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  (hLE : L.crystal = levelCrystal ρ P E) (hρ : IsSelfDual ρ) {N : ℕ} {A : PairCrystals k H}

include hH hE hLE hρ

/-- Maps from the crystal of an object of the Satake category are seen at a member. -/
theorem nontrivial_pairCrystal_hom {V : ρ.SatakeCategory P} (hV : StableSystem.start V.obj ≤ N)
    (hS : ∀ m, N ≤ m → ρ.IsSatakeModule P m (StableSystem.obj V.obj m)) (hA : HasFramedBound 0 A)
    {K : DerivedCategory (DModule (ambientSmooth ρ N).obj)}
    (e : (hoPullback (framedLevelι ρ N)).obj ((hoPullback (framedToLoops k H 1)).obj A) ≅
      (hoPullback (framedLinePoint ρ N).functor).obj ((E (ambientSmooth ρ N)).obj K))
    [Nontrivial ((DerivedCategory.singleFunctor _ (levelDegree ρ N)).obj
      (satakeModule ⟨_, hS N le_rfl⟩) ⟶ K)] : Nontrivial ((pairCrystal L).obj V ⟶ A) := by
  have W := isCrystalWindow_framedLines hH hE hρ P N
  obtain ⟨j⟩ := nonempty_pairCrystal_iso hV hS hLE
  have h₁ := @Function.Injective.nontrivial _ _ ‹_› _
    (W.bijective_window (withCohomology_satakeModule hLE hE _) (L := K)).1
  have h₂ := @Function.Injective.nontrivial _ _ h₁ _ (j.symm.homCongr e.symm).injective
  have h₃ := @Function.Surjective.nontrivial _ _ h₂ _ (W.bijective_source
    (zeroOver_crystalPullback (F := framedToLoops k H 1) (fun _ hx => hx)
      (zeroOver_pairCrystal hV hS)) rfl).2
  exact @Function.Surjective.nontrivial _ _ h₃ _ (bijective_pairCrystal_map hH hE hLE hρ V hA).2

/-- **A crystal with the bound zero and no lower one** receives a map from the crystal of a simple
object. -/
theorem exists_pairCrystal_hom_ne_zero
    (hloc : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
      (fromKFlat X.obj ⋙ DerivedCategory.Q).IsLocalization
        ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)))
    (hpull : ∀ {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (f : Y ⟶ X),
      Nonempty (transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y ≅
        ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙ (SSet.hoFunctor.map
          (Prestack.underlyingPullback ((Prestack.schemeDeRham k).map f.hom))).toFunctor))
    (hA : ZeroOver (offLevel ρ N) A) (h₀ : HasFramedBound 0 A) (h₁ : ¬ HasFramedBound (-1) A) :
    ∃ V : ρ.SatakeCategory P, Simple V ∧ ∃ f : (pairCrystal L).obj V ⟶ A, f ≠ 0 := by
  have W := isCrystalWindow_framedLines hH hE hρ P N
  let B := (hoPullback (framedToLoops k H 1)).obj A
  have hneg : negatedCrystals (-1) B := rfl
  obtain ⟨K, hK, ⟨e⟩⟩ := W.exists_window hneg
  have hB := zeroOver_crystalPullback (F := framedToLoops k H 1) (fun _ hx => hx) hA
  let d : ℤ := levelDegree ρ N
  have : K.IsGE d := sub_zero d ▸ W.isGE hneg hK e h₀
  have hz : ¬ IsZero ((DerivedCategory.homologyFunctor _ d).obj K) := fun hz =>
    h₁ (W.hasChartBound hB hK e ((DerivedCategory.isGE_iff _ _).2 fun n hn => by
      obtain rfl | hn := eq_or_lt_of_le (Int.lt_add_one_iff.1 (sub_neg_eq_add d 1 ▸ hn))
      · exact hz
      · exact (DerivedCategory.isGE_iff K d).1 inferInstance n hn))
  have hbig := isBigSatakeModule_homology (P := P) hH hE hloc hpull hK (B := B) (fun S F G α => by
    have := Prestack.quasicategory_qcoh S.deRham
    have := Prestack.quasicategory_qcoh (loopPrestack k H (Fin (1 + 1))).deRham
    obtain ⟨i⟩ := (LanglandsTheory.areNaturallyEquivalent_underlyingPullback_deRhamMap
      α).nonempty_iso_hoFunctor
    have j : crystalPullback (F.comp (framedToLoops k H 1)) ≅
      crystalPullback (G.comp (framedToLoops k H 1)) := i
    rw [crystalPullback_comp, crystalPullback_comp] at j
    exact ⟨j.app A⟩) e d
  obtain ⟨ν, M, hν, hM, f, hf⟩ := hbig.exists_hom_ne_zero hH fun h => hz
    ((IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ ((IsZero.iff_id_eq_zero _).1 h)))
  obtain ⟨V, hV, hVM⟩ := ρ.exists_isIntersectionCohomology_stableFrom hH P hν hM.1
  obtain ⟨i⟩ := MatrixRealisation.IsIntersectionCohomology.nonempty_iso hH P ρ hν (hVM N le_rfl) hM
  refine ⟨V, ρ.simple_intersectionCohomologySystem hH P hν ⟨N, hVM⟩, ?_⟩
  have hS (m : ℕ) (hm : N ≤ m) : ρ.IsSatakeModule P m (StableSystem.obj V.obj m) :=
    MatrixRealisation.IsIntersectionCohomology.isSatakeModule hH P ρ hν (hVM m hm)
  let g : satakeModule ⟨_, hS N le_rfl⟩ ⟶ (DerivedCategory.homologyFunctor _ d).obj K :=
    ObjectProperty.homMk (i.hom ≫ f)
  have := nontrivial_singleFunctor_hom (g := g) fun h => hf ((cancel_epi i.hom).1
    ((congrArg (fun m => m.hom) h).trans comp_zero.symm))
  have := nontrivial_pairCrystal_hom hH hE hLE hρ hV hS h₀ e
  exact exists_ne 0

end SatakeTheory.MainEquivalence

end
