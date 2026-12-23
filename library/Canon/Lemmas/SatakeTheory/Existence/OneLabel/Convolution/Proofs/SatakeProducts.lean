import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.FramedValues
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.SupportCovers
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.TwistedPairs
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.UniversalSums
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.AdditiveModules
import Canon.Lemmas.SatakeTheory.PinningPart2.SurjInduction.ProductMembers

/-!
# Universal products of the Satake category

On chains of three bundles, the first one framed, the product of the crystals of two objects of the
Satake category has a universal arrow to the crystal of their product on the outer bundles.

## Main results

* `SatakeTheory.OneLabel.hasUniversalProduct`
-/

noncomputable section

universe w u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedGeometry LanglandsStatement
  LanglandsSatake HopfAlgebra MonoidalCategory
open ClassicalLanglands (IsZeroOn pushforwardDModule)
open DerivedGeometry.ClassicalPrestack (deRhamMap restrictPointsι)
open DerivedGeometry.ClosedSupport (pointRange)
open DerivedGeometry.Prestack (QCoh pullbackClass schemeDeRham sheafClass underlyingPullback)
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

omit [ConnectedSpace (PrimeSpectrum H)] in
include hE hLE in
/-- The crystals of Satake modules vanish off the lattices. -/
theorem zeroOver_crystal {n : ℕ} (M : (ρ.IsSatakeModule P n).FullSubcategory) :
    ZeroOver {x | pointRange x ⊆ (latticeLocus ρ n n).compl} ((L.crystal n).obj M) := by
  have hM : IsZeroOn M.obj (latticeLocus ρ n n).compl := by
    obtain ⟨S, hS⟩ := M.property.2.1
    refine hS _ (Set.disjoint_left.2 fun x hx hxS => hx ?_)
    obtain ⟨l, -, hl⟩ := Set.mem_iUnion₂.1 hxS
    refine closure_mono ?_ hl
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨g, hg.1, rfl⟩
  rw [crystal_obj_eq hLE]
  exact fun y hy n => ((hE (ambientSmooth ρ _)).vanishesOn_single (Iso.refl _) (M := satakeModule M)
    hM).homologyVanishes hy n

variable [MonoidalCategory (ρ.SatakeCategory P)] (hM : ρ.HasConvolutionMembers P)

include hH hE hloc hpull hET hρ hLE hM in
/-- **Universal products of simple objects.** -/
theorem hasUniversalProduct_of_isIntersectionCohomologySystem {l l' : X →+ ℤ}
    {A B : ρ.SatakeCategory P} (hl : P.IsDominant l) (hl' : P.IsDominant l')
    (hA : ρ.IsIntersectionCohomologySystem P l A) (hB : ρ.IsIntersectionCohomologySystem P l' B) :
    HasUniversalProduct L A B := by
  intro K hK
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  let C : ρ.SatakeCategory P := A ⊗ B
  obtain ⟨n₀, h₀⟩ := exists_push_twistedProduct_iso_member hH hM A B
  obtain ⟨nA, hA⟩ := hA
  obtain ⟨nB, hB⟩ := hB
  let a := n₀ + nB + LevelFunctors.start B + LevelFunctors.start C
  let N := n₀ + nA + LevelFunctors.start A
  have hA₁ : LevelFunctors.start A ≤ N := by omega
  have hB₁ : LevelFunctors.start B ≤ a := by omega
  have hC₁ : LevelFunctors.start C ≤ a + N := by omega
  have hA₂ := hA (a + N) (by omega)
  have hB₂ := hB a (by omega)
  obtain ⟨hT, hTC⟩ := h₀ a N (by omega) (by omega)
  obtain ⟨M, hM₀, e⟩ := (isLocusCover_framedPairPoint (ρ := ρ) (a := a) (N := N) hH
    P).exists_crystalPullback_iso ((crystalPullback (restrictPointsι (framedChains k H 2)
      (pairLevel ρ a N) pairLevel_of_hom)).obj K)
  let T : DModule (pairAmbient ρ (a + N)) := ⟨_, hT.1.1⟩
  have hA₃ : LevelFunctors.start A ≤ a + N := hA₁.trans (Nat.le_add_left N a)
  obtain ⟨θ⟩ := nonempty_twistedCrystal_iso hH hE hloc hpull hET hρ hLE hl hl' (hA N (by omega)).1
    hA₃ hB₁ hA₂ hB₂ hK hM₀ e (T := T) rfl
  obtain ⟨η, hη⟩ := hρ.exists_universalArrow_twistedProduct (fun Y => (hE Y).isEquivalence) hloc
    hpull (LevelFunctors.mem hA₃).1 (LevelFunctors.mem hB₁).1 (T := T) rfl hT
    (C := satakeModule ⟨_, LevelFunctors.mem hC₁⟩) hTC (m := levelDegree ρ (a + N) +
      levelDegree ρ (a + N)) rfl
  obtain ⟨η', hη'⟩ : ∃ η' : M ⟶ (crystalPullback (ClassicalPrestack.ofFunctorMap
      ((Scheme.schemePoints (.of k)).map prod.snd))).obj ((L.crystal (a + N)).obj
        ⟨_, LevelFunctors.mem hC₁⟩), (crystalPullback _).IsUniversalArrowTo η' := by
    rw [crystal_obj_eq hLE]
    have := θ.isIso_hom
    exact ⟨θ.hom ≫ η, (Functor.IsUniversalArrowTo.precomp_iff _ _).2 hη⟩
  have j := L.nonempty_framedLines_iso (R := k) hC₁
  rw [crystalPullback_comp] at j
  exact exists_isUniversalArrowTo_of_covers lastLine_comp_restrictPointsι.symm
    lastLine_comp_framedLinePoint.symm isLocusCover_lines isLocusCover_pairs
    (isLocusCover_framedLinePoint hH P) (isLocusCover_framedPairPoint hH P)
    (zeroOver_pairs hA₁ hB₁ hK) (zeroOver_crystalPullback (fun _ hx => hx) (mem_zeroCrystals_iff.1
      (L.supportedAt_toCrystals_of_start_le _ 0 1 hC₁))) hM₀ (zeroOver_crystal hE hLE _)
    (e.map Iso.symm) j hη'

include hH hE hloc hpull hET hρ hLE hM in
/-- **The product of the crystals of two objects of the Satake category** has a universal arrow to
the crystal of their product. -/
theorem hasUniversalProduct [MonoidalPreadditive (ρ.SatakeCategory P)]
    (hss : ∀ A, ρ.IsSumOfIntersectionCohomology P A) (A B : ρ.SatakeCategory P) :
    HasUniversalProduct L A B :=
  hasUniversalProduct_of_simple
    (fun n => hLE ▸ additive_levelCrystal ρ P (fun Y => (hE Y).isEquivalence) n) hss
    (fun _ _ _ _ hl hl' => hasUniversalProduct_of_isIntersectionCohomologySystem hH hE hloc hpull
      hET hρ hLE hM hl hl') A B

end SatakeTheory.OneLabel

end
