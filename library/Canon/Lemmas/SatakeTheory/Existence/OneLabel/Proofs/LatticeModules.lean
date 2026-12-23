import Canon.Lemmas.SatakeTheory.Existence.InverseImage.ClosedInverse
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LevelCodimension
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.LatticeFunctor
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SatakeInvariance
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.OpenPart
import Canon.Lemmas.SatakeTheory.IntermediateClauses

/-!
# Crystals of Satake modules

A Satake module on the lattice ambient of level `N`, in degree `levelDegree ρ N`, gives a crystal.
The crystal of its direct image in the next level restricts to it and vanishes off the ambient of
level `N`.

## Main definitions and results

* `SatakeTheory.OneLabel.levelCrystal`: the crystals.
* `SatakeTheory.OneLabel.nonempty_levelCrystal_iso`: the restriction from the next level.
* `SatakeTheory.OneLabel.zeroOver_levelCrystal`: the support.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory LanglandsStatement DerivedGeometry
open ClassicalLanglands (pushforwardDModule)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)

namespace SatakeTheory.OneLabel

section

variable {C C' D A B G G' : Type*} [Category* C] [Category* C'] [Category* D] [Category* A]
  [Category* B] [Category* G] [Category* G']

/-- Composites of functors in another order of the brackets. -/
theorem nonempty_iso_comp {L : C ⥤ G} {J : C ⥤ C'} {F : C' ⥤ A} {S : A ⥤ B} {E : B ⥤ G'}
    {K : G' ⥤ G} (h : Nonempty ((J ⋙ F) ⋙ S ⋙ E ⋙ K ≅ L)) :
    Nonempty (L ≅ (J ⋙ F ⋙ S ⋙ E) ⋙ K) :=
  h.map Iso.symm

/-- A functor and its restriction to objects with a property. -/
theorem ιOfLE_comp_ι {P Q : ObjectProperty C} {P' Q' : ObjectProperty D} (h : P ≤ Q) (h' : P' ≤ Q')
    (L : C ⥤ D) (hL : ∀ M : P.FullSubcategory, P' (L.obj M.obj)) :
    ObjectProperty.ιOfLE h ⋙ Q.ι ⋙ L =
      (P'.lift (P.ι ⋙ L) hL ⋙ ObjectProperty.ιOfLE h') ⋙ Q'.ι :=
  rfl

end

/-- Direct images along closed immersions vanish off the range. -/
theorem isZeroOn_compl_range {k : Type u} [Field k] [CharZero k] {Y Z : Over (Spec (.of k))}
    [Smooth Y.hom] [Smooth Z.hom] (i : Y ⟶ Z) [IsClosedImmersion i.left]
    (M : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    ClassicalLanglands.IsZeroOn ((pushforwardDModule i).obj M)
      ⟨(Set.range i.left)ᶜ, i.left.isClosedEmbedding.isClosed_range.isOpen_compl⟩ :=
  (ClassicalLanglands.isZeroOn_pushforwardDModule_iff i M).2 fun _ hU =>
    subsingleton_of_forall_eq 0 fun _ =>
      dSections_ext_nhds fun _ hz => (hU hz ⟨_, rfl⟩).elim

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H)

/-- Pullback of crystals to the lattice ambient of the level below. -/
theorem crystalPullback_windowInclusion (N : ℕ) : crystalPullback (windowInclusion ρ N) =
    (SSet.hoFunctor.map (Prestack.underlyingPullback
      ((Prestack.schemeDeRham k).map (ρ.ambientInclusion N k)))).toFunctor :=
  rfl

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable [IsAlgClosed k] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : HopfAlgebra.BorelTorus k H X)
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  (E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (Prestack.QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1}))

omit [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  in
/-- Satake modules are quasi-coherent. -/
theorem isSatakeModule_le (N : ℕ) :
    ρ.IsSatakeModule P N ≤ isQuasicoherentDModule (ρ.latticeAmbient N k) :=
  fun _ h => isQuasicoherent_of_isHolonomic h.1

/-- The crystals of Satake modules. -/
def levelCrystal (N : ℕ) :
    (ρ.IsSatakeModule P N).FullSubcategory ⥤ Crystals (windowPoints ρ N) :=
  ObjectProperty.ιOfLE (isSatakeModule_le ρ P N) ⋙
    DerivedCategory.singleFunctor (DModule (ambientSmooth ρ N).obj) (levelDegree ρ N) ⋙
      E (ambientSmooth ρ N)

/-- The definition, with the types of the factors. -/
theorem levelCrystal_eq (N : ℕ) : levelCrystal ρ P E N =
    ObjectProperty.ιOfLE (isSatakeModule_le ρ P N) ⋙
      DerivedCategory.singleFunctor (DModule (ambientSmooth ρ N).obj) (levelDegree ρ N) ⋙
        E (ambientSmooth ρ N) :=
  rfl

variable {E}

/-- **The crystal of a direct image restricts to that of the module.** -/
theorem nonempty_levelCrystal_iso (hE : ∀ Y, (E Y).IsEquivalence)
    (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
      (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
        ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
    (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
      Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
        ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
          (SSet.hoFunctor.map (Prestack.underlyingPullback
            ((Prestack.schemeDeRham k).map f.hom))).toFunctor))
    (hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)) (N : ℕ) :
    Nonempty (levelCrystal ρ P E N ≅ (nextLevel hP N ⋙ levelCrystal ρ P E (N + 1)) ⋙
      crystalPullback (windowInclusion ρ N)) := by
  have := ρ.isClosedImmersion_ambientInclusion N k
  have := hE (ambientSmooth ρ N)
  have := hloc (ambientSmooth ρ (N + 1))
  obtain ⟨i⟩ := hpull (Y := ambientSmooth ρ (N + 1)) (Z := ambientSmooth ρ N)
    ⟨ρ.ambientInclusion N k⟩
  rw [crystalPullback_windowInclusion]
  exact nonempty_iso_comp (nonempty_closedCrystal_iso (X := (ambientSmooth ρ N).obj)
    (Y := (ambientSmooth ρ (N + 1)).obj) (ρ.ambientInclusion N k)
    (c := levelDegree ρ (N + 1) - levelDegree ρ N) (n := levelDegree ρ N)
    (m := levelDegree ρ (N + 1)) (by ring) (sub_eq_of_dimensionPairLocus_ambientInclusion ρ N)
    ((qcQuasiIso _).inverseImage (fromKFlat _)) i (eqToIso (ιOfLE_comp_ι _ _ _ _)))

/-- **The crystal of a direct image vanishes off the ambient of the level below.** -/
theorem zeroOver_levelCrystal (hE : ∀ Y, IsCrystalComparison Y (E Y))
    (hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)) (N : ℕ)
    (M : (ρ.IsSatakeModule P N).FullSubcategory) :
    ZeroOver (offWindow ρ N) ((levelCrystal ρ P E (N + 1)).obj ((nextLevel hP N).obj M)) := by
  have := ρ.isClosedImmersion_ambientInclusion N k
  rw [levelCrystal_eq]
  intro y hy n
  exact ((hE (ambientSmooth ρ (N + 1))).vanishesOn_single (Iso.refl _)
    (isZeroOn_compl_range (ρ.ambientInclusion N k) M.obj)).homologyVanishes
      (range_subset_of_mem_avoiding (ρ.ambientInclusion N k) hy) n

end SatakeTheory.OneLabel
