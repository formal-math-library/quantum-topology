import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Composition.Proofs.DetectedCrystals
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Maps.Proofs.WindowMaps
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SystemMaps

/-!
# Endomorphisms of crystals of the Satake category

Endomorphisms of the crystal of an object of the Satake category on chains of two bundles are seen
on framed chains, at the lattice between the bundles.  So they come from the object.

## Main result

* `SatakeTheory.OneLabel.surjective_satakeCrystal_map`
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsSatake HopfAlgebra
open ClassicalLanglands (pushforwardDModule)
open DerivedGeometry.ClassicalPrestack (restrictPointsι)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)

namespace SatakeTheory.OneLabel

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

/-- Composites of fully faithful functors are bijective on maps. -/
theorem bijective_map_of_eq {A B C D : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] {G : A ⥤ D} {I : A ⥤ B} {J : B ⥤ C} {K : C ⥤ D} [I.Full] [I.Faithful] [J.Full]
    [J.Faithful] (hK : K.IsEquivalence) (h : G = I ⋙ J ⋙ K) (a b : A) :
    Function.Bijective (G.map : (a ⟶ b) → _) :=
  h ▸ (Functor.FullyFaithful.ofFullyFaithful (I ⋙ J ⋙ K)).map_bijective a b

/-- All endomorphisms of the value of a system come from the system when they do from a member. -/
theorem LevelFunctors.surjective_onSystems_map {R : Type*} [CommRing R] {C : ℕ → Type*}
    [∀ n, Category* (C n)] [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
    [∀ n, (F n).Additive] [∀ n, (F n).Linear R] {P : ∀ n, ObjectProperty (C n)} {𝒟 : Type*}
    [Category* 𝒟] (E : LevelFunctors F P 𝒟) {A : (eventually R F P).FullSubcategory} {n : ℕ}
    (hA : start A ≤ n) (h : Function.Surjective ((E.functor n).map :
      ((⟨_, mem hA⟩ : (P n).FullSubcategory) ⟶ ⟨_, mem hA⟩) → _)) :
    Function.Surjective (E.onSystems.map : (A ⟶ A) → _) := fun g => by
  obtain ⟨f, hf⟩ := h ((E.compare A n hA).inv ≫ g ≫ (E.compare A n hA).hom)
  refine ⟨extend hA hA f.hom, (cancel_mono (E.compare A n hA).hom).1 ?_⟩
  exact (E.onSystems_map_extend hA hA f.hom).trans
    ((congrArg ((E.compare A n hA).hom ≫ ·) hf).trans ((E.compare A n hA).hom_inv_id_assoc _))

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
  (hLE : L.crystal = levelCrystal ρ P E)

omit [ConnectedSpace (PrimeSpectrum H)] in
include hE hLE in
/-- Maps of crystals of Satake modules are those of the modules. -/
theorem bijective_crystal_map {n : ℕ} (M M' : (ρ.IsSatakeModule P n).FullSubcategory) :
    Function.Bijective ((L.crystal n).map : (M ⟶ M') → _) :=
  bijective_map_of_eq (hE (ambientSmooth ρ n)).isEquivalence
    ((congrFun hLE n).trans (levelCrystal_eq ρ P E n)) M M'

include hH hE hLE

/-- Endomorphisms of crystals of the Satake category are seen on framed chains. -/
theorem bijective_framedToLoops_map {A : ρ.SatakeCategory P}
    {K : Crystals (loopPrestack k H (Fin 2))} (κ : K ≅ (satakeCrystal L).obj A) :
    Function.Bijective ((crystalPullback (framedToLoops k H 1)).map : (K ⟶ K) → _) := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨𝒩, h₁, h₂, h₃⟩ := exists_framedClass hH hE hLE A
  have h := h₃ _ ⟨(crystalPullback (framedToLoops k H 1)).mapIso κ⟩
  exact bijective_hoPullback_framedToLoops h₁ h₂ h.2 h.1

/-- **Endomorphisms of crystals of the Satake category** come from the objects. -/
theorem surjective_satakeCrystal_map (A : ρ.SatakeCategory P) :
    Function.Surjective ((satakeCrystal L).map : (A ⟶ A) → _) := by
  let n := LevelFunctors.start A
  let M : (ρ.IsSatakeModule P n).FullSubcategory := ⟨_, LevelFunctors.mem (le_refl n)⟩
  let S := L.spread (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 n
  obtain ⟨e⟩ := L.nonempty_spread_framedLines_iso n
  rw [crystalPullback_comp] at e
  have hU₁ := bijective_framedToLoops_map hH hE hLE
    ((L.levelFunctors _ 0 1).compare A n le_rfl).symm
  have hU₂ := isLocusCover_lines.bijective_crystalPullback_map (zeroOver_crystalPullback
    (F := framedToLoops k H 1) (fun _ hx => hx) (mem_zeroCrystals_iff.1 (S.property M)))
    ((crystalPullback (framedToLoops k H 1)).obj (S.functor.obj M))
  have hR₂ := (isLocusCover_framedLinePoint hH P).bijective_crystalPullback_map
    (zeroOver_crystal hE hLE M) ((L.crystal n).obj M)
  exact (L.levelFunctors _ 0 1).surjective_onSystems_map le_rfl (bijective_map_of_comp e
    (hU₂.comp hU₁) (hR₂.comp (bijective_crystal_map hE hLE M M))).2

end SatakeTheory.OneLabel

end
