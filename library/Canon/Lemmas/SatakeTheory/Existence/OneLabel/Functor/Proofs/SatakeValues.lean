import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.BaseValue
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.DeltaCrystal
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.WindowBounds
import Canon.Lemmas.SatakeTheory.Existence.Proofs.SingleCrystals

/-!
# The values of crystals of the Satake category at arcs

The crystals of the objects of the Satake category have no homology in positive degrees at the
points whose loop is an arc, and none in degree zero either when there are no maps from the delta
module.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main results

* `SatakeTheory.OneLabel.levelCrystal_mem_perverseCoconnective`: the crystals on the levels.
* `SatakeTheory.OneLabel.homologyVanishes_satakeCrystal`: positive degrees.
* `SatakeTheory.OneLabel.homologyVanishes_satakeCrystal_zero`: degree zero.
-/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement DerivedGeometry LanglandsTheory
open ClassicalLanglands (pushforwardDModule)
open DerivedGeometry.Prestack (valueTuple)
open LanglandsTheory.CrystalPoint (dgPoint schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)

namespace SatakeTheory.OneLabel

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : HopfAlgebra.BorelTorus k H X)
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (Prestack.QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}

/-- The crystals of Satake modules have no other maps. -/
theorem full_levelCrystal (hE : ∀ Y, (E Y).IsEquivalence) (N : ℕ) :
    (levelCrystal ρ P E N).Full := by
  have := hE (ambientSmooth ρ N)
  have : (DerivedCategory.singleFunctor (DModule (ambientSmooth ρ N).obj) (levelDegree ρ N) ⋙
    E (ambientSmooth ρ N)).Full := Functor.Full.comp _ _
  exact @Functor.Full.comp _ _ _ _ _ _ (ObjectProperty.ιOfLE (isSatakeModule_le ρ P N)) _
    inferInstance this

/-- **The crystals of Satake modules are coconnective.** -/
theorem levelCrystal_mem_perverseCoconnective (hE : ∀ Y, IsCrystalComparison Y (E Y)) (N : ℕ)
    (M : (ρ.IsSatakeModule P N).FullSubcategory) :
    ((levelCrystal ρ P E N).obj M).as.as ∈ perverseCoconnective (windowPoints ρ N) := by
  rw [levelCrystal_eq]
  exact mem_perverseCoconnective_of_chartsVanish ρ N fun n hn =>
    (hE (ambientSmooth ρ N)).chartsVanish_single (d := levelDegree ρ N) (Iso.refl _) hn.ne'

variable {ρ P} {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  (L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP)
  (hL : L.crystal = levelCrystal ρ P E) (hE : ∀ Y, IsCrystalComparison Y (E Y))
  {I : Type v} {T : ClassicalPrestack k}
  {ℓ : T.toBasedCategory ⥤ᵇ LoopChain.overAlgebras k H I} {i j : I} {z : CrystalPoint T}
  (hz : ofLevel ℓ ρ 0 i j z.pt)

include hL hE hz

/-- **The crystals of the Satake category** have no homology in positive degrees at the points whose
loop is an arc. -/
theorem homologyVanishes_satakeCrystal (A : ρ.SatakeCategory P) {n : ℤ} (hn : 0 < n) :
    ∀ a, ((valueTuple T.deRham ((L.toCrystals ℓ i j k).obj A).as.as (dgPoint z)).obj
      a).toDGModule.HomologyVanishes n :=
  L.homologyVanishes_toCrystals (N := LevelFunctors.start A) le_rfl
    (hL ▸ levelCrystal_mem_perverseCoconnective ρ P hE _ _) hz hn

/-- **The crystals of objects without maps from the delta module** have no homology in degree zero
at the points whose loop is an arc. -/
theorem homologyVanishes_satakeCrystal_zero (hG : IsReductive k H)
    [ConnectedSpace (PrimeSpectrum H)]
    (hE₀ : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, Nonempty ((E Y).obj
      ((DerivedCategory.singleFunctor _ 0).obj (DModule.structureSheaf Y.obj)) ≅
        SSet.hoObj (Prestack.structureSheaf (schemePrestack Y.obj).deRham)))
    {A B : ρ.SatakeCategory P} (hA : LanglandsSatake.IsDeltaAtBasePoint ρ P A)
    [Subsingleton (A ⟶ B)] :
    ∀ a, ((valueTuple T.deRham ((L.toCrystals ℓ i j k).obj B).as.as (dgPoint z)).obj
      a).toDGModule.HomologyVanishes 0 := by
  have (n : ℕ) := ρ.isClosedImmersion_ambientInclusion n k
  have (n : ℕ) := LanglandsSatake.faithful_pushforwardDModule (ρ.ambientInclusion n k)
  have (n : ℕ) : (L.crystal n).Full :=
    hL ▸ full_levelCrystal ρ P (fun Y => (hE Y).isEquivalence) n
  obtain ⟨M, hM, ⟨e⟩, n, h, ⟨e'⟩⟩ := exists_iso_imageAt_structureModule ρ hG hA
  have : Subsingleton (Quiver.Hom (V := (eventually k (fun N => pushforwardDModule
    (ρ.ambientInclusion N k)) (ρ.IsSatakeModule P)).FullSubcategory) A B) := ‹Subsingleton (A ⟶ B)›
  exact L.homologyVanishes_toCrystals_zero hM (hL ▸ nonempty_levelCrystal_zero_iso hE₀ hM e) h e' hz

end SatakeTheory.OneLabel
