import Canon.Lemmas.LanglandsSatake.Level.Spreading
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.InvariantCrystals
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.LatticeModules

/-!
# The crystals of Satake modules of all levels

The crystals of Satake modules on the lattice ambients are invariant under jets, and those of one
level restrict to those of the level below.  So Satake modules give crystals on every prestack with
loops (`LatticeCrystals.toCrystals`).

## Main results

* `SatakeTheory.OneLabel.exists_latticeCrystals`: the crystals of Satake modules of all levels.
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry LanglandsStatement DerivedGeometry
open ClassicalLanglands (pushforwardDModule)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)

namespace SatakeTheory.OneLabel

/-- Values of a composite lie in the image of a property of the values of its first factor. -/
theorem prop_map_of_eq {A C D : Type*} [Category* A] [Category* C] [Category* D]
    (Q : ObjectProperty C) {G : A ⥤ C} {F : C ⥤ D} {L : A ⥤ D} (hL : L = G ⋙ F) {x : A}
    (h : Q (G.obj x)) : Q.map F (L.obj x) :=
  hL ▸ Q.prop_map_obj F h

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X}

variable (hG : HopfAlgebra.IsReductive k H) [ConnectedSpace (PrimeSpectrum H)]
  (hdec : ρ.IsSumOfIntersectionCohomologyAtLevels P)
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (Prestack.QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (Prestack.underlyingPullback
          ((Prestack.schemeDeRham k).map f.hom))).toFunctor))

include hE hloc hpull hG in
/-- Compatible functors on the Satake modules of all levels whose values are invariant. -/
theorem exists_latticeCrystals_eq
    (hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M))
    (C : ∀ N, (ρ.IsSatakeModule P N).FullSubcategory ⥤ Crystals (windowPoints ρ N))
    (hC : ∀ N, Nonempty (C N ≅
      (nextLevel hP N ⋙ C (N + 1)) ⋙ crystalPullback (windowInclusion ρ N)))
    (hz : ∀ N (M : (ρ.IsSatakeModule P N).FullSubcategory),
      ZeroOver (offWindow ρ N) ((C (N + 1)).obj ((nextLevel hP N).obj M)))
    (hK : ∀ N M, invariantCrystals ρ N E (levelDegree ρ N) ((C N).obj M)) :
    ∃ L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
      (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP, L.crystal = C := by
  have := hG.1
  have := HopfAlgebra.isDomain_of_connectedSpace k H
  exact ⟨{
    crystal := C
    iso N := (hC N).some
    zeroOver := hz
    invariant N := invariantCrystals ρ N E (levelDegree ρ N)
    isClosedUnderIsomorphisms _ := inferInstance
    invariant_obj := hK
    isEquivalenceOnto N _ hm := isEquivalenceOnto_windowAtlas ρ N _ hE hloc hpull hm }, rfl⟩

include hG hdec in
/-- The crystals of Satake modules are invariant under jets. -/
theorem invariantCrystals_levelCrystal (N : ℕ) (M : (ρ.IsSatakeModule P N).FullSubcategory) :
    invariantCrystals ρ N E (levelDegree ρ N) ((levelCrystal ρ P E N).obj M) := by
  have e : invariantCrystals ρ N E = invariantCrystals ρ N E := rfl
  conv_rhs at e => delta invariantCrystals
  exact (congrFun (congrFun e (levelDegree ρ N)) _).mpr (prop_map_of_eq _
    (levelCrystal_eq ρ P E N) (invariantModules_of_isSatakeModule hG P ρ hdec M.property))

include hdec hE hloc hpull in
/-- **The crystals of Satake modules of all levels.** -/
theorem exists_latticeCrystals :
    ∃ L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
      (F := fun N => pushforwardDModule (ρ.ambientInclusion N k))
      fun _ _ => LanglandsSatake.isSatakeModule_pushforward ρ hG,
        L.crystal = levelCrystal ρ P E :=
  exists_latticeCrystals_eq hG hE hloc hpull _ _
    (nonempty_levelCrystal_iso ρ P (fun Y => (hE Y).isEquivalence) hloc hpull _)
    (zeroOver_levelCrystal ρ P hE _) (invariantCrystals_levelCrystal hG hdec)

end SatakeTheory.OneLabel
