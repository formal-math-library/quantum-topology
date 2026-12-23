import Canon.Lemmas.MainEquivalence.Exchange.Proofs.FramedBounds
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.SatakeProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SystemMaps

/-!
# Members of crystals on chains of two bundles

The crystal of an object of the Satake category on chains of two bundles vanishes off every level
from which the object is stable, and at this level it is, on the affine Grassmannian, the crystal of
the member of the object.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_pairCrystal_iso`,
  `SatakeTheory.MainEquivalence.zeroOver_pairCrystal`
* `SatakeTheory.MainEquivalence.withCohomology_satakeModule`
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsSatake HopfAlgebra
open ClassicalLanglands (pushforwardDModule)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open SatakeTheory.OneLabel

namespace SatakeTheory.MainEquivalence

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X}
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  {V : ρ.SatakeCategory P} {N : ℕ} (hV : StableSystem.start V.obj ≤ N)
  (hS : ∀ m, N ≤ m → ρ.IsSatakeModule P m (StableSystem.obj V.obj m))

include hV hS in
/-- The crystal of an object of the Satake category vanishes off a level from which it is stable. -/
theorem zeroOver_pairCrystal : ZeroOver (offLevel ρ N) ((pairCrystal L).obj V) := by
  obtain ⟨κ⟩ := (L.levelFunctors (BasedFunctor.id
    (loopPrestack k H (Fin 2)).toBasedCategory) 0 1).nonempty_functor_obj_iso hV hS
  exact (mem_zeroCrystals_iff.1 ((L.spread (BasedFunctor.id
    (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 N).property ⟨_, hS N le_rfl⟩)).of_iso κ

variable
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (Prestack.QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hLE : L.crystal = levelCrystal ρ P E)

include hLE

include hV in
/-- **The crystal of an object of the Satake category at a level** is that of its member. -/
theorem nonempty_pairCrystal_iso :
    Nonempty ((hoPullback (framedLevelι ρ N)).obj ((hoPullback (framedToLoops k H 1)).obj
      ((pairCrystal L).obj V)) ≅ (hoPullback (framedLinePoint ρ N).functor).obj
        ((E (ambientSmooth ρ N)).obj ((DerivedCategory.singleFunctor _ (levelDegree ρ N)).obj
          (satakeModule ⟨_, hS N le_rfl⟩)))) := by
  obtain ⟨κ⟩ := (L.levelFunctors (BasedFunctor.id
    (loopPrestack k H (Fin 2)).toBasedCategory) 0 1).nonempty_functor_obj_iso hV hS
  obtain ⟨j⟩ := nonempty_obj_iso (L.nonempty_spread_framedLines_iso N) κ.symm
  rw [crystalPullback_comp, crystal_obj_eq hLE] at j
  exact ⟨j⟩

/-- The complexes of Satake modules have supported cohomology. -/
theorem withCohomology_satakeModule (hE : ∀ Y, IsCrystalComparison Y (E Y))
    (M : (ρ.IsSatakeModule P N).FullSubcategory) :
    withCohomology (dModulesOff (ambientSmooth ρ N) (latticeLocus ρ N N).compl)
      ((DerivedCategory.singleFunctor _ (levelDegree ρ N)).obj (satakeModule M)) := by
  have h := zeroOver_crystal hE hLE M
  rw [crystal_obj_eq hLE M] at h
  exact ((hE _).withCohomology_dModulesOff_iff (Iso.refl _)).2 (mem_zeroCrystals_iff.2 h)

end SatakeTheory.MainEquivalence

end
