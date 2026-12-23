import Canon.Lemmas.MainEquivalence.Exchange.Proofs.LatticeWindow
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Composition.Proofs.DetectedCrystals

/-!
# Maps of crystals on chains of two bundles

Maps from a crystal of the Satake category to a crystal whose values are bounded by zero are seen on
the affine Grassmannian.

## Main results

* `SatakeTheory.MainEquivalence.bijective_pairCrystal_map`
-/

noncomputable section

universe w u

open CategoryTheory DerivedGeometry LanglandsStatement LanglandsSatake HopfAlgebra
open ClassicalLanglands (pushforwardDModule)
open DerivedCategory (singleFunctor)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open SatakeTheory.OneLabel

namespace SatakeTheory.MainEquivalence

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  preadditiveCrystals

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
  (hLE : L.crystal = levelCrystal ρ P E) (hρ : IsSelfDual ρ)

include hH hE hLE hρ in
/-- **Maps to crystals with the bound zero** are seen on the affine Grassmannian. -/
theorem bijective_pairCrystal_map (V : ρ.SatakeCategory P) {A : PairCrystals k H}
    (hA : HasFramedBound 0 A) : Function.Bijective
      ((hoPullback (framedToLoops k H 1)).map : ((pairCrystal L).obj V ⟶ A) → _) := by
  have : Algebra.Smooth k H := hH.1
  let n := LevelFunctors.start V
  let M : (ρ.IsSatakeModule P n).FullSubcategory := ⟨_, LevelFunctors.mem (le_refl n)⟩
  let K := (singleFunctor _ (levelDegree ρ n)).obj (satakeModule M)
  have W := isCrystalWindow_framedLines hH hE hρ P n
  obtain ⟨j⟩ := L.nonempty_framedLines_iso (R := k) (A := V) (le_refl n)
  rw [crystalPullback_comp] at j
  have hb := mem_perverseCoconnective_iff_hasChartBound (framedChains k H 1)
  refine bijective_hoPullback_framedToLoops
    (fun J N N' hN ⟨c, ⟨hc⟩⟩ => (hb _).2 (hasChartBound_of_isColimit (fun j => (hb _).1 (hN j)) hc))
    (fun N N' hN h => (hb _).2 (((hb _).1 hN).of_isSuspension h))
    (W.mem_leftOrthogonal ((neg_one_mul _).trans (neg_neg 1))
      (zeroOver_crystalPullback (fun _ hx => hx) (mem_zeroCrystals_iff.1
        (L.supportedAt_toCrystals_of_start_le _ 0 1 (le_refl n)))) (K := K)
      (((hE _).withCohomology_dModulesOff_iff (Iso.refl _)).2 (mem_zeroCrystals_iff.2
        ((congrArg (ZeroOver _) (crystal_obj_eq hLE M)).mp (zeroOver_crystal hE hLE M))))
      (j ≪≫ eqToIso (congrArg (crystalPullback _).obj (crystal_obj_eq hLE M)))) ((hb _).2 hA)

end SatakeTheory.MainEquivalence

end
