import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.FramedPairs
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.UniversalProducts
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.CrystalWindow

/-!
# Bounds of crystals on chains of two bundles

Crystals on chains of two bundles are pulled back to the chains with a frame of the first bundle,
which are the points of the affine Grassmannian, and their values are bounded there.

## Main definitions

* `SatakeTheory.MainEquivalence.PairCrystals`: crystals on chains of two bundles.
* `SatakeTheory.MainEquivalence.pairCrystal`: those of the Satake category.
* `SatakeTheory.MainEquivalence.HasFramedBound`: bounds on the affine Grassmannian.
* `SatakeTheory.MainEquivalence.offLevel`: the chains without loops of a given level.
* `SatakeTheory.MainEquivalence.exchange`: the exchange of the two bundles.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsStatement LanglandsSatake HopfAlgebra
open ClassicalLanglands (pushforwardDModule)
open DerivedGeometry.ClassicalPrestack (dmodPullback restrictPointsι)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsTheory.Kashiwara (avoiding)
open SatakeTheory.OneLabel

namespace SatakeTheory.MainEquivalence

variable (k H : Type u) [CommRing H]

/-- The exchange of the two bundles of a chain. -/
abbrev exchange [CommRing k] [HopfAlgebra k H] :
    (loopPrestack k H (Fin 2)).toBasedCategory ⥤ᵇ (loopPrestack k H (Fin 2)).toBasedCategory :=
  LoopChain.restrict ![1, 0]

/-- The crystals on chains of two bundles, as a triangulated category. -/
abbrev PairCrystals [Field k] [CharZero k] [HopfAlgebra k H] : Type (u + 1) :=
  StableHomotopy (isStableCategory_qcoh (loopPrestack k H (Fin 2)).deRham)

variable {k H} [Field k] [HopfAlgebra k H]

/-- The values of a crystal at the smooth quasi-finite charts of dimension `d` of the affine
Grassmannian have no homology in degrees above `s - d`. -/
def HasFramedBound [IsAlgClosed k] [CharZero k] (s : ℤ) (A : PairCrystals k H) : Prop :=
  HasChartBound (framedChains k H 1) s ((dmodPullback (framedToLoops k H 1)).app _ A.as.as)

section Levels

variable (ρ : MatrixRealisation k H) (N : ℕ)

/-- The chains of two bundles whose loop is nowhere of level `N`. -/
abbrev offLevel : Set (loopPrestack k H (Fin 2)).obj :=
  avoiding _ {Q | ofLevel (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) ρ N 0 1 Q}

/-- The points of level `N` of the affine Grassmannian among all. -/
abbrev framedLevelι :
    (framedLines ρ N).toBasedCategory ⥤ᵇ (framedChains k H 1).toBasedCategory :=
  restrictPointsι (framedChains k H 1) (lineLevel ρ N) lineLevel_of_hom

end Levels

/-- The crystals of the Satake category on chains of two bundles. -/
abbrev pairCrystal [IsAlgClosed k] [CharZero k] {ρ : MatrixRealisation k H} {X : Type u}
    [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
    {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
    (L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
      (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP) :
    ρ.SatakeCategory P ⥤ PairCrystals k H :=
  satakeCrystal L

end SatakeTheory.MainEquivalence

end
