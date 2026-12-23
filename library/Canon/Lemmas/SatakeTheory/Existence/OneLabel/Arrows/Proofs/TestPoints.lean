import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.LeafValues
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.TestFaces
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.PulledEvaluation
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.ReadPoints

/-!
# Points of the local Hecke spaces from test chains

Test chains, read over the operations between placed steps and with their canonical roots, are
points of the local Hecke spaces over all these operations.

## Main definitions and results

* `SatakeTheory.testChainPoints`: the points, with `SatakeTheory.isFace_testChainPoints`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra InfinityCat LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory LanglandsTheory.Hecke
open LanglandsTheory.UnitAssociative (spaceOperations spaceAlgebras)
open SatakeTheory.OneLabel
open SatakeTheory.PlacedSteps (toOperad along)

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) (n : ℕ)

/-- **The points of the local Hecke spaces** over all operations between placed steps. -/
def testChainPoints : PlacedPoints (toOperad.{u + 1} (n + 1)) (spaceOperations k H X)
    (spaceAlgebras k H X) (Prestack.dgPoints.algebra (testChains hH 𝒜 F n).deRham) :=
  .ofReading (isPullback_localChains k H X) (Z := testChains hH 𝒜 F n)
    (readTestChains hH 𝒜 F n ⋙ spinorRoot hH 𝒜 F) rfl rfl

variable {n} {m : ℕ} (c : Fin (m + 2) ↪o Fin (n + 2))

/-- Faces are read with the roots over the operations between the places. -/
theorem testFace_readTestRoots : (testFace hH 𝒜 F c).toFunctor.prod (𝟭 _) ⋙
    readTestChains hH 𝒜 F m ⋙ spinorRoot hH 𝒜 F = (𝟭 _).prod (PlacedSteps.alongOperation c) ⋙
      readTestChains hH 𝒜 F n ⋙ spinorRoot hH 𝒜 F :=
  congrArg (fun T : (testChains hH 𝒜 F n).obj × PlacedSteps.PlacedOperation.{u + 1} (m + 1) ⥤ _ =>
    T ⋙ spinorRoot hH 𝒜 F) (testFace_readTestChains hH 𝒜 F c)

/-- **The points from faces** are the points over the operations between the places. -/
theorem isFace_testChainPoints :
    PlacedPoints.IsFace (along c) (testChainPoints hH 𝒜 F n) (testChainPoints hH 𝒜 F m)
      (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (testFace hH 𝒜 F c))) where
  base := Prestack.dgPointsMap_algebra _
  points := PlacedPoints.ofReading_comp (isPullback_localChains k H X)
    (PlacedSteps.alongOperation c) (testFace hH 𝒜 F c)
    (Θ := readTestChains hH 𝒜 F n ⋙ spinorRoot hH 𝒜 F)
    (Θ' := readTestChains hH 𝒜 F m ⋙ spinorRoot hH 𝒜 F) rfl rfl rfl rfl rfl
    (testFace_readTestRoots hH 𝒜 F c)

end SatakeTheory

end
