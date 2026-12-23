/-
The tests of the algorithm that recognises Haken manifolds.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.CandidateCase
import Canon.Manifold3.TopologicalHaken.Proofs.CandidateDecide
import Canon.Manifold3.TopologicalHaken.Proofs.CandidateExists
import Canon.Manifold3.TopologicalHaken.Proofs.CohomologyTest

/-!
# Recognition from a candidate

A compressible side of a candidate has a disc in its tower, so the class test and the candidate
test recognise the closed Haken manifolds as soon as every Haken input without classes has a
candidate with an injective surface.

## Main results

* `NormalSurfaces.Haken.hasClosedRecognition_of`.
* `NormalSurfaces.Haken.exists_algorithm_isPi1Haken_of_summands`.
-/

open Set Topology Metric Manifold3 NormalSurface TetrahedralGluing FlagSurface

namespace NormalSurfaces.Haken

/-- **The tests recognise closed Haken manifolds**, from an injective candidate of every Haken
input whose cocycles modulo some number are exact. -/
theorem hasClosedRecognition_of
    (hcand : ∀ {d : ℕ × List (List ℕ)} (g : TetrahedralGluing (Fin (tetraList d).length)),
      IsTriangulatedClosedManifold d → g.numberList = listedGluing d → IsHakenInput g →
      ∀ p, 2 ≤ p → hasExactCocyclesList g.numberList p = true → IsPi1Haken g.space →
      ∃ y, IsFlatCoordinates g y ∧ coordinateList y ∈ candidateList g.numberList ∧
        g.IsConnectedCoordinates y ∧ g.IsCoorientable y ∧ ¬ g.HasEulerCharacteristic y 2 ∧
          ∃ S, g.HasPieceCoordinates S y ∧ Manifold3.IsPi1Injective S) :
    HasClosedRecognition classTest hakenCandidateTest where
  computable_classTest := computable₂_classTest
  computable_candidateTest := computable_hakenCandidateTest
  isPi1Haken_of_class _ hin _ hs := isPi1Haken_of_classTest hin hs
  exists_modulus _ hin hs := exists_modulus_of_classTest hin hs
  isPi1Haken_of_candidate g hd hg hin p hp hex _ hl ht :=
    isPi1Haken_of_hakenCandidateTest hd hg hin hp hex
      (fun _ _ _ h hconn hSi hsph _ _ hd₁ _ f _ hinj => Or.inl
        (exists_listDiscTest_of_candidateCut hd hg hin h hconn hSi hsph hd₁ f hinj)) hl ht
  exists_candidate g hd hg hin _ hp hex hH := by
    obtain ⟨y, hy, hl, hcon, hco, hne, S, hS, hinj⟩ := hcand g hd hg hin _ hp hex hH
    exact ⟨_, hl, hakenCandidateTest_of_isPi1Injective hd hg hin hp hex hy
      ((isGenusList_iff ((g.solvesAll_matchingEquations_iff y).2 hy.matching)).2 ⟨hcon, hco, hne⟩)
      hS hinj⟩

/-- **The algorithm that recognises Haken manifolds**, from the property of namings of least
defect of connected least developing coordinates. -/
theorem exists_algorithm_isPi1Haken_of_summands
    (hA2 : ∀ {n : ℕ} {g : TetrahedralGluing (Fin n)} [PathConnectedSpace g.space],
      IsHakenInput g → ∀ (x₀ : g.space) (x : Fin n × Fin 10 → ℕ)
      (hx : IsLeastDeveloping g (faceTranslation x₀) x), g.IsConnectedCoordinates x →
      (∀ k : FundamentalGroup g.space x₀, k * k = 1 → k = 1) →
      (∀ c : Fin n → Fin 4 → Fin 4 → ℤ, IsEdgeCocycle g c → IsExactCocycle g c) →
      ∀ (N : Naming g hx.matching) (z : Fin n × Fin 10 → ℕ), N.IsSummand z →
      (∀ (M : Naming g hx.matching) (w : Fin n × Fin 10 → ℕ), M.IsSummand w →
      Nat.card (CellFlag w) = Nat.card (CellFlag z) → N.defect ≤ M.defect) →
      (∀ q : CellFlag (liftCoordinates (FundamentalGroup g.space x₀) x) × ℕ,
      (N.lift (isEdgePlaced_faceTranslation x₀).mul_partner).IsTrace q.1 q.2 →
      ¬flagSetoid (endPerm (liftCoordinates (FundamentalGroup g.space x₀) x))
      (sidePerm (liftCoordinates (FundamentalGroup g.space x₀) x))
      ((liftGluing g (faceTranslation x₀) (isEdgePlaced_faceTranslation x₀).mul_partner
      ).sheetPerm (lift_matching (isEdgePlaced_faceTranslation x₀).mul_partner hx.matching))
      ((N.lift (isEdgePlaced_faceTranslation x₀).mul_partner).twin q).1 q.1) ∧
      ∀ q : CellFlag (liftCoordinates (FundamentalGroup g.space x₀) x) × ℕ,
      (N.lift (isEdgePlaced_faceTranslation x₀).mul_partner).IsTrace q.1 q.2 →
      {r | (N.lift (isEdgePlaced_faceTranslation x₀).mul_partner).traceSetoid q r}.Infinite) :
    ∃ f : ℕ × List (List ℕ) →. Bool, Partrec f ∧
      ∀ c : ℕ × List (List ℕ), TopManifold.IsTopologicalManifold 3 (tetrahedraSpace c) →
        ConnectedSpace (tetrahedraSpace c) →
        Nonempty (TopManifold.Orientation 3 (tetrahedraSpace c)) →
        Manifold3.IsIrreducible (tetrahedraSpace c) →
        ∃ b : Bool, b ∈ f c ∧ (b = true ↔ IsPi1Haken (tetrahedraSpace c)) :=
  exists_algorithm_isPi1Haken_of <| hasClosedRecognition_of fun g hd hg hin _ hp hex hH => by
    have := hin.connected
    have := (TopManifold.isClosedManifold_iff_isTopologicalManifold.1
      hin.closed).1.locallyPathConnectedSpace
    have : PathConnectedSpace g.space := pathConnectedSpace_iff_connectedSpace.2 hin.connected
    exact exists_injective_candidate_of hd hg hin hH hp hex (hA2 hin)

end NormalSurfaces.Haken
