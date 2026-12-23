/-
The test of one candidate of a closed input, decided on lists.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.CandidateSides
import Canon.Manifold3.TopologicalHaken.Proofs.CandidateTest
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.ListDisc
import Canon.Other.Proofs.Lemmas.Manifold.IncompressibleTransport

/-!
# The candidate test of a closed input

A candidate is tested by the surface test and the search for odd discs in the towers of its sides.
An injective surface of a candidate passes; a candidate that passes gives a witness as soon as
every side with compressible boundary has a disc in its tower.

## Main definitions and results

* `NormalSurfaces.Haken.hakenCandidateTest`, with `computable_hakenCandidateTest`.
* `NormalSurfaces.Haken.hakenCandidateTest_of_isPi1Injective`: injective surfaces pass.
* `NormalSurfaces.Haken.isPi1Haken_of_hakenCandidateTest`: what passes is a witness, from the
  disc in the tower of a compressible side.
-/

open Set Topology Metric Manifold3 NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken

/-- The test of one candidate of a closed input. -/
def hakenCandidateTest : ℕ × List (List ℕ) → List ℕ → Bool :=
  candidateTest candidateSides listDiscTest

/-- The test of one candidate is computable. -/
theorem computable_hakenCandidateTest : Computable₂ hakenCandidateTest :=
  computable_candidateTest computable_candidateSides primrec_listDiscTest.to_comp

variable {d : ℕ × List (List ℕ)} {g : TetrahedralGluing (Fin (tetraList d).length)}
  {y : Fin (tetraList d).length × Fin 10 → ℕ}

/-- The interior of a closed space is everything. -/
theorem manifoldInterior_eq_univ_of_isHakenInput (hin : IsHakenInput g) :
    Canon.manifoldInterior 3 g.space = univ :=
  Canon.manifoldBoundary_eq_empty_iff.1 (by
    rw [← (TopManifold.isClosedManifold_iff_isTopologicalManifold.1
      hin.closed).1.boundary_eq_other, hin.closed.boundary_eq_empty])

/-- The space of a closed input is orientable. -/
theorem isOrientableManifold_of_isHakenInput (hin : IsHakenInput g) :
    Canon.IsOrientableManifold 3 g.space := by
  obtain ⟨o⟩ := hin.orientable
  exact isOrientableManifold_of_orientation
    (TopManifold.isClosedManifold_iff_isTopologicalManifold.1 hin.closed).1 o

/-- Injectivity passes from one surface with given coordinates to every other. -/
theorem isPi1Injective_of_hasPieceCoordinates {τ : Type} {g : TetrahedralGluing τ}
    {S S' : Set g.space} {x : τ × Fin 10 → ℕ} (h : g.HasPieceCoordinates S x)
    (h' : g.HasPieceCoordinates S' x) (hS : Manifold3.IsPi1Injective S) :
    Manifold3.IsPi1Injective S' := by
  obtain ⟨H, -, -, himg, -⟩ := h.isNormallyIsotopic h'
  exact himg ▸ Canon.IsPi1Injective.image hS (H 1)

/-- **A candidate with an injective surface passes.** -/
theorem hakenCandidateTest_of_isPi1Injective (hd : IsTriangulatedClosedManifold d)
    (hg : g.numberList = listedGluing d) (hin : IsHakenInput g) {p : ℕ} (hp : 2 ≤ p)
    (hex : hasExactCocyclesList g.numberList p = true) (hy : IsFlatCoordinates g y)
    (htest : isGenusList g.numberList (coordinateList y) = true) {S : Set g.space}
    (hS : g.HasPieceCoordinates S y) (hinj : Manifold3.IsPi1Injective S) :
    hakenCandidateTest d (coordinateList y) = true := by
  obtain ⟨C, A, B, hC, h, hconn, -, -, -, hSi, hall, -, -⟩ :=
    exists_candidateCut hd hg hin hp hex hy htest
  have := g.t2Space_space
  have : Nonempty C.surface := hconn.nonempty.to_subtype
  have hCinj : Manifold3.IsPi1Injective C.surface :=
    isPi1Injective_of_hasPieceCoordinates hS
      (hC.symm ▸ Retriangulate.hasPieceCoordinates_flatSurface hy) hinj
  have hor := isOrientableManifold_of_isHakenInput hin
  have hMi := manifoldInterior_eq_univ_of_isHakenInput hin
  have key : ∀ (C' : Canon.TwoSidedCut g.space) (A' B' : Set g.space), HasBandSides C' A' B' →
      Canon.manifoldInterior 2 C'.surface = univ → Nonempty C'.surface →
      Manifold3.IsPi1Injective C'.surface → ∀ d', IsTetrahedronList d' →
      ∀ e : tetrahedraSpace d' ≃ₜ A', isPassingSide listDiscTest d' = true := by
    intro C' A' B' h' hSi' hne hinj' d' hd' e
    obtain ⟨horA, hb⟩ := h'.isOrientableManifold_left hor hMi hSi'
    refine isPassingSide_listDiscTest hd' (horA.of_homeomorph e.symm) ?_
    rw [← Canon.image_manifoldBoundary e.symm, hb]
    exact Canon.IsPi1Injective.image (h'.isPi1Injective_end hinj') e.symm
  refine candidateTest_iff.2 ⟨hg ▸ htest, fun d' hd' => ?_⟩
  obtain ⟨htl, he⟩ := hall d' hd'
  rcases he with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact key C A B h hSi inferInstance hCinj d' htl e
  · exact key (reverseCut C) B A h.reverse hSi ‹Nonempty C.surface› hCinj d' htl e

/-- **A candidate that passes makes the manifold Haken**, when every side with compressible
boundary has a disc in its tower. -/
theorem isPi1Haken_of_hakenCandidateTest (hd : IsTriangulatedClosedManifold d)
    (hg : g.numberList = listedGluing d) (hin : IsHakenInput g) {p : ℕ} (hp : 2 ≤ p)
    (hex : hasExactCocyclesList g.numberList p = true)
    (hcase : ∀ (C : Canon.TwoSidedCut g.space) (A B : Set g.space), HasBandSides C A B →
      IsConnected C.surface → Canon.manifoldInterior 2 C.surface = univ →
      ¬ Nonempty (C.surface ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
      ∀ d₁ d₂, IsTetrahedronList d₁ → IsTetrahedronList d₂ →
      ∀ (_ : tetrahedraSpace d₁ ≃ₜ A) (_ : tetrahedraSpace d₂ ≃ₜ B),
        ¬ Canon.IsPi1Injective ((Subtype.val : A → g.space) ⁻¹' (C.collar '' (univ ×ˢ {1}))) →
          (∃ Y ∈ towerList d₁, listDiscTest Y = true) ∨ ∃ Y ∈ towerList d₂, listDiscTest Y = true)
    {l : List ℕ} (hl : l ∈ candidateList g.numberList) (ht : hakenCandidateTest d l = true) :
    IsPi1Haken g.space := by
  obtain ⟨y, rfl, hsol, hcomp, ho, -⟩ := exists_of_mem_candidateList hl
  obtain ⟨htest, hsides⟩ := candidateTest_iff.1 ht
  have hy : IsFlatCoordinates g y := ⟨(g.solvesAll_matchingEquations_iff y).1 hsol, hcomp,
    fun t k hk => apply_eq_zero_of_octagonCount ho t k hk⟩
  obtain ⟨C, A, B, -, h, hconn, hprop, htwo, hsph, hSi, hall, ⟨d₁, hd₁, ⟨e₁⟩⟩,
    ⟨d₂, hd₂, ⟨e₂⟩⟩⟩ := exists_candidateCut hd hg hin hp hex hy (hg.symm ▸ htest)
  have := g.t2Space_space
  have hM := (TopManifold.isClosedManifold_iff_isTopologicalManifold.1 hin.closed).1
  refine ⟨hin.closed.1, hin.connected, hM, hin.orientable, hin.irreducible, C.surface,
    isWitness_of_injective hin.closed.boundary_eq_empty hconn hprop htwo hsph ?_⟩
  by_contra hninj
  have hno : ∀ d' ∈ candidateSides d (coordinateList y),
      ¬ ∃ Y ∈ towerList d', listDiscTest Y = true := fun d' hd' ⟨Y, hY, hY'⟩ => by
    simpa [hY'] using isPassingSide_iff.1 (hsides d' hd') Y hY
  rcases exists_not_isPi1Injective_end hM hprop htwo hninj h.isClosed_left h.isClosed_right
    h.disjoint zero_lt_one h.union_eq h.collar_mem_left h.collar_mem_right with hA | hB
  · rcases hcase C A B h hconn hSi hsph d₁ d₂ (hall d₁ hd₁).1 (hall d₂ hd₂).1 e₁ e₂ hA with
      h' | h'
    exacts [hno d₁ hd₁ h', hno d₂ hd₂ h']
  · have hB' : ¬ Canon.IsPi1Injective ((Subtype.val : B → g.space) ⁻¹'
        ((reverseCut C).collar '' (univ ×ˢ {1}))) := by
      rwa [image_reverseCut, neg_singleton]
    rcases hcase (reverseCut C) B A h.reverse hconn hSi hsph d₂ d₁ (hall d₂ hd₂).1
      (hall d₁ hd₁).1 e₂ e₁ hB' with h' | h'
    exacts [hno d₂ hd₂ h', hno d₁ hd₁ h']

end NormalSurfaces.Haken
