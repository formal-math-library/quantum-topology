/-
Matchings of the interchanged diagrams match pointed diagrams for coordinate systems.
-/
import Canon.HeegaardFloer.Invariance.Proofs.NeckSigns
import Canon.Lemmas.FloerApplications.Signs.Dual.Proofs.TurnedCoordinates
import Canon.Lemmas.FloerTheory.Invariance.Dual.Proofs.LowerMoves
import Canon.Lemmas.FloerTheory.Invariance.MatchingCore
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateMatching.Proofs.LevelOrbits

/-!
# Matchings of interchanged diagrams

For coordinate systems of orientations the counts of a pointed diagram are the transposed counts of
the diagram with the two families interchanged, up to signs.  The transpose of a matching gives
isomorphic homology.  So diagrams are matched for coordinate systems when the interchanged diagrams
have a matching.

## Main results

* `RefinedNotions.SignedNaturality.nonempty_levelHomology_equiv_swap`: the transposed counts.
* `RefinedNotions.SignedNaturality.coordinateMatched_of_dualMatching`: the matching.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration FloerAnalysis.FlavourLevels
open FloerTheory FarFloer.Signs
open FloerAnalysis.Orientation (IsTamedPath exists_isSignSystem_insertion)
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D D' : PointedDiagram} {f : Flavour} {S : Set D.Generator} {S' : Set D'.Generator}

/-- **The transposed counts** of the interchanged diagram have the homology of the diagram, for
coordinate systems of the two. -/
theorem nonempty_levelHomology_equiv_swap {o : TamedOrientations D} (ho : IsCoordinateSystem o)
    {q : TamedOrientations (Duality.dual D)} (hq : IsCoordinateSystem q)
    {K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : IsTamedPath (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) K) (m : Fin D.k)
    (S : Set D.Generator) (L : Set ℤ) :
    Nonempty (levelHomology (tamedCount o m (revPath (d := D.d) K) S) L ≃ₗ[ℤ[X]]
      levelHomology (swap (tamedCount q m K (dualSet D S))) L) := by
  have : NeZero D.d := ⟨D.d_pos.ne'⟩
  obtain ⟨F, hF, hα, hβ⟩ := NeckSigns.exists_coordinateFramedTori (Duality.dual D)
  obtain ⟨sgn, hsys, hins⟩ := exists_isSignSystem_insertion D.d
  have hr := isCoordinateSystem_orientationOfSigns hsys hins hF hα hβ
  obtain ⟨μ, hμ⟩ := exists_hasSignRatio_turnedOrientation D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses D.contMDiff_lower D.contMDiff_upper hsys hins ho hF hα hβ
  obtain ⟨ν, hν⟩ := IsCoordinateSystem.exists_hasSignRatio (P := Duality.dual D) hr hq
  obtain ⟨⟨e₁⟩, -⟩ := nonempty_levelHomology_equiv_of_hasSignRatio hμ m (revPath (d := D.d) K) S L
  obtain ⟨⟨e₂⟩, -⟩ := nonempty_turnedHomology_equiv
    (fun q _ hJ => exists_signs_tamedCount_turnedTamed hF q hJ) _ hK m S L
  obtain ⟨-, ⟨e₃⟩⟩ := nonempty_levelHomology_equiv_of_hasSignRatio (D := Duality.dual D) hν m K
    (dualSet D S) L
  exact ⟨(e₁.trans e₂).trans e₃⟩

/-- **A matching of the interchanged diagrams** for coordinate systems matches the diagrams. -/
theorem coordinateMatched_of_dualMatching (hk : D.k = 1) (hk' : D'.k = 1) (hS : IsClassClosed D S)
    (hS' : IsClassClosed D' S') (hf : AdmitsFlavour D S f) (hf' : AdmitsFlavour D' S' f)
    {A : AnalyticData (Duality.dual D)} {K : PlusPath (Duality.dual D)} (hK : IsPlusRegular A K)
    {A' : AnalyticData (Duality.dual D')} {K' : PlusPath (Duality.dual D')}
    (hK' : IsPlusRegular A' K') {q : TamedOrientations (Duality.dual D)}
    {q' : TamedOrientations (Duality.dual D')} (hq : IsCoordinateSystem q)
    (hq' : IsCoordinateSystem q') (m : Fin D.k) (m' : Fin D'.k) {E : Type} [Finite E]
    {e : dualSet D S ⊕ (E ⊕ E) ≃ dualSet D' S'} {F : dualSet D S → dualSet D' S' → ℤ → ℤ}
    (h : IsMatching e (tamedCount q m K (dualSet D S)) (tamedCount q' m' K' (dualSet D' S')) F f) :
    CoordinateMatched f D D' S S' := by
  obtain ⟨o, ho⟩ := exists_isCoordinateSystem_pointed D
  obtain ⟨o', ho'⟩ := exists_isCoordinateSystem_pointed D'
  have := (Duality.dual D).finite_generator
  obtain ⟨e₀⟩ := nonempty_levelHomology_equiv_swap ho hq (isTamedPath_of_isPath hK.1) m S f.levels
  obtain ⟨e₁⟩ := h.nonempty_linearEquiv_swap
  obtain ⟨e₂⟩ := nonempty_levelHomology_equiv_swap ho' hq' (isTamedPath_of_isPath hK'.1) m' S'
    f.levels
  exact coordinateMatched_of_isPlusRegular hk hk' hS hS' hf hf' hK.dual hK'.dual ho ho' m m'
    ⟨(e₀.trans e₁.symm).trans e₂.symm⟩

end RefinedNotions.SignedNaturality

end
