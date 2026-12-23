import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.MovieSteps
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.BigonEuler
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.SecondMoveEntries
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StateComparison
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.UndottedFunctor
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.SecondMove

/-!
# Second moves between coloured diagrams

Let comparisons of two diagrams forget marks by surfaces coloured by canonical colourings that
agree off the bigon of a second move. Then the move has a map of degree zero with an inverse of
degree zero, and every map of it is a lift up to a unit of a formal one.

## Main results

* `ClarkMorrisonWalker.exists_moveMap_two_of_isColouredAt`,
  `ClarkMorrisonWalker.exists_isLiftUpToUnit_two`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

variable {R : Type} [CommRing R] {ω : Rˣ} [BarNatan.IsValueFaithful (plainFunctor R ω)]
  {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
  {κ : FormalComparison (plainFunctor R ω) hD} {κ' : FormalComparison (plainFunctor R ω) hD'}
  {k : PointColouring D} {k' : PointColouring D'} {h : IsSquareZero R ω D}
  {h' : IsSquareZero R ω D'} (M : ReidemeisterTwoData D D')
  (h2 : ∀ c : R, 2 * c = 0 → c = 0) (hω : (ω : R) ^ 2 = -1)
  (hκ : ∀ B, κ.IsColouredAt k B) (hκ' : ∀ B, κ'.IsColouredAt k' B)
  (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
  (hk' : IsCanonicalColour D' (Finset.univ.filter fun c => D'.isPositive c = false) k')
  (hkeep : (ReidemeisterMove.two M).KeepsColours k k')

include h2 hω hκ hκ' hk hk' hkeep

/-- A second move that keeps the colours has exactly one map, of degree zero with an inverse of
degree zero, and it is a lift of a formal one up to a unit. -/
theorem exists_moveMap_two_of_isColouredAt :
    ∃ φ : disorientedComplex D h ⟶ disorientedComplex D' h',
      (ReidemeisterMove.two M).IsDisorientedMoveMap φ ∧ IsHomogeneous φ 0 ∧
      (∃ ψ : disorientedComplex D' h' ⟶ disorientedComplex D h,
        (ReidemeisterMove.two M).IsDisorientedInverseMoveMap ψ ∧ IsHomogeneous ψ 0) ∧
      (∀ φ' : disorientedComplex D h ⟶ disorientedComplex D' h',
        (ReidemeisterMove.two M).IsDisorientedMoveMap φ' → φ' = φ) ∧
      ∃ φ₀, (ReidemeisterMove.two M).IsFormalMoveMap R hD hD' φ₀ ∧
        κ.IsLiftUpToUnit κ' φ₀ φ := by
  obtain ⟨φ, hφ, hd, hψ, huniq, v, φ₀, hφ₀, rfl⟩ :=
    κ.exists_moveMap_two_of_bigonEntries M κ' (h := h) (h' := h') h2 hω
      (fun _ _ _ _ hx => plainFunctor_map_mem_ofEulerChar hx)
      (fun B => eulerChar_bigonSurface M B (orientedCrossing_eq_or M))
      fun B x hx => FormalComparison.IsColouredAt.exists_unit_bigon hω hk hk' hkeep (hκ B) hx
        (hκ' _) (eulerChar_bigonSurface M B hx)
  exact ⟨_, hφ, hd, hψ, huniq, φ₀, hφ₀, v, ⟨Homotopy.ofEq (κ.lift_scale κ' φ₀ v)⟩⟩

/-- A second move that keeps the colours has only maps that are lifts up to units of formal
ones. -/
theorem exists_isLiftUpToUnit_two {φ : disorientedComplex D h ⟶ disorientedComplex D' h'}
    (hφ : (ReidemeisterMove.two M).IsDisorientedMoveMap φ) :
    ∃ φ₀, (ReidemeisterMove.two M).IsFormalMoveMap R hD hD' φ₀ ∧
      κ.IsLiftUpToUnit κ' φ₀ φ := by
  obtain ⟨ψ, -, -, -, huniq, hl⟩ :=
    exists_moveMap_two_of_isColouredAt M (h := h) (h' := h') h2 hω hκ hκ' hk hk' hkeep
  exact (huniq φ hφ).symm ▸ hl

end Canon.ClarkMorrisonWalker

end
