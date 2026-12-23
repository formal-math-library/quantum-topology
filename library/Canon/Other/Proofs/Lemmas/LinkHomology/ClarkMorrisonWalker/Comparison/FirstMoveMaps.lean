import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.MovieSteps
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.KinkEntries
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StateComparison
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.UndottedFunctor

/-!
# First moves have disoriented maps, and these compare with the formal ones

With comparisons that forget the marks by colours that are canonical at the oriented resolutions and
agree on the old points the formal entries are units times the surfaces of the move, so the
move has a map of degree zero with a homotopy inverse of degree zero, and every map of it is a
lift up to a unit of a formal one.

## Main results

* `ClarkMorrisonWalker.exists_moveMap_one_of_isColouredAt`,
  `ClarkMorrisonWalker.exists_isLiftUpToUnit_one`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology UnorientedVirtualTangleDiagram KinkPoints Sum
open VirtualTangleDiagram (ofLinkDiagram)

variable {D D' : LinkDiagram} (M : ReidemeisterOneData D D') {k : PointColouring D}

section

variable {R : Type} [CommRing R] {ω : Rˣ} [BarNatan.IsValueFaithful (plainFunctor R ω)]
  {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
  {κ : FormalComparison (plainFunctor R ω) hD} {κ' : FormalComparison (plainFunctor R ω) hD'}
  {k' : PointColouring D'} {h : IsSquareZero R ω D} {h' : IsSquareZero R ω D'}
  (hω : (ω : R) ^ 2 = -1) (hκ : ∀ B, κ.IsColouredAt k B) (hκ' : ∀ B, κ'.IsColouredAt k' B)
  (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
  (hk' : IsCanonicalColour D' (Finset.univ.filter fun c => D'.isPositive c = false) k')
  (hkeep : (ReidemeisterMove.one M).KeepsColours k k')

include hω hκ hκ' hk hk' hkeep

/-- A first move that keeps the colours has exactly one map, of degree zero with an inverse of
degree zero, and it is a lift of a formal one up to a unit. -/
theorem exists_moveMap_one_of_isColouredAt :
    ∃ φ : disorientedComplex D h ⟶ disorientedComplex D' h',
      (ReidemeisterMove.one M).IsDisorientedMoveMap φ ∧ IsHomogeneous φ 0 ∧
      (∃ ψ : disorientedComplex D' h' ⟶ disorientedComplex D h,
        (ReidemeisterMove.one M).IsDisorientedInverseMoveMap ψ ∧ IsHomogeneous ψ 0) ∧
      (∀ φ' : disorientedComplex D h ⟶ disorientedComplex D' h',
        (ReidemeisterMove.one M).IsDisorientedMoveMap φ' → φ' = φ) ∧
      ∃ φ₀, (ReidemeisterMove.one M).IsFormalMoveMap R hD hD' φ₀ ∧
        κ.IsLiftUpToUnit κ' φ₀ φ := by
  obtain ⟨φ, hφ, hd, hψ, huniq, v, φ₀, hφ₀, rfl⟩ :=
    κ.exists_moveMap_one_of_kinkEntries M κ' (h := h) (h' := h') hω
      (fun _ _ _ _ hx => plainFunctor_map_mem_ofEulerChar hx) fun B => by
        obtain ⟨P, Q, hP, hhom, -⟩ := hκ B
        obtain ⟨P', Q', hP', -, hinv⟩ := hκ' (kinkState M B)
        exact κ.exists_unit_entry_formalEntry_one M κ' hω hk hk' hkeep hP hP' hhom hinv
  exact ⟨_, hφ, hd, hψ, huniq, φ₀, hφ₀, v, ⟨Homotopy.ofEq (κ.lift_scale κ' φ₀ v)⟩⟩

/-- A first move that keeps the colours has only maps that are lifts up to units of formal ones. -/
theorem exists_isLiftUpToUnit_one {φ : disorientedComplex D h ⟶ disorientedComplex D' h'}
    (hφ : (ReidemeisterMove.one M).IsDisorientedMoveMap φ) :
    ∃ φ₀, (ReidemeisterMove.one M).IsFormalMoveMap R hD hD' φ₀ ∧
      κ.IsLiftUpToUnit κ' φ₀ φ := by
  obtain ⟨ψ, -, -, -, huniq, hl⟩ :=
    exists_moveMap_one_of_isColouredAt M (h := h) (h' := h') hω hκ hκ' hk hk' hkeep
  exact (huniq φ hφ).symm ▸ hl

end

end Canon.ClarkMorrisonWalker

end
