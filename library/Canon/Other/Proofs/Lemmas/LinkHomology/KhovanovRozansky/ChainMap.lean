import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.ChiRows
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Crossing

/-!
# The edge maps are chain maps

Across an edge of the cube the rows away from the changed crossing are the same, and at the
changed crossing the rows are those of two arcs on one side and of a wide edge on the other.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

variable {D : LinkDiagram} {n : ℕ}

/-- The basis vectors with the rows at `c` removed. -/
def outerPart (c : Fin D.numCrossings) (S : Finset (Fin (numRows D))) :
    Finset (Fin (numRows D)) :=
  replacePart D c S ∅

variable (n) in
/-- The map at the crossing `c` into the resolution `s` from its neighbour: `χ₀` if `c` is wide in
`s` and `χ₁` otherwise. -/
def neighbourMap (s : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings) :
    ResolutionChain D →ₗ[ℚ] ResolutionChain D :=
  crossingMap D c <|
    if c ∈ s then
      chiZero n (cornerVariable D c 0) (cornerVariable D c 1) (cornerVariable D c 2)
        (cornerVariable D c 3)
    else
      chiOne n (cornerVariable D c 0) (cornerVariable D c 1) (cornerVariable D c 2)
        (cornerVariable D c 3)

/-- At an edge of the cube the edge map is the map from the neighbouring resolution. -/
lemma edgeMap_eq_neighbourMap {c : Fin D.numCrossings} {s : Finset (Fin D.numCrossings)}
    (hs : c ∈ s ↔ D.isPositive c = false) : edgeMap n D c = neighbourMap n s c := by
  unfold edgeMap neighbourMap
  cases hp : D.isPositive c <;> simp [hs, hp]

/-- The map from the neighbouring resolution at `c` commutes with the differentials of the
factorizations. -/
theorem neighbourMap_resolutionDifferential (c : Fin D.numCrossings)
    (s : Finset (Fin D.numCrossings)) (f : ResolutionChain D) :
    resolutionDifferential D n s (neighbourMap n s c f) =
      neighbourMap n s c (resolutionDifferential D n (symmDiff s {c}) f) := by
  refine PairMap.koszulDifferential_map_chi n c (cornerVariable D c) (P := c ∈ s)
    ?_ ?_ ?_ ?_ (fun i hi => ?_) f
  case refine_5 =>
    induction i using Fin.addCases with
    | left r =>
      have hr : r.divNat ≠ c := fun h => hi (finProdFinEquiv.symm r).2 (by
        rw [PairMap.row, ← h, finProdFinEquiv_symm_apply, ← finProdFinEquiv_symm_apply,
          Equiv.apply_symm_apply])
      simp [resolutionFirst, resolutionSecond, Finset.mem_symmDiff, hr]
    | right r => simp [resolutionFirst, resolutionSecond]
  all_goals
    intro t
    simp only [resolutionFirst, resolutionSecond, PairMap.row, Fin.append_left,
      Equiv.symm_apply_apply]
  all_goals by_cases h : c ∈ s <;> simp [Finset.mem_symmDiff, h]

/-- The edge maps commute with the differentials of the factorizations. -/
theorem edgeMap_resolutionDifferential (c : Fin D.numCrossings) (s : Finset (Fin D.numCrossings))
    (hs : c ∈ s ↔ D.isPositive c = false) (f : ResolutionChain D) :
    resolutionDifferential D n s (edgeMap n D c f) =
      edgeMap n D c (resolutionDifferential D n (symmDiff s {c}) f) := by
  rw [edgeMap_eq_neighbourMap hs]
  exact neighbourMap_resolutionDifferential c s f

end Canon.LinkHomology.KhovanovRozansky
