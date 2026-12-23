/-
The maps of moves, one at a time and all together.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.EquivariantHomotopy
import Canon.Lemmas.FloerAnalysis.Naturality.InducedOnHomology
import Canon.StatementNotions.MoveMaps
import Canon.StatementNotions.StepMap

/-!
# Maps of moves and sets of maps of moves

The relation `IsStepMap n n' m` says that `m` is the map of a move from `n` to `n'` for some choice
of the further data, and `IsMoveMaps n n' M` that `M` is the set of the maps of one move.  So the
maps of the first are elements of the sets of the second, the map of a stabilisation being induced
by one of complexes.

## Main results

* `StatementNotions.exists_inducesOnHomology_of_isStabilisationEdgeMap`: stabilisations.
* `StatementNotions.IsStepMap.exists_isMoveMaps`: the map of a move is in the set of the maps of one.
* `StatementNotions.IsMoveMaps.isStepMap_of_genus_eq`: the converse for moves that keep the genus.
-/

open FloerAnalysis HeegaardFloer

open scoped Manifold Polynomial

namespace StatementNotions

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {n n' : FloerVertex X f s} {m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup}

/-- **The map of a stabilisation** is induced by a stabilisation map of complexes. -/
theorem exists_inducesOnHomology_of_isStabilisationEdgeMap
    {K : StabilisationDatum n.diagram n.path} {ε : ℝ} {J' : n'.diagram.StructurePath}
    (hm : IsStabilisationEdgeMap n n' K ε J' m) :
    ∃ φ, IsStabilisationChainMap n n' K ε J' φ ∧ InducesOnHomology φ m := by
  obtain ⟨σ, c, ⟨-, hε, h, hp, hσ⟩, ⟨T, L, hL, hreg, hc⟩, rfl⟩ := hm
  have hi := hc.comp hσ
  exact ⟨_, ⟨hε, h, _, σ, hp, rfl, hσ, T, L, hL, hreg,
    IsEquivariantChainMap.homotopic ⟨hi.2.1, hi.1⟩⟩, hi⟩

/-- **The map of a move is one of the maps of the move.** -/
theorem IsStepMap.exists_isMoveMaps (h : IsStepMap n n' m) : ∃ M, IsMoveMaps n n' M ∧ m ∈ M := by
  induction h with
  | diffeomorphism d hd m hm => exact ⟨_, .diffeomorphism d hd (hm.2.imp fun _ h => h.1), hm⟩
  | @continuation _ _ hJ m hm => exact ⟨_, .continuation hJ, hm⟩
  | perturbation hs h hh m hm => exact ⟨_, .perturbation hs h hh, hm⟩
  | upper σ m hm => exact ⟨_, .upper σ, hm⟩
  | lower σ m hm => exact ⟨_, .lower σ, hm⟩
  | stabilisation K hs hK ε J' stretched long m hm =>
    obtain ⟨φ, hφ, hi⟩ := exists_inducesOnHomology_of_isStabilisationEdgeMap hm
    exact ⟨_, .stabilisation K hs hK ε J' stretched long φ hφ, hi⟩
  | symm m _ ih =>
    obtain ⟨M, hM, hm⟩ := ih
    exact ⟨_, .symm hM, m, hm, rfl⟩

/-- The maps of a move that keeps the genus are maps of moves. -/
theorem IsMoveMaps.isStepMap_of_genus_eq {M : Set (n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup)}
    (h : IsMoveMaps n n' M) (hg : n'.diagram.genus = n.diagram.genus) :
    ∀ m ∈ M, IsStepMap n n' m := by
  induction h with
  | diffeomorphism d hd _ => exact .diffeomorphism d hd
  | continuation hJ => exact .continuation
  | perturbation hs h hh => exact .perturbation hs h hh
  | upper σ => exact .upper σ
  | lower σ => exact .lower σ
  | stabilisation K _ _ _ _ stretched => exact absurd (hg.symm.trans stretched.1) (by omega)
  | symm _ ih =>
    rintro _ ⟨e, he, rfl⟩
    exact .symm e (ih hg.symm _ he)

end StatementNotions
