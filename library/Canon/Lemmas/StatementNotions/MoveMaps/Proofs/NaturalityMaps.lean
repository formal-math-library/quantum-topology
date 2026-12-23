/-
The maps of a move on Floer groups and the maps of Floer complexes.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Assembly.Proofs.FromSystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.Assembly.Proofs.HomologySystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.ModelLoops

/-!
# The maps of moves on homology and on complexes

Between the Floer complexes of two Heegaard pairs there are the chain maps `Φ` of Hendricks and
Manolescu, composites of the chain maps of moves, and all of them are homotopic.  If a single move
leads from the one pair to the other, then the maps `Ψ` of Floer groups that belong to this move are
those that the chain maps `Φ` induce on homology.

## Main results

* `StatementNotions.IsMoveMaps.isStepMap`: the maps of a move, one at a time.
* `StatementNotions.IsMoveMaps.eq_setOf_inducesOnHomology`: the agreement with the chain maps.
-/

open scoped Manifold Polynomial

open FloerAnalysis HeegaardFloer FurtherProofs.FloerNaturality

namespace StatementNotions

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {n k : FloerVertex X f s}
  {M : Set (n.floerGroup →ₗ[(ZMod 2)[X]] k.floerGroup)}

/-- The maps of a move are maps of moves, one at a time. -/
theorem IsMoveMaps.isStepMap (h : IsMoveMaps n k M) : ∀ m ∈ M, IsStepMap n k m := by
  induction h with
  | diffeomorphism d hd _ => exact .diffeomorphism d hd
  | continuation hJ => exact .continuation
  | perturbation hs h hh => exact .perturbation hs h hh
  | upper σ => exact .upper σ
  | lower σ => exact .lower σ
  | stabilisation K hs hK ε J' stretched long φ hφ =>
    exact fun m hm => .stabilisation K hs hK ε J' stretched long m
      (isStabilisationEdgeMap_of_inducesOnHomology long hφ hm)
  | symm _ ih =>
    rintro _ ⟨e, he, rfl⟩
    exact .symm e (ih _ he)

/-- **The maps `Ψ` of a move are those that the maps `Φ` of Floer complexes induce on homology.** -/
theorem IsMoveMaps.eq_setOf_inducesOnHomology (h : IsMoveMaps n k M) :
    M = {m | ∃ φ, IsNaturalityMap n k φ ∧ InducesOnHomology φ m} := by
  have : Nonempty (FloerVertex X f s) := ⟨n⟩
  have hE := (hasNaturalityMaps (f := f) s).exists_map
  have hU := (hasNaturalityMaps (f := f) s).areHomotopic
  obtain ⟨Φ, hΦ⟩ := exists_isJoinedSystem hE hU
  have hM := hΦ.eq_singleton_of_isMoveMaps h
  obtain ⟨φ, hφ, hi⟩ := exists_isNaturalityMap_of_isStepMap hE hU
    (h.isStepMap _ (hM ▸ Set.mem_singleton (Φ n k).toLinearMap))
  refine hM.trans (Set.ext fun m => ⟨?_, ?_⟩)
  · rintro rfl
    exact ⟨φ, hφ, hi⟩
  · rintro ⟨ψ, hψ, hm⟩
    exact hm.unique (inducesOnHomology_of_areHomotopic hi (hU _ _ _ _ hφ hψ))

end StatementNotions
