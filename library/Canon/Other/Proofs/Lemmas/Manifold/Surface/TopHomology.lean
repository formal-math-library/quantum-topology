import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.Existence
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.HomologyClass
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerBridge
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.FiniteFirstHomology
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ManifoldTop
import Canon.Other.Proofs.Manifold.Oriented

/-!
# The homology of a closed connected oriented surface from degree two on

The second homology of a closed connected oriented surface is infinite cyclic and the higher
homology vanishes. As the first homology is finitely generated, the surface has an Euler
characteristic, which is at most two.

## Main results

* `Canon.ClosedOrientedManifold.exists_bijective_zsmul_top`;
* `Canon.ClosedOrientedManifold.exists_hasEulerChar_le_two`.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff

namespace Canon.ClosedOrientedManifold

variable (S : ClosedOrientedManifold 2)

/-- Multiples of some class run bijectively through the second homology of a closed connected
oriented surface. -/
theorem exists_bijective_zsmul_top [ConnectedSpace S.carrier] :
    ∃ g : singularHomology 2 S.carrier, Function.Bijective fun k : ℤ => k • g := by
  have : IsManifold (𝓡 2) 1 S.carrier := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨c, hc⟩ := exists_isFundamentalCycle (m := 1) (o := S.orientation)
  have h0 : singularBoundary S.carrier 1 c = 0 := by
    have h := hc.1
    rwa [ModelWithCorners.Boundaryless.boundary_eq_empty, chainsWithin_empty,
      AddSubgroup.mem_bot] at h
  exact ⟨_, (IsFundamentalCycle.isFundamentalClass (c := ⟨c, h0⟩) hc).bijective⟩

/-- The homology of a closed surface vanishes above degree two. -/
theorem subsingleton_singularHomology_of_two_lt (n : ℕ) :
    Subsingleton (singularHomology (n + 3) S.carrier) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨z, rfl⟩ := cycleClass_surjective (X := S.carrier) (n := n + 2) x
  refine (cycleClass_eq_zero_iff z).2 ((isTopExact_univ (M := S.carrier) two_ne_zero
    (n + 3) z.1 (by omega) ?_ fun h => absurd h (by omega)).exists_eq_boundary)
  rw [isCycleAway_succ, show singularBoundary S.carrier (n + 2) z.1 = 0 from z.2]
  exact zero_mem _

/-- A closed connected oriented surface has an Euler characteristic, which is at most two. -/
theorem exists_hasEulerChar_le_two [ConnectedSpace S.carrier] :
    ∃ χ : ℤ, HasEulerChar S.carrier χ ∧ χ ≤ 2 := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have : PathConnectedSpace S.carrier := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have : AddGroup.FG (singularHomology 1 S.carrier) :=
    addGroup_fg_singularHomology_one (hasConvexNhds_of_modelWithCorners (𝓡 2))
  have : Module.Finite ℤ (singularHomology 1 S.carrier) := by
    convert Module.Finite.iff_addGroup_fg.2 this
    exact Subsingleton.elim _ _
  obtain ⟨g, hg⟩ := S.exists_bijective_zsmul_top
  have htop : Module.rank ℤ (singularHomology 2 S.carrier) = 1 :=
    ((AddEquiv.ofBijective (zmultiplesHom _ g) hg).toIntLinearEquiv.rank_eq).symm.trans
      (Module.rank_self ℤ)
  let r : ℕ → ℕ
    | 0 => 1
    | 1 => finrank ℤ (singularHomology 1 S.carrier)
    | 2 => 1
    | _ + 3 => 0
  refine ⟨_, ⟨r, 3, fun n => ?_, fun n hn => ?_, rfl⟩, ?_⟩
  · match n with
    | 0 => exact rank_reducedHomology_addPoint_zero.trans Nat.cast_one.symm
    | 1 => exact (rank_reducedHomology_addPoint_succ 0).trans (finrank_eq_rank _ _).symm
    | 2 => exact (rank_reducedHomology_addPoint_succ 1).trans (htop.trans Nat.cast_one.symm)
    | n + 3 =>
      have := S.subsingleton_singularHomology_of_two_lt n
      exact (rank_reducedHomology_addPoint_succ (n + 2)).trans (rank_subsingleton' ℤ _)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rfl
  · simp [alternatingRankSum, Finset.sum_range_succ, r]

end Canon.ClosedOrientedManifold
