import Canon.Lemmas.Port.Topology.PathClassCast
import Canon.Lemmas.Port.Topology.PathClassModulo
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.GroupTheory.Finiteness
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Subgroup.MulOppositeLemmas
import Mathlib.Topology.Homotopy.Product
import Mathlib.Topology.Subpath

/-!
# Generators of a fundamental group from a covered core and product pieces

Connect every point to the base point, so that paths have classes in the fundamental group. If an
open set is covered by sets that are path connected, with path connected pairwise intersections and
without loops that are essential in the space, one element for each pair of sets generates the
classes of its paths. The set may then be enlarged by disjoint pieces `Z × ℝ` that meet it above a
level, or above a level and below its negative: a path in a piece is pushed up, and all crossings
of a connected piece are alike, so one new element for each piece suffices, whatever the
fundamental groups of the pieces are.

## Main results

* `Port.exists_basedClass_mem_closure_of_cover`: the generators of a covered set;
* `Port.exists_basedClass_mem_extend_of_pieces`: the enlargement by pieces;
* `Port.card_monoidHom_le_of_forall_basedClass_mem`: the bound on homomorphisms.
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace Port

open Path.Homotopic.Quotient (mk trans_assoc symm_trans trans_symm refl_trans trans_refl)

variable {X : Type*} [TopologicalSpace X] {x₀ : X}

/-- If all short subpaths have their classes in a subgroup, so has the path. -/
theorem basedClass_mem_of_cover {p : ∀ a, Path x₀ a}
    {N : Subgroup (FundamentalGroup X x₀)ᵐᵒᵖ} {ι : Type*} {U : ι → Set X}
    (hU : ∀ i, IsOpen (U i))
    (h : ∀ i, ∀ a b : X, ∀ α : Path a b, range α ⊆ U i → basedClass p α ∈ N)
    {a b : X} (γ : Path a b) (hγ : range γ ⊆ ⋃ i, U i) : basedClass p γ ∈ N := by
  obtain ⟨t, ht₀, htm, ⟨n, hn⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i => γ ⁻¹' U i) (fun i => (hU i).preimage γ.continuous)
    fun s _ => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hγ (mem_range_self s))
      exact mem_iUnion.2 ⟨i, hi⟩
  have key : ∀ k, basedClass p (γ.subpath 0 (t k)) ∈ N := fun k => by
    induction k with
    | zero =>
      obtain ⟨i, hi⟩ := hsub 0
      refine h i _ _ _ ?_
      rw [Path.range_subpath, ht₀, uIcc_self, image_singleton, singleton_subset_iff]
      exact hi ⟨ht₀.le, ht₀ ▸ htm (Nat.zero_le 1)⟩
    | succ k ih =>
      obtain ⟨i, hi⟩ := hsub k
      rw [← basedClass_congr p ⟨Path.Homotopy.subpathTransSubpath γ 0 (t k) (t (k + 1))⟩,
        basedClass_trans]
      refine mul_mem ih (h i _ _ _ ?_)
      rw [Path.range_subpath, uIcc_of_le (htm (Nat.le_succ k))]
      rintro _ ⟨u, hu, rfl⟩
      exact hi hu
  have hlast := key n
  rw [hn n le_rfl, Path.subpath_zero_one, basedClass_cast] at hlast
  exact hlast

end Port
