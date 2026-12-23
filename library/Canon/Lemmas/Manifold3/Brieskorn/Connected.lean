/-
Brieskorn homology spheres are connected.
-/
import Canon.Lemmas.Manifold3.Brieskorn.SeifertBlocks

/-!
# Brieskorn homology spheres are connected

## Main results

* `Manifold3.IsBrieskornManifold.connectedSpace`
-/

open scoped Manifold ContDiff
open Set

namespace Manifold3

variable {p : Fin 3 → ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- A Brieskorn manifold of pairwise coprime exponents `p i ≥ 2` is connected: the orbits of the
points without a vanishing coordinate are dense, and form a circle bundle over the plane without two
points. -/
theorem IsBrieskornManifold.connectedSpace (h : IsBrieskornManifold p M o) (hp : ∀ i, 2 ≤ p i)
    (hcop : Pairwise fun i j => Nat.Coprime (p i) (p j)) : ConnectedSpace M := by
  obtain ⟨u, hu⟩ := exists_sum_mul_brieskornWeight hcop
  obtain ⟨-, F, hF, hrange, -⟩ := h
  have hp0 := exponent_pos hp
  have : Nonempty M := by
    have hz := sectionVector_mem hu hp0 (x := (0, 2)) ⟨mem_univ _, by simp⟩
    have hm : weightNormalize (brieskornWeight p) (sectionVector p u (0, 2)) ∈ brieskornLink p :=
      ⟨norm_weightNormalize (brieskornWeight_pos hp0) hz.1, (weightScale_mem_surfaceCone _ hz).2⟩
    exact range_nonempty_iff_nonempty.1 ⟨_, hrange.ge hm⟩
  have hS : IsPreconnected (sectionPoint p u F '' sectionDomain) :=
    (isPreconnected_univ.prod ((toFinite _).countable.isConnected_compl_of_one_lt_rank
      (by simp [Complex.rank_real_complex])).isPreconnected).image _ fun x hx =>
        (contMDiffAt_sectionPoint hu hp0 hrange hF hx).continuousAt.continuousWithinAt
  have hcl : closure (sectionPoint p u F '' sectionDomain) = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨y, hy, rfl⟩ | ⟨i, t, rfl⟩ :=
      exists_eq_sectionPoint_or_core hu hp hrange hF.isEmbedding.injective x
    · exact subset_closure ⟨y, hy, rfl⟩
    · have hc : Continuous fun w : ℂ => torusMap p u F i (t, w) :=
        (contMDiff_torusMap hu hp0 hrange hF i).continuous.comp (by fun_prop)
      have h0 := map_mem_closure hc (dense_compl_singleton (0 : ℂ) 0)
        (t := sectionPoint p u F '' sectionDomain) fun w hw =>
          ⟨_, torusGlue_mem hp0 i _, (if_neg hw).symm⟩
      rwa [torusMap, if_pos rfl] at h0
  exact { isPreconnected_univ := hcl ▸ hS.closure, toNonempty := this }

end Manifold3
