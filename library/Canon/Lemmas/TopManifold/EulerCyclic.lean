/-
Three-manifolds with boundary and cyclic fundamental group.
-/
import Canon.Lemmas.FloerAnalysis.INV.FirstBetti
import Canon.Lemmas.Manifold3.BettiThree
import Canon.Lemmas.SingularHomology.EulerAdditivity
import Canon.Lemmas.SingularHomology.NoncompactVanishing
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.LocalConnectivity

/-!
# The Euler characteristic and a cyclic fundamental group

A compact connected three-manifold with boundary has no homology in degrees three and up, so its
Euler characteristic is `1 - b₁ + b₂`.  A cyclic fundamental group leaves `b₁` at most one, so
the Euler characteristic is then not negative.

## Main results

* `TopManifold.eulerCharacteristic_nonneg_of_cyclic`.
-/

open Set Topology AlgebraicTopology
open scoped Manifold

noncomputable section

namespace TopManifold

/-- **A compact connected three-manifold with boundary and cyclic fundamental group has Euler
characteristic at least zero.** -/
theorem eulerCharacteristic_nonneg_of_cyclic {N : Type} [TopologicalSpace N] [CompactSpace N]
    [ConnectedSpace N] (hN : IsTopologicalManifold 3 N) (hb : (boundary 3 N).Nonempty) {x : N}
    (g : FundamentalGroup N x) (hg : ∀ a, a ∈ Subgroup.zpowers g) :
    0 ≤ eulerCharacteristic N := by
  obtain ⟨-, -, ⟨_⟩⟩ := isTopologicalManifold_iff_nonempty_chartedSpace.1 hN
  have := hN.t2Space
  have := hN.pathConnectedSpace
  have h3 : (bettiNumber 3 N).toNat = 0 :=
    Manifold3.toNat_bettiNumber_three_of_boundary_nonempty (by
      rwa [← boundary_eq_modelBoundary])
  have h4 : ∀ n, 4 ≤ n → bettiNumber n N = 0 := fun n hn => by
    have := subsingleton_singularHomology_of_lt ℤ (n := 3)
      (Manifold3.exists_isOpenEmbedding_chartAt N) (i := n) hn
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv
    exact bettiNumber_eq_zero_of_subsingleton n N
  have h1 : (bettiNumber 1 N).toNat ≤ 1 := by
    rw [FloerAnalysis.INV.bettiNumber_one_eq_rank_abelianization x]
    let A := Additive (Abelianization (FundamentalGroup N x))
    let a : A := Additive.ofMul (Abelianization.of g)
    have hspan : Submodule.span ℤ ({a} : Set A) = ⊤ := by
      refine Submodule.eq_top_iff'.2 fun b => Submodule.mem_span_singleton.2 ?_
      obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (Additive.toMul b)
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg u)
      refine ⟨k, ?_⟩
      show Additive.ofMul (Abelianization.of g ^ k) = b
      rw [← map_zpow]
      exact congrArg Additive.ofMul hu
    have hle : Module.rank ℤ A ≤ 1 := by
      rw [← rank_top, ← hspan]
      exact (rank_span_le _).trans_eq (Cardinal.mk_singleton a)
    exact Cardinal.toNat_le_toNat hle (Cardinal.one_lt_aleph0) |>.trans_eq Cardinal.one_toNat
  rw [eulerCharacteristic_eq_sum_range 4 h4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, one_mul, zero_add]
  rw [h3, bettiNumber_zero_of_pathConnectedSpace N, Cardinal.one_toNat]
  push_cast
  linarith [(by exact_mod_cast h1 : ((bettiNumber 1 N).toNat : ℤ) ≤ 1),
    Int.natCast_nonneg (bettiNumber 2 N).toNat]

end TopManifold

end
