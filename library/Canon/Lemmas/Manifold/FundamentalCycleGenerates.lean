/-
A fundamental cycle of a closed oriented manifold generates the local homology at every point.
-/
import Canon.Bordism.Lagrangian
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.Manifold.TopHomologyNonzero

/-!
# Fundamental cycles generate the local homology

At every point `x` of a closed oriented smooth manifold of dimension `n`, each chain with boundary
off `x` is homologous, relative to the complement of `x`, to a multiple of any fundamental cycle.

## Main results

* `BordismB.ClosedOrientedManifold.exists_homologousRel_zsmul`: the statement above.
-/

open AlgebraicTopology Module CategoryTheory
open scoped Manifold

namespace BordismB

/-- **A fundamental cycle generates every local homology group**: a chain `c` whose boundary
misses `x` is homologous relative to the complement of `x` to a multiple of the cycle. -/
theorem ClosedOrientedManifold.exists_homologousRel_zsmul {n : ℕ} (M : ClosedOrientedManifold n)
    {z : singularChain M.carrier n} (hz : Manifold.IsFundamentalCycle M.orientation z)
    (x : M.carrier) (c : singularChain M.carrier n)
    (hc : singularChainBoundary M.carrier n c ∈ singularChainsIn M.carrier {x}ᶜ (n - 1)) :
    ∃ m : ℤ, HomologousRel {x}ᶜ (m • z) c := by
  have hx : (𝓡 n).IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
  have hzx : Manifold.IsLocalCycleAt M.orientation z x := hz.2.2 x hx
  cases n with
  | zero =>
    obtain ⟨a, b, t₀, τ, w, u, s, -, hor, -, hp, hτ, hu, hw⟩ := hzx
    have hs : s * s = 1 := by rcases hor with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
    refine ⟨c τ * s, ?_⟩
    have h1 : HomologousRel {x}ᶜ (Finsupp.single τ s) z := ⟨w, u, hu, hw⟩
    refine (h1.zsmul (c τ * s)).symm.trans ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_assoc, hs, mul_one]
    refine HomologousRel.of_sub (HomologousRel.of_mem ?_)
    refine (mem_singularChainsIn_iff _).2 fun σ hσ t => ?_
    intro hxt
    have hστ : σ = τ := by
      apply SingularSimplex.ext_toMap
      intro t'
      have ht : t' = t := Subsingleton.elim _ _
      subst ht
      have hval : SingularSimplex.toMap τ t' = x := by
        have ht₀ : t' = t₀ := Subsingleton.elim _ _
        subst ht₀
        exact (hτ t').2.trans (by rw [hp]; exact extChartAt_to_inv x)
      rw [hval]
      exact hxt
    rw [hστ, Finsupp.mem_support_iff] at hσ
    exact hσ (by simp)
  | succ d =>
    have hE : finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1 := finrank_euclideanSpace_fin
    have hq : extChartAt (𝓡 (d + 1)) x x ∈ interior (extChartAt (𝓡 (d + 1)) x).target :=
      Manifold.extChartAt_mem_interior_target (mem_extChartAt_source x) hx
    obtain ⟨a, ha, t₀, w, ht₀, haff, hw, hωw, hgen, -⟩ :=
      exists_affineSimplexOn_isLocalGenerator hE isOpen_interior
        (Manifold.continuousOn_extChartAt_symm_interior (I := 𝓡 (d + 1)) x)
        (Manifold.injOn_extChartAt_symm_interior x)
        (fun U hU hUo => Manifold.isOpen_extChartAt_symm_image x hU hUo) hq
        (finBasisOfFinrankEq ℝ _ hE).orientation
    obtain ⟨s, hs, hrep⟩ := Manifold.exists_chartRep M.orientation (Nat.succ_ne_zero d) hE hE
      isOpen_interior (Manifold.continuousOn_extChartAt_symm_interior (I := 𝓡 (d + 1)) x)
      (Manifold.injOn_extChartAt_symm_interior x)
      (fun U hU hUo => Manifold.isOpen_extChartAt_symm_image x hU hUo) hq
      (finBasisOfFinrankEq ℝ _ hE).orientation
    have hloc := hrep.isLocalCycleAt (isOpen_interior.mem_nhds hq)
      (Manifold.injOn_extChartAt_symm_interior x) a ha t₀ ht₀ haff w hw hωw
    rw [(extChartAt (𝓡 (d + 1)) x).left_inv (mem_extChartAt_source x)] at hloc hgen
    obtain ⟨m, hm⟩ := hgen.2 c hc
    refine ⟨m * s, (((Manifold.IsLocalCycleAt.homologousRel hE hx hloc hzx).zsmul (m * s)).symm.trans
      ?_)⟩
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [Finsupp.smul_single, smul_eq_mul, mul_assoc, hs2, mul_one]
    exact hm.symm

end BordismB
