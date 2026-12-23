/-
Relative fundamental cycles as local generators at every point, the boundary included.
-/
import Canon.Bridge.Proofs.Knot.Solvable.BoundaryClass
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Other.Proofs.Lemmas.Manifold.DenseInterior
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.FundamentalChain
import Canon.TopManifold.RhoInvariant

/-!
# The fundamental class of a filling at the boundary

A relative fundamental cycle of a compact four-manifold generates the local homology modulo the
boundary at the interior points.  Near a point of the boundary it is a multiple of a chain which
generates at all nearby points; comparing the two at a nearby interior point shows that the
multiple is a unit, so the cycle generates at the boundary as well.

## Main results

* `FarTopology.CG.isLocalGenerator_of_isRelativeFundamentalCycle`.
-/

open AlgebraicTopology Set Topology
open TopManifold TopManifold.IsRhoInvariant

noncomputable section

namespace FarTopology.CG

variable {V : Type} [TopologicalSpace V]

/-- Chains read with integral scalars are chains on maps. -/
theorem scalarChain_otherChainEquiv {n : ℕ} (z : singularChain V n) :
    Canon.scalarChain ℤ n (otherChainEquiv V n z) = chainOnMaps n z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s a =>
    obtain ⟨σ, rfl⟩ : ∃ σ, SingularSimplex.ofMap σ = s := ⟨_, SingularSimplex.ofMap_toMap s⟩
    rw [chainOnMaps_single, otherChainEquiv_single_ofMap, map_zsmul, Canon.scalarChain_toChain,
      Finsupp.smul_single_one]

/-- A chain is carried by a subset exactly when the chain on maps is. -/
theorem chainOnMaps_mem_twistedWithin_iff {S : Set V} {n : ℕ} (z : singularChain V n) :
    chainOnMaps n z ∈ Canon.twistedWithin ℤ S n ↔ z ∈ singularChainsIn V S n := by
  have hc : ∀ σ, chainOnMaps n z σ = z (SingularSimplex.ofMap σ) := fun _ => rfl
  rw [mem_singularChainsIn_iff]
  constructor
  · intro h s hs t
    refine h (a := SingularSimplex.toMap s) ?_ ⟨t, rfl⟩
    rw [Finsupp.mem_support_iff] at hs
    rw [Finset.mem_coe, Finsupp.mem_support_iff, hc, SingularSimplex.ofMap_toMap]
    exact hs
  · intro h σ hσ
    rintro _ ⟨t, rfl⟩
    rw [Finset.mem_coe, Finsupp.mem_support_iff, hc] at hσ
    have := h (SingularSimplex.ofMap σ) (Finsupp.mem_support_iff.2 hσ) t
    rwa [SingularSimplex.toMap_ofMap] at this

/-- **A relative fundamental cycle generates at the boundary too.** -/
theorem isLocalGenerator_of_isRelativeFundamentalCycle (hV : IsTopologicalManifold 4 V)
    {z b : singularChain V 4} (hz : IsRelativeFundamentalCycle z)
    (hb : b ∈ singularChainsIn V (TopManifold.boundary 4 V) 4) (x : V) :
    Canon.IsLocalGenerator (Canon.manifoldBoundary 4 V) x
      (Canon.scalarChain ℤ 4 (otherChainEquiv V 4 (z - b))) := by
  have hX : Canon.IsTopologicalManifoldWithBoundary (2 + 2) V := hV.toOther
  have := hX.t2Space
  have hB := hV.boundary_eq_other
  rw [scalarChain_otherChainEquiv]
  set B := Canon.manifoldBoundary 4 V
  set μ := chainOnMaps 4 (z - b)
  have hbd : singularChainBoundary V 4 (z - b) ∈ singularChainsIn V B 3 := by
    have h := singularChainBoundary_mem_singularChainsIn (X := V) (n := 4) hb
    rw [LinearMap.map_sub, ← hB]
    exact Submodule.sub_mem _ hz.1 h
  have hμ : ∀ K, Canon.IsRelCycle B K μ := fun K => by
    show (Canon.EdgeTwist.trivial V ℤ).boundary 3 (chainOnMaps 4 (z - b)) ∈ _
    rw [← chainOnMaps_boundary]
    exact Submodule.mem_sup_right ((chainOnMaps_mem_twistedWithin_iff _).2 hbd)
  obtain ⟨N, hN, g, hg, hgen⟩ := hX.exists_nhds_isLocalGenerator x
  obtain ⟨a, ha⟩ := (hgen x (mem_of_mem_nhds hN)).exists_smul μ (hμ _)
  obtain ⟨U, hU, hxU, haU⟩ := ha.exists_isOpen
  -- a nearby interior point
  obtain ⟨y, ⟨hyU, hyN⟩, hy⟩ := hX.dense_manifoldInterior.inter_open_nonempty (U ∩ interior N)
    (hU.inter isOpen_interior) ⟨x, singleton_subset_iff.1 hxU, mem_interior_iff_mem_nhds.2 hN⟩
  have hyB : y ∉ B := fun h => h hy
  have hay := haU.mono (singleton_subset_iff.2 hyU)
  have hgy := hgen y (interior_subset hyN)
  have hle : Canon.awayChains ℤ B {y} 3 ≤ Canon.twistedWithin ℤ ({y}ᶜ : Set V) 3 :=
    sup_le le_rfl (Canon.twistedWithin_mono (subset_compl_singleton_iff.2 hyB))
  set c := (chainOnMaps (X := V) 4).symm g
  have hc : singularChainBoundary V 4 c ∈ singularChainsIn V {y}ᶜ 3 := by
    rw [← chainOnMaps_mem_twistedWithin_iff, chainOnMaps_boundary, LinearEquiv.apply_symm_apply]
    exact hle hgy.isRelCycle
  obtain ⟨m, w, u, hu, hw⟩ := hz.2 y (by rw [hB]; exact hyB) c hc
  have hm : Canon.IsRelNull B {y} (g - m • μ) := by
    refine ⟨chainOnMaps 5 w, ?_⟩
    have h : g - m • μ - (Canon.EdgeTwist.trivial V ℤ).boundary 4 (chainOnMaps 5 w) =
        chainOnMaps 4 (u + m • b) := by
      rw [← chainOnMaps_boundary, hw, ← (chainOnMaps (X := V) 4).apply_symm_apply g]
      simp only [μ, c, map_sub, map_add, map_smul, smul_sub, LinearEquiv.apply_symm_apply]
      abel
    show g - m • μ - (Canon.EdgeTwist.trivial V ℤ).boundary 4 (chainOnMaps 5 w) ∈ _
    rw [h]
    refine Submodule.mem_sup_left ((chainOnMaps_mem_twistedWithin_iff _).2 (add_mem hu ?_))
    exact zsmul_mem (singularChainsIn_mono
      (by rw [hB]; exact subset_compl_singleton_iff.2 hyB) 4 hb) m
  have hma : 1 - m * a = 0 := hgy.eq_zero _ (by
    have h := hm.add (hay.smul m)
    rwa [smul_sub, sub_add_sub_cancel, smul_smul,
      show g - (m * a) • g = (1 - m * a) • g by rw [sub_smul, one_smul]] at h)
  have haa : a * a = 1 := Int.isUnit_mul_self
    (IsUnit.of_mul_eq_one m (by rw [mul_comm]; linarith))
  refine ((hgen x (mem_of_mem_nhds hN)).smul_sign haa).of_isRelNull_sub ?_
  have h := ha.smul (-1 : ℤ)
  rwa [neg_one_smul, neg_sub] at h

end FarTopology.CG

end
