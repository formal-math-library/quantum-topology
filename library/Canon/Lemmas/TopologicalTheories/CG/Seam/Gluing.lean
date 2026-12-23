/-
A smooth manifold glued to copies of a topological one along copies of the common boundary.
-/
import Canon.Lemmas.TopologicalTheories.CG.Seam.Copies
import Canon.Lemmas.TopologicalTheories.Rank.Family.Orientation

/-!
# Gluing a bounding manifold to copies of a topological piece

Let the boundary of a compact smooth four-manifold be `r` embedded copies of `N`, and let `N`
parametrise the boundary of a compact topological four-manifold `P`.  Then the manifold and `r`
copies of `P` glue to a closed oriented manifold with a seam, in which the first piece keeps its
orientation and the copies reverse theirs.

## Main definitions

* `FarTopology.CG.familyMap`: finitely many maps as one.

## Main results

* `FarTopology.CG.exists_gluedCopies`.
-/

open scoped Manifold ContDiff
open Set Function Topology AlgebraicTopology
open TopManifold TopManifold.IsRhoInvariant

noncomputable section

namespace FarTopology.CG

variable {W N P : Type} [TopologicalSpace W] [TopologicalSpace N] [TopologicalSpace P] {r : ℕ}

/-- Finitely many maps as one map. -/
def familyMap (g : Fin r → C(N, W)) : C(Fin r × N, W) :=
  ⟨fun x => g x.1 x.2, (continuous_prod_of_discrete_left
    (f := fun q : Fin r × N => g q.1 q.2)).2 fun j => (g j).continuous⟩

/-- The value of the one map. -/
@[simp]
theorem familyMap_apply (g : Fin r → C(N, W)) (x : Fin r × N) : familyMap g x = g x.1 x.2 := rfl

/-- The pushed copies of a chain, summed. -/
theorem push_familyMap_copiesChain (g : Fin r → C(N, W)) {n : ℕ} (z : singularChain N n) :
    singularChainPush n (familyMap g) (copiesChain r z) = ∑ j, singularChainPush n (g j) z := by
  simp only [copiesChain, map_sum, ← singularChainPush_comp]
  rfl

/-- **The closed manifold of a bounding manifold and copies of a piece.** -/
theorem exists_gluedCopies [T2Space W] [CompactSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] [CompactSpace N] [CompactSpace P] {g : Fin r → C(N, W)}
    (hginj : Injective fun x : Fin r × N => g x.1 x.2)
    (hgr : range (fun x : Fin r × N => g x.1 x.2) = (𝓡∂ 4).boundary W)
    {oW : Manifold.Orientation (𝓡∂ 4) W} {z b : singularChain W 4}
    (hz : Manifold.IsFundamentalCycle oW z) (hb : b ∈ singularChainsIn W ((𝓡∂ 4).boundary W) 4)
    {zN : singularChain N 3}
    (hzb : singularChainBoundary W 4 z =
      ∑ j, singularChainPush 3 (g j) zN + singularChainBoundary W 4 b)
    (hP : IsTopologicalManifold 4 P) {i : C(N, P)} (hi : IsEmbedding i)
    (hib : range i = boundary 4 P) {zP bP : singularChain P 4}
    (hzP : IsRelativeFundamentalCycle zP) (hbP : bP ∈ singularChainsIn P (boundary 4 P) 4)
    (heP : singularChainBoundary P 4 zP =
      singularChainPush 3 i zN + singularChainBoundary P 4 bP) :
    ∃ (X : Type) (_ : TopologicalSpace X), CompactSpace X ∧ T2Space X ∧
      SecondCountableTopology X ∧
      ∃ (S : Rho.Glued (familyMap g) ((ContinuousMap.id (Fin r)).prodMap i) X)
        (zX : singularChain X 4),
        zX = singularChainPush 4 S.eA (z - b) -
            singularChainPush 4 S.eB (copiesChain r zP - copiesChain r bP) ∧
          singularChainBoundary X 4 zX = 0 ∧
          IsOrientation (fun c x => HomologousRel {x}ᶜ c zX) ∧
          ∀ w ∉ (𝓡∂ 4).boundary W,
            HomologousRel {S.eA w}ᶜ (singularChainPush 4 S.eA z) zX := by
  have := hP.t2Space
  have : T2Space N := hi.t2Space
  have hbW : range (familyMap g) = boundary 4 W := by
    rw [boundary_eq_modelBoundary]
    exact hgr
  have hbR : range ((ContinuousMap.id (Fin r)).prodMap i) = boundary 4 (Fin r × P) := by
    rw [boundary_copies, ← hib]
    exact range_prodMap.trans (by rw [ContinuousMap.coe_id, range_id])
  have hW := isTopologicalManifold_of_halfSpace W
  have hR := isTopologicalManifold_copies (r := r) hP
  obtain ⟨X, _, hc, ht, hs, ⟨S⟩⟩ := Rho.exists_glued hW hR
    ((familyMap g).continuous.isClosedEmbedding hginj).isEmbedding
    (IsEmbedding.id.prodMap hi) hbW hbR
  have hb' : b ∈ singularChainsIn W (boundary 4 W) 4 := by
    rwa [boundary_eq_modelBoundary]
  have hgen := S.isLocallyGenerating hW hR hbW hbR (zM := copiesChain r zN)
    (isRelativeFundamentalCycle_of_isFundamentalCycle hz) hb'
    (by rw [push_familyMap_copiesChain]; exact hzb)
    (isRelativeFundamentalCycle_copies hP hzP) (bW := copiesChain r bP)
    (by rw [boundary_copies]; exact copiesChain_mem hbP)
    (by
      rw [push_copiesChain, singularChainBoundary_copiesChain, singularChainBoundary_copiesChain,
        heP, copiesChain_add])
  refine ⟨X, _, hc, ht, hs, S, _, rfl, hgen.1,
    Rank.isOrientation_of_isLocallyGenerating four_ne_zero hgen S.exists_chart, fun w hw => ?_⟩
  have hne : ∀ p, S.eB p ∈ ({S.eA w}ᶜ : Set X) := fun p h => by
    have hmem : S.eA w ∈ range S.seam.mid := by
      rw [← S.seam.inter_eq, ← S.range_eA, ← S.range_eB]
      exact ⟨mem_range_self w, p, h⟩
    rw [← S.eA_comp] at hmem
    obtain ⟨v, hv⟩ := hmem
    exact hw (hgr ▸ ⟨v, S.isEmbedding_eA.injective hv⟩)
  refine HomologousRel.of_sub (HomologousRel.of_mem ?_)
  rw [map_sub, show ∀ A B C : singularChain X 4, A - B - C - A = -(B + C) from
    fun A B C => by abel]
  exact neg_mem (add_mem (singularChainPush_mem_singularChainsIn (T := {S.eA w}ᶜ) 4 S.eA
    (fun p hp h => hw ((show p = w from S.isEmbedding_eA.injective h) ▸ hp)) hb)
    (singularChainPush_mem_singularChainsIn_of_forall 4 _ hne _))

end FarTopology.CG
