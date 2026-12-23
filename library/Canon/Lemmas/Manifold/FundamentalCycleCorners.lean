import Canon.Lemmas.FurtherTheory.Lasagna.BoundaryHomologous
import Canon.Lemmas.Manifold.BoundaryCollapse
import Canon.Lemmas.Manifold.FundamentalCycleClosed

/-!
# Fundamental cycles of compact manifolds with corners

A compact manifold with corners has a homotopy from the identity that fixes the boundary and
carries a neighbourhood of it into the boundary.  A chain which represents the orientation off
that neighbourhood, pushed to the end of the homotopy, is a fundamental cycle.

## Main results

* `Manifold.exists_isFundamentalCycle_of_corners`: a compact oriented manifold with corners has a
  fundamental cycle.
-/

open AlgebraicTopology Module Set
open scoped Manifold ContDiff

noncomputable section

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X]

/-- A chain is homologous to its image at the end of a homotopy from the identity, relative to a
set into which the homotopy carries the boundary of the chain. -/
theorem HomologousRel.push_homotopySlice {A B : Set X} (G : C(unitInterval × X, X))
    (h0 : ∀ x, G (0, x) = x) (hA : ∀ x ∈ A, ∀ t, G (t, x) ∈ B) {n : ℕ}
    {z : singularChain X (n + 1)}
    (hz : singularChainBoundary X (n + 1) z ∈ singularChainsIn X A n) :
    HomologousRel B z (singularChainPush (n + 1) (homotopySlice G 1) z) := by
  have hid : singularChainPush (n + 1) (homotopySlice G 0) z = z := by
    rw [singularChainPush, Finsupp.lmapDomain_apply,
      show singularSimplexMap (n + 1) (homotopySlice G 0) = id from
        funext fun s => SingularSimplex.ext_toMap fun _ => h0 _, Finsupp.mapDomain_id]
  refine ⟨prismOperator G (n + 1) z, prismOperator G n (singularChainBoundary X (n + 1) z),
    prismOperator_mem_singularChainsIn G n hA hz, ?_⟩
  rw [singularChainBoundary_prismOperator_succ, hid]

end AlgebraicTopology

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold J 1 W]
  [T2Space W] [CompactSpace W]

/-- **A compact oriented manifold with corners has a fundamental cycle.** -/
theorem exists_isFundamentalCycle_of_corners (o : Orientation J W) {n : ℕ}
    (hn : finrank ℝ E = n) : ∃ z : singularChain W n, IsFundamentalCycle o z := by
  cases n with
  | zero =>
    have : Subsingleton E := finrank_zero_iff.1 hn
    have : BoundarylessManifold J W := ⟨fun x => by
      rw [J.isInteriorPoint_iff, Subsingleton.eq_univ_of_nonempty ⟨_, mem_extChartAt_target x⟩,
        interior_univ]
      exact mem_univ _⟩
    exact exists_isFundamentalCycle_of_compactSpace o hn
  | succ n =>
    obtain ⟨G, h0, hG, N, hN, hbN, h1⟩ := exists_boundary_collapse (J := J) (M := W)
    have hi : ∀ {A : Set W}, J.boundary W ⊆ A → ∀ x ∈ Aᶜ, J.IsInteriorPoint x := fun hA x hx =>
      (J.isInteriorPoint_or_isBoundaryPoint x).resolve_right fun h => hx (hA h)
    obtain ⟨z, hz, hzl⟩ := exists_forall_isLocalCycleAt o hn hN.isClosed_compl.isCompact (hi hbN)
    rw [compl_compl] at hz
    refine ⟨singularChainPush (n + 1) (homotopySlice G 1) z,
      isFundamentalCycle_iff.2 ⟨hn, ?_, fun p hp => ?_⟩⟩
    · rw [singularChainBoundary_singularChainPush]
      exact singularChainPush_mem_singularChainsIn _ (homotopySlice G 1) h1 hz
    · -- compare with a chain which represents the orientation at `p` too
      have hpb : p ∉ J.boundary W := fun h => (J.isInteriorPoint_iff_not_isBoundaryPoint p).1 hp h
      let N' : Set W := N ∩ (Prod.snd '' (G ⁻¹' {p}))ᶜ
      have hN' : IsOpen N' := hN.inter
        (isClosedMap_snd_of_compactSpace _ (isClosed_singleton.preimage G.continuous)).isOpen_compl
      have hbN' : J.boundary W ⊆ N' := fun x hx => ⟨hbN hx, by
        rintro ⟨⟨t, x⟩, h, rfl⟩
        exact hpb (h ▸ (hG t x hx).symm ▸ hx)⟩
      obtain ⟨y, hy, hyl⟩ :=
        exists_forall_isLocalCycleAt o hn hN'.isClosed_compl.isCompact (hi hbN')
      rw [compl_compl] at hy
      refine (hyl p fun h => h.2 ⟨(0, p), h0 p, rfl⟩).of_homologousRel
        ((HomologousRel.push_homotopySlice G h0 (A := N') (B := {p}ᶜ)
          (fun x hx t h => hx.2 ⟨(t, x), h, rfl⟩) hy).trans
            (HomologousRel.push (S := N) (T := {p}ᶜ) (homotopySlice G 1) (fun x hx => ?_) ?_))
      · exact fun h : G (1, x) = p => hpb (h ▸ h1 x hx)
      · have h := (isLocallyDetected_of_isInteriorPoint hn hN.isClosed_compl.isCompact (hi hbN)).2
          (z - y) (by
            rw [map_sub, compl_compl]
            exact Submodule.sub_mem _ hz (singularChainsIn_mono inter_subset_left _ hy))
          fun x hx => by
            obtain ⟨e, u, hu, he⟩ := IsLocalCycleAt.homologousRel hn (hi hbN x hx)
              (hyl x fun h => hx h.1) (hzl x hx)
            exact ⟨-e, -u, Submodule.neg_mem _ hu, by rw [map_neg, he]; abel⟩
        rw [compl_compl] at h
        exact HomologousRel.of_sub h

end Manifold
