import Canon.Lemmas.FurtherTheory.Lasagna.BoundaryHomologous
import Canon.Lemmas.Manifold.BoundaryCollapse
import Canon.Lemmas.Manifold.InteriorEuclidean
import Canon.Lemmas.Manifold.LocalCycle
import Canon.Lemmas.Manifold.SignatureExistsUnique
import Canon.Lemmas.RelativeCohomology.TriadCup

/-!
# The signature of a compact manifold with corners is unique

Two fundamental cycles of a compact manifold with corners are homologous relative to its boundary,
and the cup square of a cocycle relative to the boundary takes the same value on both.

## Main results

* `Manifold.IsFundamentalCycle.homologousRel_boundary_of_corners`: uniqueness of the fundamental
  cycle.
* `Manifold.IsSignature.eq_of_corners`: uniqueness of the signature.
-/

open AlgebraicTopology Module Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold J 1 W]
  [T2Space W] [CompactSpace W] {o : Orientation J W} {k : ℕ}

/-- Two fundamental cycles of a compact oriented manifold with corners are homologous relative to
its boundary. -/
theorem IsFundamentalCycle.homologousRel_boundary_of_corners {n : ℕ}
    {z z' : singularChain W (n + 1)} (hz : IsFundamentalCycle o z) (hz' : IsFundamentalCycle o z') :
    HomologousRel (J.boundary W) z z' := by
  obtain ⟨G, h0, hG, N, hN, hbN, h1⟩ := exists_boundary_collapse (J := J) (M := W)
  refine HomologousRel.of_collapse (N := N) G h0 (fun t x hx => (hG t x hx).symm ▸ hx) h1 hz.2.1
    hz'.2.1 ?_
  have hi : ∀ x ∈ Nᶜ, J.IsInteriorPoint x := fun x hx =>
    (J.isInteriorPoint_or_isBoundaryPoint x).resolve_right fun h => hx (hbN h)
  have h := (isLocallyDetected_of_isInteriorPoint hz.1 hN.isClosed_compl.isCompact hi).2 (z' - z)
    (by
      rw [map_sub, compl_compl]
      exact Submodule.sub_mem _ (singularChainsIn_mono hbN _ hz'.2.1)
        (singularChainsIn_mono hbN _ hz.2.1)) fun x hx => by
    obtain ⟨e, u, hu, he⟩ := IsLocalCycleAt.homologousRel hz.1 (hi x hx)
      (hz.2.2 x (hi x hx)) (hz'.2.2 x (hi x hx))
    exact ⟨-e, -u, Submodule.neg_mem _ hu, by rw [map_neg, he]; abel⟩
  rw [compl_compl] at h
  exact HomologousRel.of_sub h

/-- **A compact manifold with corners has at most one signature.** -/
theorem IsSignature.eq_of_corners {s s' : ℤ} (h : IsSignature k o s) (h' : IsSignature k o s') :
    s = s' := by
  obtain ⟨z, Q, hz, hQ, rfl⟩ := isSignature_iff_exists_sigPos_sub_sigNeg.1 h
  obtain ⟨z', Q', hz', hQ', rfl⟩ := isSignature_iff_exists_sigPos_sub_sigNeg.1 h'
  have key : ∀ {n : ℕ} {z z' : singularChain W n}, IsFundamentalCycle o z →
      IsFundamentalCycle o z' → HomologousRel (J.boundary W) z z' := fun {n z z'} hz hz' => by
    cases n with
    | zero =>
      have : Subsingleton E := finrank_zero_iff.1 hz.1
      have : BoundarylessManifold J W := ⟨fun x => by
        rw [J.isInteriorPoint_iff, Subsingleton.eq_univ_of_nonempty ⟨_, mem_extChartAt_target x⟩,
          interior_univ]
        exact mem_univ _⟩
      obtain ⟨w, hw⟩ := hz.exists_boundary_eq_sub hz'
      exact ⟨w, 0, Submodule.zero_mem _, by rw [hw, sub_zero]⟩
    | succ n => exact hz.homologousRel_boundary_of_corners hz'
  obtain ⟨w, c, hc, hw⟩ := key hz hz'
  have hQQ : Q = Q' := by
    ext x
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have h1 : Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.mul ℝ ℝ) (2 * k) (2 * k) φ.1 φ.1)
        (singularChainBoundary W (2 * k + 2 * k + 1) w) = 0 := by
      rw [IntersectionForm.linearCombination_singularChainBoundary_real,
        mem_singularCocycles.1 (cochainCup_mem_singularCocycles (LinearMap.mul ℝ ℝ) φ.2.2 φ.2.2),
        Finsupp.linearCombination_zero, LinearMap.zero_apply]
    have h2 : Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.mul ℝ ℝ) (2 * k) (2 * k) φ.1 φ.1) c = 0 := by
      have hr := cochainCup_mem_relativeCochains_right (LinearMap.mul ℝ ℝ) (2 * k) φ.1 φ.2.1
      first
        | exact linearCombination_eq_zero_of_mem_relativeCochains hr hc
        | rw [mem_singularChainsIn_iff] at hc
          rw [Finsupp.linearCombination_apply, Finsupp.sum]
          refine Finset.sum_eq_zero fun σ hσ => ?_
          have h3 : cochainCup (LinearMap.mul ℝ ℝ) (2 * k) (2 * k) φ.1 φ.1 σ = 0 := by
            first
              | exact hr σ (hc σ hσ)
              | exact mem_relativeCochains_iff.1 hr σ (hc σ hσ)
              | exact mem_relativeCochains.1 hr σ (hc σ hσ)
              | exact singularCochainMap_restrict_eq_zero_iff.1 (LinearMap.mem_ker.1 hr) σ
                  (hc σ hσ)
              | rw [relativeCochains, LinearMap.mem_ker,
                  singularCochainMap_restrict_eq_zero_iff] at hr
                exact hr σ (hc σ hσ)
          rw [h3, smul_zero]
    rw [hw, map_sub, map_sub, h2, sub_zero, sub_eq_zero] at h1
    rw [hQ, hQ', h1]
  rw [hQQ]

end Manifold
