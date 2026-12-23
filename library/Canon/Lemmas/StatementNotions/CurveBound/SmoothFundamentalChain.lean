/-
A smooth fundamental chain of a compact manifold with boundary that computes integrals.
-/
import Canon.Lemmas.AlgebraicTopology.PrismOperator
import Canon.Lemmas.ChernSimons.SurfaceCycles
import Canon.Lemmas.Gauge.CheegerChernSimons.RelativeFundamentalChain
import Canon.Lemmas.Geometry.Manifold.ChainStokesTop
import Canon.Lemmas.Lasagna.Decomposition.SurfaceComparison
import Canon.Lemmas.Manifold.ChartSign
import Canon.Lemmas.Manifold.Integral.ProductStokes
import Canon.Lemmas.StatementNotions.CurveBound.BoundaryCollapse

/-!
# Smooth fundamental chains of manifolds with boundary

A fundamental cycle of a compact oriented manifold with boundary is homologous, relative to the
boundary, to a smooth chain, and the integral of a form of top degree is that over the chain.

Off a neighbourhood of the boundary the cycle is smoothed in the interior.  There the smooth chain
computes the integrals of the forms that vanish on the neighbourhood, as near each point it differs
from the simplex of a chart by a smooth boundary and by simplices away from the point.  The
collapse of a collar then carries it to a chain with boundary on the boundary.

## Main results

* `StatementNotions.exists_smooth_homologousRel_nhds`: relative to a neighbourhood of the boundary.
* `StatementNotions.exists_smooth_homologousRel_boundary`: relative to the boundary.
-/

open Set Module AlgebraicTopology Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace StatementNotions

variable {m : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

/-- If a chain computes the integrals of the forms concentrated near a point, for every point off
an open set `U`, it computes those of the forms which vanish on `U`. -/
theorem integral_eq_chainIntegral_of_forall_nhds (o : Orientation (𝓡∂ (m + 1)) M)
    {z : SmoothSimplex (𝓡∂ (m + 1)) M (m + 1) →₀ ℤ} {U : Set M} (hU : IsOpen U)
    (h : ∀ x ∉ U, ∃ N ∈ 𝓝 x,
      ∀ α : (y : M) → TangentSpace (𝓡∂ (m + 1)) y [⋀^Fin (m + 1)]→L[ℝ] ℝ,
        IsSmoothForm (𝓡∂ (m + 1)) α → (∀ y ∉ N, α y = 0) →
          integral (𝓡∂ (m + 1)) o α = chainIntegral (𝓡∂ (m + 1)) α z)
    {η : (y : M) → TangentSpace (𝓡∂ (m + 1)) y [⋀^Fin (m + 1)]→L[ℝ] ℝ}
    (hη : IsSmoothForm (𝓡∂ (m + 1)) η) (hηU : ∀ x ∈ U, η x = 0) :
    integral (𝓡∂ (m + 1)) o η = chainIntegral (𝓡∂ (m + 1)) η z := by
  classical
  choose! N hN hint using h
  obtain ⟨t, ht, hcover⟩ := hU.isClosed_compl.isCompact.elim_nhds_subcover
    (fun x => interior (N x)) fun x hx => interior_mem_nhds.2 (hN x hx)
  let O : Option t → Set M := fun i => i.elim U fun x => interior (N x)
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ (m + 1)) isClosed_univ O
    (fun i => by cases i <;> simp [O, hU, isOpen_interior]) fun x _ => by
      by_cases hx : x ∈ U
      · exact mem_iUnion.2 ⟨none, hx⟩
      · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcover hx)
        exact mem_iUnion.2 ⟨some ⟨y, hy⟩, hxy⟩
  have h0 : ∀ i, ∀ y ∉ O i, f i y = 0 := fun i y hy => by
    by_contra h
    exact hy (hf i (subset_tsupport _ h))
  have hsmooth : ∀ i, IsSmoothForm (𝓡∂ (m + 1)) fun x => f i x • η x :=
    fun i => hη.fun_smul (f i).contMDiff
  have hzero : integral (𝓡∂ (m + 1)) o
      (0 : (y : M) → TangentSpace (𝓡∂ (m + 1)) y [⋀^Fin (m + 1)]→L[ℝ] ℝ) = 0 := by
    simpa using integral_smul_top o (by simp) 0
      (0 : (y : M) → TangentSpace (𝓡∂ (m + 1)) y [⋀^Fin (m + 1)]→L[ℝ] ℝ)
  have key := Finset.sum_induction (s := Finset.univ) (fun (i : Option t) x => f i x • η x)
    (fun α => IsSmoothForm (𝓡∂ (m + 1)) α ∧
      integral (𝓡∂ (m + 1)) o α = chainIntegral (𝓡∂ (m + 1)) α z)
    (fun α β hα hβ => ⟨hα.1.add hβ.1, by
      rw [chainIntegral_add hα.1 hβ.1, ← hα.2, ← hβ.2]
      exact integral_add_of_continuousInCharts _ o hα.1.continuousInCharts
        hβ.1.continuousInCharts (by simp)⟩)
    ⟨isSmoothForm_zero, by rw [chainIntegral_zero, hzero]⟩ fun i _ => ⟨hsmooth i, ?_⟩
  · rw [show η = ∑ i, fun x => f i x • η x from funext fun x => by
      rw [Finset.sum_apply, ← Finset.sum_smul, ← finsum_eq_sum_of_fintype,
        f.sum_eq_one (mem_univ x), one_smul]]
    exact key.2
  · rcases i with _ | ⟨x, hx⟩
    · rw [show (fun x => f none x • η x) = 0 from funext fun y => by
        by_cases hy : y ∈ U
        · rw [hηU y hy, smul_zero]; rfl
        · rw [h0 none y hy, zero_smul]; rfl, chainIntegral_zero, hzero]
    · exact hint x (ht x hx) _ (hsmooth _) fun y hy => by
        rw [h0 (some ⟨x, hx⟩) y fun h => hy (interior_subset h), zero_smul]

/-- Relative to a neighbourhood `U` of the boundary, a fundamental cycle is homologous to a smooth
chain that computes the integrals of the forms which vanish on `U`. -/
theorem exists_smooth_homologousRel_nhds {o : Orientation (𝓡∂ (m + 1)) M}
    {ζ : singularChain M (m + 1)} (hζ : IsFundamentalCycle o ζ) {U : Set M} (hU : IsOpen U)
    (hbU : (𝓡∂ (m + 1)).boundary M ⊆ U) :
    ∃ z : SmoothSimplex (𝓡∂ (m + 1)) M (m + 1) →₀ ℤ,
      HomologousRel U ζ (toSingularChain (m + 1) z) ∧
      ∀ η : (y : M) → TangentSpace (𝓡∂ (m + 1)) y [⋀^Fin (m + 1)]→L[ℝ] ℝ,
        IsSmoothForm (𝓡∂ (m + 1)) η → (∀ x ∈ U, η x = 0) →
          integral (𝓡∂ (m + 1)) o η = chainIntegral (𝓡∂ (m + 1)) η z := by
  classical
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 := finrank_euclideanSpace_fin
  have hIo : IsOpen ((𝓡∂ (m + 1)).interior M) :=
    (𝓡∂ (m + 1)).isOpen_interior (n := ∞) (by simp)
  have hKi : Uᶜ ⊆ (𝓡∂ (m + 1)).interior M := fun x hx =>
    ((𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun h => hx (hbU h)
  obtain ⟨K₂, hK₂, hKK₂, hK₂i⟩ := exists_compact_between hU.isClosed_compl.isCompact hIo hKi
  obtain ⟨K₁, hK₁, hKK₁, hK₁₂⟩ :=
    exists_compact_between hU.isClosed_compl.isCompact isOpen_interior hKK₂
  have hbK : (𝓡∂ (m + 1)).boundary M ⊆ K₂ᶜ := fun x hx h =>
    Set.disjoint_left.1 ((𝓡∂ (m + 1)).disjoint_interior_boundary (M := M)) (hK₂i h) hx
  obtain ⟨z, hzi, hzrel⟩ := exists_smooth_homologousRel_interior (n := m + 1) (k := m)
    hK₁.isClosed hK₁₂ hK₂.isClosed hK₂i (singularChainsIn_mono hbK _ hζ.2.1)
  have hK₁U : K₁ᶜ ⊆ U := compl_subset_comm.1 (hKK₁.trans interior_subset)
  have hzb : singularChainBoundary M (m + 1) (toSingularChain (m + 1) z) ∈
      singularChainsIn M K₁ᶜ m := boundary_mem_of_homologousRel hzrel
    (singularChainsIn_mono (hbK.trans (compl_subset_compl.2 (hK₁₂.trans interior_subset))) _
      hζ.2.1)
  have hzl : ∀ x ∈ K₁, IsLocalCycleAt o (toSingularChain (m + 1) z) x := fun x hx =>
    IsLocalCycleAt.of_homologousRel (hζ.2.2 x (hK₂i (interior_subset (hK₁₂ hx))))
      (hzrel.mono (compl_subset_compl.2 (singleton_subset_iff.2 hx)))
  refine ⟨z, hzrel.mono hK₁U, fun η hη hηU =>
    integral_eq_chainIntegral_of_forall_nhds o hU (fun x hx => ?_) hη hηU⟩
  obtain ⟨σ, c, L, N, hL, hN, hNc, hNL, hLK, hLi, hσi, hσb, hσl, hσint⟩ :=
    exists_smoothSimplex_integral_eq o hn.symm (hKi hx) (mem_interior_iff_mem_nhds.1 (hKK₁ hx))
  refine ⟨N, hN, fun α hα hαN => ?_⟩
  have hd : toSingularChain (m + 1) (z - Finsupp.single σ c) =
      toSingularChain (m + 1) z - Finsupp.single σ.toSingular c := by
    rw [map_sub, toSingularChain_single]
  have hrel : HomologousRel Lᶜ (toSingularChain (m + 1) (z - Finsupp.single σ c)) 0 := by
    refine (isLocallyDetected_of_isInteriorPoint (I := 𝓡∂ (m + 1)) hn hL hLi).2 _ ?_ fun y hy => ?_
    · rw [hd, map_sub]
      exact Submodule.sub_mem _ (singularChainsIn_mono (compl_subset_compl.2 hLK) _ hzb) hσb
    · rw [hd]
      exact HomologousRel.sub_zero ((hσl y hy).homologousRel hn (hLi y hy) (hzl y (hLK hy)))
  obtain ⟨v, u, hvu, hu⟩ := exists_eq_chainBoundary_add_interior (n := m + 1) (k := m)
    hNc.isClosed hNL hL.isClosed hLi (fun τ hτ t => by
      rcases Finset.mem_union.1 (Finsupp.support_sub hτ) with h | h
      · exact hzi τ h t
      · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
        exact hσi t) hrel
  have h0 : chainIntegral (𝓡∂ (m + 1)) α (z - Finsupp.single σ c) = 0 := by
    rw [hvu, map_add, chainIntegral_chainBoundary_eq_zero_of_closed hα
      (form_eq_zero_of_finrank_lt (by simp) _),
      chainIntegral_eq_zero_of_forall_eq_zero fun τ hτ t => hαN _ (hu τ hτ t), add_zero]
  rw [map_sub, chainIntegral_single, sub_eq_zero] at h0
  rw [hσint α hα.continuousInCharts hαN, h0]

/-- **A smooth fundamental chain.**  A fundamental cycle of a compact oriented manifold with
boundary is homologous, relative to the boundary, to a smooth chain that computes the integrals of
the forms of top degree. -/
theorem exists_smooth_homologousRel_boundary {o : Orientation (𝓡∂ (m + 1)) M}
    {ζ : singularChain M (m + 1)} (hζ : IsFundamentalCycle o ζ) :
    ∃ c : SmoothSimplex (𝓡∂ (m + 1)) M (m + 1) →₀ ℤ,
      HomologousRel ((𝓡∂ (m + 1)).boundary M) ζ (toSingularChain (m + 1) c) ∧
      ∀ β : (y : M) → TangentSpace (𝓡∂ (m + 1)) y [⋀^Fin (m + 1)]→L[ℝ] ℝ,
        IsSmoothForm (𝓡∂ (m + 1)) β →
          integral (𝓡∂ (m + 1)) o β = chainIntegral (𝓡∂ (m + 1)) β c := by
  obtain ⟨G, U, hG, hG0, hGb, hU, hbU, hGU⟩ := exists_contMDiff_collapse (m := m) (M := M)
  obtain ⟨z, hz, hzint⟩ := exists_smooth_homologousRel_nhds hζ hU hbU
  have hK : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ fun x => G (x, 1) :=
    hG.comp (contMDiff_id.prodMk contMDiff_const)
  refine ⟨pushChain hK (m + 1) z, ?_, fun β hβ => ?_⟩
  · let Φ : C(unitInterval × M, M) := ⟨fun p => G (p.2, p.1),
      hG.continuous.comp (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))⟩
    have hid : singularChainPush (m + 1) (homotopySlice Φ 0) ζ = ζ := by
      rw [show homotopySlice Φ 0 = ContinuousMap.id M from ContinuousMap.ext hG0,
        singularChainPush, Finsupp.lmapDomain_apply,
        show singularSimplexMap (m + 1) (ContinuousMap.id M) = id from
          funext fun s => SingularSimplex.ext_toMap fun _ => rfl, Finsupp.mapDomain_id]
    have hpush : HomologousRel ((𝓡∂ (m + 1)).boundary M) ζ
        (singularChainPush (m + 1) (homotopySlice Φ 1) ζ) :=
      ⟨prismOperator Φ (m + 1) ζ, prismOperator Φ m (singularChainBoundary M (m + 1) ζ),
        prismOperator_mem_singularChainsIn Φ m (fun x hx t => by
          show G (x, t) ∈ _
          rwa [hGb x hx]) hζ.2.1, by
          rw [singularChainBoundary_prismOperator_succ, hid]⟩
    rw [toSingularChain_pushChain]
    exact hpush.trans (hz.push (homotopySlice Φ 1) hGU)
  · rw [chainIntegral_pushChain, ← hzint _ (hβ.pullback hK) fun x hx =>
      pullback_eq_zero_of_eventually_boundary ((hK x).mdifferentiableAt (by simp))
        (Filter.eventually_of_mem (hU.mem_nhds hx) hGU) β]
    exact (integral_pullback_of_homotopy o hG hG0 hGb hβ).symm

end StatementNotions
