import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.HomologyClass

/-!
# Local orientation simplices at interior points have infinite order

On a manifold with boundary or corners no non-zero multiple of a local orientation simplex at an
interior point is null away from its point.
-/

noncomputable section

open Module Set Filter
open scoped Manifold Topology

namespace Canon

variable {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [T2Space M] [ChartedSpace H M] [IsManifold I 1 M] {o : ManifoldOrientation I M}

/-- At an interior point only the zero multiple of a local orientation simplex is null away from
the point. -/
theorem IsLocalOrientationSimplex.eq_zero_of_isNullAway_zsmul (hE : finrank ℝ E = m + 1) {x : M}
    (hx : I.IsInteriorPoint x) {σ : SingularSimplex M (m + 1)} {s k : ℤ}
    (h : IsLocalOrientationSimplex o x σ s) (h0 : IsNullAway {x} (k • σ.toChain)) : k = 0 := by
  obtain ⟨hE', v, hv, ⟨t, ht, hp⟩, hσ, hs⟩ := h
  set φ := extChartAt I x
  have hind : LinearIndependent ℝ (simplexEdges v) := by
    obtain ⟨b, ε, -, hsign⟩ := exists_basis_isPositiveFrame (o.orient x) hE'
    refine linearIndependent_of_det_ne_zero b fun hd ↦ ?_
    rcases hs with ⟨-, h1⟩ | ⟨-, h1⟩
    · simpa [hd] using (hsign (simplexEdges v)).1.1 h1
    · simpa [hd] using (hsign (simplexEdges v)).2.1 h1
  have hmem : φ.target ∈ 𝓝 (φ x) := mem_interior_iff_mem_nhds.1
    (ModelWithCorners.isInteriorPoint_iff.1 hx)
  obtain ⟨ρ, hρ, hB⟩ := Metric.mem_nhds_iff.1 (interior_mem_nhds.2 hmem)
  obtain ⟨c, hc, w, hw, hew, hpw, hnull⟩ :=
    exists_isNullAway_shrink (y := x) hv hσ hind ht hp hρ (hB.trans interior_subset)
  have hwind : LinearIndependent ℝ (simplexEdges w) := by
    rw [hew]
    exact hind.units_smul fun _ ↦ Units.mk0 c hc.ne'
  set B := Metric.ball (φ x) ρ
  let σ' := straightSimplexIn (convex_ball (φ x) ρ) w hw
  have hpB : φ x ∈ B := Metric.mem_ball_self hρ
  have hσ' : IsCycleAway ({⟨φ x, hpB⟩} : Set B) σ'.toChain := by
    rw [isCycleAway_succ, ← ContinuousMap.comp_id σ', ← pushChain_toChain,
      ← pushChain_singularBoundary]
    refine pushChain_mem_chainsWithin σ' ?_ (singularBoundary_id_mem_simplexFrontier m)
    exact fun s hs he ↦
      straightSimplex_ne_of_interior hwind ht hs ((congrArg Subtype.val he).trans hpw.symm)
  let U : Set M := φ.source ∩ φ ⁻¹' interior φ.target
  have hU : IsOpen U := (continuousOn_extChartAt x).isOpen_inter_preimage
    (isOpen_extChartAt_source x) isOpen_interior
  have hxU : x ∈ U := ⟨mem_extChartAt_source x, hB hpB⟩
  let g : C(B, U) := ⟨fun z ↦ ⟨φ.symm z, φ.map_target (interior_subset (hB z.2)), by
    show φ (φ.symm z) ∈ interior φ.target
    rw [φ.right_inv (interior_subset (hB z.2))]
    exact hB z.2⟩, (chartInverse x (hB.trans interior_subset)).continuous.subtype_mk _⟩
  let f : C(U, E) :=
    ⟨fun y ↦ φ y,
      (continuousOn_extChartAt x).comp_continuous continuous_subtype_val fun y ↦ y.2.1⟩
  have hg : MapsTo g ({⟨φ x, hpB⟩}ᶜ : Set B) ((Subtype.val : U → M) ⁻¹' {x})ᶜ :=
    fun z hz hz' ↦ hz (Subtype.ext (by
      rw [← φ.right_inv (interior_subset (hB z.2))]
      exact congrArg φ hz'))
  have h1 : IsNullAway {x} (k • pushChain (chartInverse x (hB.trans interior_subset)) _
      σ'.toChain) := by
    have := h0.sub (hnull.zsmul k)
    rwa [zsmul_sub, sub_sub_cancel] at this
  have h2 := IsNullAway.of_pushChain isClosed_singleton
    (singleton_subset_iff.2 (by rwa [hU.interior_eq]))
    ((hσ'.zsmul k).pushChain g hg) (by
      rw [← pushChain_comp, map_zsmul]
      exact h1)
  have h3 := h2.pushChain f (B := {φ x}) fun y hy hy' ↦
    hy (φ.injOn y.2.1 (mem_extChartAt_source x) hy')
  rw [← pushChain_comp, map_zsmul, pushChain_toChain,
    show (f.comp g).comp σ' = straightSimplex w from
      ContinuousMap.ext fun s ↦ φ.right_inv (interior_subset (hB (σ' s).2)), ← hpw] at h3
  refine zero_dvd_iff.1 (dvd_of_isNullAway_straightSimplex_sub hE hwind ht (z := 0) ?_ ?_)
  · rw [IsCycleAway, map_zero]
    exact zero_mem _
  · rwa [zero_zsmul, sub_zero]

end Canon

end
