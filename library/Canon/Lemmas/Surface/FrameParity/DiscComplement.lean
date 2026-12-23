/-
The complement of smooth open discs in a surface.
-/
import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.Manifold.Subdomain
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The complement of smooth open discs in a surface

A smooth surface without boundary has smoothly parametrised planes about any finitely many of its
points, disjoint from each other.  What is left when the open unit discs of such planes are removed
is a smooth surface with boundary, the boundary being made of the unit circles.

## Main results

* `Surface.exists_planes`: the planes.
* `Surface.exists_isManifold_compl_balls`: the surface with boundary.
-/

open Set Function Metric Topology Manifold
open scoped ContDiff

noncomputable section

namespace Surface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {n : ℕ}

/-- Finitely many points of a Hausdorff surface are the centres of smoothly parametrised disjoint
planes. -/
theorem exists_planes [T2Space X] {p : Fin n → X} (hp : Injective p) :
    ∃ D : Fin n → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) X,
      (∀ i, (D i).source = univ ∧ ContMDiff (𝓡 2) (𝓡 2) ∞ (D i) ∧
        ContMDiffOn (𝓡 2) (𝓡 2) ∞ (D i).symm (D i).target) ∧
      Pairwise fun i j => Disjoint (range (D i)) (range (D j)) := by
  obtain ⟨V, hV, hVd⟩ := (finite_range p).t2_separation
  let c := fun i => chartAt (EuclideanSpace ℝ (Fin 2)) (p i)
  have hmem : ∀ i, (c i).target ∩ (c i).symm ⁻¹' V (p i) ∈ 𝓝 (c i (p i)) := fun i =>
    ((c i).isOpen_inter_preimage_symm (hV (p i)).2).mem_nhds
      ⟨(c i).map_source (mem_chart_source _ _), by
        show (c i).symm (c i (p i)) ∈ V (p i)
        rw [(c i).left_inv (mem_chart_source _ _)]
        exact (hV (p i)).1⟩
  choose r hr hball using fun i => Metric.mem_nhds_iff.1 (hmem i)
  let D := fun i => (OpenPartialHomeomorph.univBall (c i (p i)) (r i)).trans (c i).symm
  have hin : ∀ i z, OpenPartialHomeomorph.univBall (c i (p i)) (r i) z ∈
      (c i).target ∩ (c i).symm ⁻¹' V (p i) := fun i z => hball i (by
    simpa [OpenPartialHomeomorph.univBall_target _ (hr i)] using
      (OpenPartialHomeomorph.univBall (c i (p i)) (r i)).map_source (x := z) (by simp))
  refine ⟨D, fun i => ⟨eq_univ_of_forall fun z => ⟨by simp, (hin i z).1⟩, ?_, ?_⟩,
    fun i j hij => ?_⟩
  · exact contMDiffOn_univ.1 (contMDiffOn_chart_symm.comp
      (OpenPartialHomeomorph.contDiff_univBall (n := ⊤)).contMDiff.contMDiffOn
      fun z _ => (hin i z).1)
  · exact ((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := ⊤)).contMDiffOn).comp
      (contMDiffOn_chart.mono fun y hy => hy.1) fun y hy => by
        simpa [OpenPartialHomeomorph.univBall_target _ (hr i)] using hy.2
  · exact (hVd (mem_range_self i) (mem_range_self j) (hp.ne hij)).mono
      (range_subset_iff.2 fun z => (hin i z).2) (range_subset_iff.2 fun z => (hin j z).2)

/-- Near a point of the unit circle the outside of the open unit disc is flattened by a chart. -/
theorem exists_flattening_norm {q : EuclideanSpace ℝ (Fin 2)} (hq : ‖q‖ = 1) :
    ∃ Γ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
      q ∈ Γ.source ∧ (∀ z, Γ z 0 = ‖z‖ ^ 2 - 1) ∧
        ContDiffOn ℝ ∞ Γ Γ.source ∧ ContDiffOn ℝ ∞ Γ.symm Γ.target := by
  let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z =>
    !₂[‖z‖ ^ 2 - 1, q 0 * z 1 - q 1 * z 0]
  let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v => !₂[2 * (q 0 * v 0 + q 1 * v 1), q 0 * v 1 - q 1 * v 0]
      map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp <;> ring }
  have hq2 : q 0 ^ 2 + q 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq q
    rw [hq, Fin.sum_univ_two] at this
    simpa using this.symm
  have hA : Injective A := (injective_iff_map_eq_zero A).2 fun v hv => by
    have h0 : 2 * (q 0 * v 0 + q 1 * v 1) = 0 := congrFun (congrArg WithLp.ofLp hv) 0
    have h1 : q 0 * v 1 - q 1 * v 0 = 0 := congrFun (congrArg WithLp.ofLp hv) 1
    ext i
    fin_cases i
    · show v 0 = 0
      linear_combination (q 0 / 2) * h0 - q 1 * h1 - v 0 * hq2
    · show v 1 = 0
      linear_combination (q 1 / 2) * h0 + q 0 * h1 - v 1 * hq2
  let A' := (LinearEquiv.ofInjectiveEndo A hA).toContinuousLinearEquiv
  have hG : ContDiff ℝ ∞ G := contDiff_euclidean.2 fun i => by
    fin_cases i
    · exact (contDiff_norm_sq ℝ).sub contDiff_const
    · exact (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).sub
        (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
  have hd : HasStrictFDerivAt G (A' : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) q := by
    refine hasStrictFDerivAt_euclidean.2 fun i => ?_
    fin_cases i
    · refine ((hasStrictFDerivAt_norm_sq q).sub_const 1).congr_fderiv ?_
      ext v
      simp [A', A, PiLp.inner_apply]
      ring
    · refine HasStrictFDerivAt.congr_fderiv
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasStrictFDerivAt.const_mul (q 0)).sub
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasStrictFDerivAt.const_mul (q 1))) ?_
      ext v
      simp [A', A]
  obtain ⟨Γ, hqΓ, -, hΓ, h1, h2⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn isOpen_univ
    (mem_univ q) hG.contDiffOn hd.hasFDerivAt
  exact ⟨Γ, hqΓ, fun z => by rw [hΓ]; rfl, h1, h2⟩

/-- The complement of the open unit discs of disjoint smooth planes is a surface with boundary,
smoothly included; its boundary points are those of the unit circles. -/
theorem exists_isManifold_compl_balls [T2Space X]
    {D : Fin n → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) X}
    (hD : ∀ i, (D i).source = univ ∧ ContMDiff (𝓡 2) (𝓡 2) ∞ (D i) ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ (D i).symm (D i).target)
    (hd : Pairwise fun i j => Disjoint (range (D i)) (range (D j))) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace 2) ↥(⋃ i, D i '' ball 0 1)ᶜ,
      IsManifold (𝓡∂ 2) ∞ ↥(⋃ i, D i '' ball 0 1)ᶜ ∧
      ContMDiff (𝓡∂ 2) (𝓡 2) ∞ (Subtype.val : ↥(⋃ i, D i '' ball 0 1)ᶜ → X) ∧
      (∀ x : ↥(⋃ i, D i '' ball 0 1)ᶜ, Bijective (mfderiv (𝓡∂ 2) (𝓡 2) Subtype.val x)) ∧
      ∀ x : ↥(⋃ i, D i '' ball 0 1)ᶜ,
        (𝓡∂ 2).IsBoundaryPoint x ↔ (x : X) ∈ ⋃ i, D i '' sphere 0 1 := by
  have hemb := fun i => (D i).isOpenEmbedding (hD i).1
  have hiff : ∀ i q, D i q ∈ (⋃ j, D j '' ball 0 1)ᶜ ↔ 1 ≤ ‖q‖ := fun i q => by
    refine ⟨fun h => not_lt.1 fun hq =>
      h (mem_iUnion_of_mem i ⟨q, mem_ball_zero_iff.2 hq, rfl⟩), fun hq h => ?_⟩
    obtain ⟨j, q', hq', he⟩ := mem_iUnion.1 h
    obtain rfl : j = i := by
      by_contra hji
      exact disjoint_left.1 (hd hji) ⟨q', rfl⟩ ⟨q, he.symm⟩
    exact (mem_ball_zero_iff.1 ((hemb j).injective he ▸ hq')).not_ge hq
  have hin : (⋃ i, D i '' closedBall 0 1)ᶜ ⊆ interior (⋃ i, D i '' ball 0 1)ᶜ :=
    interior_maximal (compl_subset_compl.2 (iUnion_mono fun i => image_mono ball_subset_closedBall))
      (isClosed_iUnion_of_finite fun i =>
        ((isCompact_closedBall _ _).image (hemb i).continuous).isClosed).isOpen_compl
  have hrim : ∀ i z, ‖z‖ = 1 → ∃ c : Manifold.SubdomainChart 2 (⋃ i, D i '' ball 0 1)ᶜ,
      D i z ∈ c.toFlat.source ∧ c.toFlat (D i z) 0 = 0 := fun i z hz => by
    obtain ⟨Γ, hzΓ, h0, hΓ, hΓ'⟩ := exists_flattening_norm hz
    have hl : ∀ q, (D i).symm (D i q) = q := fun q => (D i).left_inv (by simp [(hD i).1])
    refine ⟨⟨(D i).symm.trans Γ, (contMDiffOn_iff_contDiffOn.2 hΓ).comp
      ((hD i).2.2.mono fun y hy => hy.1) fun y hy => hy.2, (hD i).2.1.comp_contMDiffOn
        ((contMDiffOn_iff_contDiffOn.2 hΓ').mono fun y hy => hy.1),
      fun y hy => ?_⟩, ⟨(D i).map_source (by simp [(hD i).1]), ?_⟩, ?_⟩
    · obtain ⟨q, rfl⟩ : ∃ q, D i q = y := ⟨_, (D i).right_inv hy.1⟩
      rw [hiff]
      show _ ↔ 0 ≤ Γ ((D i).symm (D i q)) 0
      rw [hl, h0, sub_nonneg, one_le_sq_iff₀ (norm_nonneg q)]
    · show (D i).symm (D i z) ∈ Γ.source
      rwa [hl]
    · show Γ ((D i).symm (D i z)) 0 = 0
      rw [hl, h0, hz]
      norm_num
  have hdich : ∀ x : ↥(⋃ i, D i '' ball 0 1)ᶜ, (x : X) ∈ interior (⋃ i, D i '' ball 0 1)ᶜ ∨
      ∃ i z, ‖z‖ = 1 ∧ D i z = x := fun x => by
    by_cases hx : (x : X) ∈ ⋃ i, D i '' closedBall 0 1
    · obtain ⟨i, z, hz, hzx⟩ := mem_iUnion.1 hx
      exact Or.inr ⟨i, z, le_antisymm (mem_closedBall_zero_iff.1 hz) ((hiff i z).1 (hzx ▸ x.2)),
        hzx⟩
    · exact Or.inl (hin hx)
  have h : ∀ x : ↥(⋃ i, D i '' ball 0 1)ᶜ, ∃ c : Manifold.SubdomainChart 2 _,
      (x : X) ∈ c.toFlat.source := fun x => by
    obtain hx | ⟨i, z, hz, hzx⟩ := hdich x
    · exact Manifold.SubdomainChart.exists_of_mem_interior hx
    · exact (hrim i z hz).imp fun c hc => hzx ▸ hc.1
  refine ⟨Manifold.SubdomainChart.chartedSpace h, Manifold.SubdomainChart.isManifold h,
    Manifold.SubdomainChart.contMDiff_val h, Manifold.SubdomainChart.bijective_mfderiv_val h,
    fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · obtain hx' | ⟨i, z, hz, hzx⟩ := hdich x
    · let _ := Manifold.SubdomainChart.chartedSpace h
      exact absurd hx (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).1
        (Manifold.SubdomainChart.isInteriorPoint_of_mem_interior h hx'))
    · exact mem_iUnion_of_mem i ⟨z, mem_sphere_zero_iff_norm.2 hz, hzx⟩
  · obtain ⟨i, z, hz, hzx⟩ := mem_iUnion.1 hx
    obtain ⟨c, hc, hc0⟩ := hrim i z (mem_sphere_zero_iff_norm.1 hz)
    rw [hzx] at hc hc0
    exact (Manifold.SubdomainChart.isBoundaryPoint_iff h c x hc).2 hc0

end Surface
