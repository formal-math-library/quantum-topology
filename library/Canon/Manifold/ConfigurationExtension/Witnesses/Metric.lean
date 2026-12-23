/-
The extension of forms on configurations in the coordinates of any exponential map.
-/
import Canon.Lemmas.Manifold.MetricChartFrame
import Canon.Lemmas.FurtherNotions.StratumCoordinates.Exponential
import Canon.Manifold.ConfigurationExtension.Witnesses.Transfer

/-!
# The extension of forms does not depend on the metric

The compactification of the configurations of a three-manifold has coordinates around each point of
each stratum that use the exponential map of a Riemannian metric and screens of norm one for this
metric.  A form extends in these coordinates exactly when it extends in those of the flat metrics of
the charts, whatever the metric is.

## Main definitions and results

* `FurtherNotions.StratumCoordinates.exponentialCoordinates`: the coordinates.
* `FurtherNotions.StratumCoordinates.extendsToCompactification_iff_extendsInMetric`: the independence.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold Jacobi.PointClusters Gauge.AxelrodSinger
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.StratumCoordinates

variable {m : ℕ} {M : Type*} {𝒮 : Finset (Finset (Fin m))} {x : Fin m → M}
  {u : ↥𝒮 → Fin m → E3} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The tangent vector with coordinates `w` at the point with coordinates `b` in the chart at
`c`. -/
def chartVector (c : M) (b w : E3) : TangentBundle (𝓡 3) M :=
  ⟨(extChartAt (𝓡 3) c).symm b, tangentCoordChange (𝓡 3) c ((extChartAt (𝓡 3) c).symm b)
    ((extChartAt (𝓡 3) c).symm b) w⟩

theorem contMDiffOn_chartVector (c : M) :
    ContMDiffOn 𝓘(ℝ, E3 × E3) (𝓡 3).tangent ∞ (fun z : E3 × E3 => chartVector c z.1 z.2)
      ((extChartAt (𝓡 3) c).target ×ˢ univ) := by
  have hsrc : ∀ b ∈ (extChartAt (𝓡 3) c).target,
      (extChartAt (𝓡 3) c).symm b ∈ (extChartAt (𝓡 3) c).source := fun b hb =>
    (extChartAt (𝓡 3) c).map_target hb
  have hmaps : MapsTo (fun z : E3 × E3 => chartVector c z.1 z.2)
      ((extChartAt (𝓡 3) c).target ×ˢ univ)
      (trivializationAt E3 (TangentSpace (𝓡 3) : M → Type _) c).source := fun z hz => by
    rw [Bundle.Trivialization.mem_source]
    have := hsrc z.1 hz.1
    rwa [extChartAt_source] at this
  refine ((trivializationAt E3 (TangentSpace (𝓡 3) : M → Type _) c).contMDiffOn_iff hmaps).2
    ⟨?_, ?_⟩
  · exact (contMDiffOn_extChartAt_symm c).comp contDiff_fst.contMDiff.contMDiffOn fun z hz => hz.1
  · refine contDiff_snd.contMDiff.contMDiffOn.congr fun z hz => ?_
    have hs := hsrc z.1 hz.1
    exact (tangentCoordChange_comp ⟨⟨hs, mem_extChartAt_source _⟩, hs⟩).trans
      (tangentCoordChange_self hs)

theorem chartVector_extChartAt {c p : M} (hp : p ∈ (extChartAt (𝓡 3) c).source) (w : E3) :
    chartVector c (extChartAt (𝓡 3) c p) w = ⟨p, tangentCoordChange (𝓡 3) c p p w⟩ := by
  unfold chartVector
  rw [(extChartAt (𝓡 3) c).left_inv hp]

theorem tendsto_chartVector {c p : M} (hp : p ∈ (extChartAt (𝓡 3) c).source) :
    Tendsto (fun z : E3 × E3 => chartVector c z.1 z.2) (𝓝 (extChartAt (𝓡 3) c p, 0))
      (𝓝 ⟨p, 0⟩) := by
  have h1 : chartVector c (extChartAt (𝓡 3) c p) 0 = ⟨p, 0⟩ := by
    rw [chartVector_extChartAt hp, map_zero]
    rfl
  have hmem : (extChartAt (𝓡 3) c p, (0 : E3)) ∈ (extChartAt (𝓡 3) c).target ×ˢ (univ : Set E3) :=
    ⟨(extChartAt (𝓡 3) c).map_source hp, mem_univ _⟩
  have h2 := ((contMDiffOn_chartVector c).contMDiffAt
    (((isOpen_extChartAt_target c).prod isOpen_univ).mem_nhds hmem)).continuousAt
  rwa [ContinuousAt, h1] at h2

/-! ### Maps like an exponential map -/

section Exponential

variable {e : TangentBundle (𝓡 3) M → M}
  (he : ∀ p : M, ∀ᶠ v in 𝓝 (⟨p, 0⟩ : TangentBundle (𝓡 3) M),
    ContMDiffAt (𝓡 3).tangent (𝓡 3) ∞ e v)
  (he₀ : ∀ p : M, e ⟨p, 0⟩ = p)
include he he₀

theorem eventually_exponential_mem_source {c p : M} (hp : p ∈ (extChartAt (𝓡 3) c).source) :
    ∀ᶠ z in 𝓝 (extChartAt (𝓡 3) c p, (0 : E3)),
      e (chartVector c z.1 z.2) ∈ (extChartAt (𝓡 3) c).source := by
  refine (tendsto_chartVector hp).eventually ((he p).self_of_nhds.continuousAt.eventually
    ((isOpen_extChartAt_source c).mem_nhds ?_))
  rwa [he₀]

/-- A map like the exponential map of a Riemannian metric, read in a chart. -/
theorem isExponentialNear_chart
    (he₁ : ∀ (p : M) (v : E3), mfderiv 𝓘(ℝ, E3) (𝓡 3) (fun w : E3 => e ⟨p, w⟩) 0 v = v)
    {c p : M} (hp : p ∈ (extChartAt (𝓡 3) c).source) :
    IsExponentialNear (fun z => extChartAt (𝓡 3) c (e (chartVector c z.1 z.2)))
      (extChartAt (𝓡 3) c p) := by
  have ha := (extChartAt (𝓡 3) c).map_source hp
  have hsrc := eventually_exponential_mem_source he he₀ hp
  have hsmooth : ∀ᶠ z in 𝓝 (extChartAt (𝓡 3) c p, (0 : E3)), ContDiffAt ℝ ∞
      (fun z : E3 × E3 => extChartAt (𝓡 3) c (e (chartVector c z.1 z.2))) z := by
    have hopen : IsOpen ((extChartAt (𝓡 3) c).target ×ˢ (univ : Set E3)) :=
      (isOpen_extChartAt_target c).prod isOpen_univ
    filter_upwards [(tendsto_chartVector hp).eventually (he p), hsrc,
      hopen.mem_nhds ⟨ha, mem_univ (0 : E3)⟩] with z hz hz' hzt
    rw [extChartAt_source] at hz'
    exact ((contMDiffAt_extChartAt' hz').comp z (hz.comp z
      ((contMDiffOn_chartVector c).contMDiffAt (hopen.mem_nhds hzt)))).contDiffAt
  refine ⟨hsmooth, ?_, fun w => ?_⟩
  · filter_upwards [(isOpen_extChartAt_target c).mem_nhds ha] with b hb
    have h1 : chartVector c b 0 = ⟨(extChartAt (𝓡 3) c).symm b, 0⟩ := by
      simp only [chartVector, map_zero]
      rfl
    rw [h1, he₀, (extChartAt (𝓡 3) c).right_inv hb]
  · have hf : MDifferentiableAt 𝓘(ℝ, E3) (𝓡 3) (fun v : E3 => e ⟨p, v⟩) 0 := by
      obtain ⟨v, hv⟩ := exists_ne (0 : E3)
      by_contra h
      have h1 := he₁ p v
      rw [mfderiv_zero_of_not_mdifferentiableAt h] at h1
      exact hv h1.symm
    let T : E3 →L[ℝ] E3 := tangentCoordChange (𝓡 3) c p p
    have h1 : HasMFDerivAt 𝓘(ℝ, E3) (𝓡 3) (fun v : E3 => e ⟨p, v⟩) (T 0)
        (mfderiv 𝓘(ℝ, E3) (𝓡 3) (fun v : E3 => e ⟨p, v⟩) (T 0)) := by
      rw [map_zero]
      exact hf.hasMFDerivAt
    have h6 : e ⟨p, T 0⟩ = p := by
      rw [map_zero]
      exact he₀ p
    have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, E3) (extChartAt (𝓡 3) c) (e ⟨p, T 0⟩)
        (tangentCoordChange (𝓡 3) (e ⟨p, T 0⟩) c (e ⟨p, T 0⟩)) := by
      have h3 : e ⟨p, T 0⟩ ∈ (chartAt E3 c).source := by rwa [h6, ← extChartAt_source (𝓡 3)]
      rw [← mfderiv_extChartAt_eq_tangentCoordChange h3]
      exact (mdifferentiableAt_extChartAt h3).hasMFDerivAt
    have h4 := ((h2.comp (T 0) h1).comp (0 : E3) T.hasMFDerivAt).hasFDerivAt
    have h5 : HasFDerivAt (fun w : E3 =>
        extChartAt (𝓡 3) c (e (chartVector c (extChartAt (𝓡 3) c p) w)))
        ((fderiv ℝ (fun z : E3 × E3 => extChartAt (𝓡 3) c (e (chartVector c z.1 z.2)))
          (extChartAt (𝓡 3) c p, 0)).comp (ContinuousLinearMap.inr ℝ E3 E3)) 0 :=
      (hsmooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp (0 : E3)
        (hasFDerivAt_prodMk_right _ (0 : E3))
    simp only [chartVector_extChartAt hp] at h5
    refine (DFunLike.congr_fun (h5.unique h4) w).trans ?_
    show tangentCoordChange (𝓡 3) (e ⟨p, T 0⟩) c (e ⟨p, T 0⟩)
      (mfderiv 𝓘(ℝ, E3) (𝓡 3) (fun v : E3 => e ⟨p, v⟩) (T 0) (T w)) = w
    have h7 : mfderiv 𝓘(ℝ, E3) (𝓡 3) (fun v : E3 => e ⟨p, v⟩) (T 0) (T w) = T w := by
      rw [map_zero]
      exact he₁ p (T w)
    rw [h7, h6]
    exact (tangentCoordChange_comp ⟨⟨hp, mem_extChartAt_source p⟩, hp⟩).trans
      (tangentCoordChange_self hp)

end Exponential

/-! ### The scales of another metric -/

variable (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : M => TangentSpace (𝓡 3) x))

/-- The length of a screen for the metric `g`: positions and screens are given in the charts at
`c`. -/
def metricLength (c : Fin m → M) (r : (Fin m → E3) × (↥𝒮 → Fin m → E3)) (S : ↥𝒮) : ℝ :=
  √(∑ j ∈ S.1, metricInChart g (c j) (blockMean (nestedBlock 𝒮 j) r.1)
    (screenProjection 𝒮 S.1 (r.2 S) j) (screenProjection 𝒮 S.1 (r.2 S) j))

variable {g}

/-- The metric read in a chart is smooth in the point and the vector. -/
theorem contDiffOn_metricInChart_comp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {c : M}
    {N : Set W} {b v : W → E3} (hb : ContDiffOn ℝ ∞ b N) (hv : ContDiffOn ℝ ∞ v N)
    (hbN : MapsTo b N (extChartAt (𝓡 3) c).target) :
    ContDiffOn ℝ ∞ (fun r => metricInChart g c (b r) (v r) (v r)) N := by
  let B := EuclideanSpace.basisFun (Fin 3) ℝ
  have hsum : ∀ r, metricInChart g c (b r) (v r) (v r) =
      ∑ i, ∑ j, v r i * (v r j * metricInChart g c (b r) (B i) (B j)) := fun r => by
    conv_lhs => rw [← B.sum_repr (v r), metricInChart_sum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [B.sum_repr, metricInChart_smul_left, metricInChart_symm]
    conv_lhs => rw [← B.sum_repr (v r), metricInChart_sum_left]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [B.sum_repr, metricInChart_smul_left, metricInChart_symm (b r) (B j) (B i)]
    simp [B]
  refine ContDiffOn.congr ?_ fun r _ => hsum r
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ((contDiffOn_piLp 2).1 hv i).mul
    (((contDiffOn_piLp 2).1 hv j).mul ((contDiffOn_metricInChart_const (B i) (B j)).comp hb hbN))

/-- Normalising the screens with another metric is a change of the scales. -/
theorem exists_scales_metricLength (h : IsStratumPoint 𝒮 x u) {p : Fin m → E3} {c : Fin m → M}
    (hp : ∀ S ∈ 𝒮, ∀ i ∈ S, ∀ j ∈ S, p i = p j)
    (hpc : ∀ i, p i ∈ (extChartAt (𝓡 3) (c i)).target) :
    ∃ (N : Set ((Fin m → E3) × (↥𝒮 → Fin m → E3)))
      (σ : ↥𝒮 → (Fin m → E3) × (↥𝒮 → Fin m → E3) → ℝ), IsOpen N ∧ (p, u) ∈ N ∧
      (∀ S, ContDiffOn ℝ ∞ (σ S) N) ∧ (∀ S, ∀ r ∈ N, 0 < σ S r) ∧
      ∀ r ∈ N, ∀ t S i,
        scaleProduct (fun T => t T * σ T r) S • normalisedScreen 𝒮 S.1 (r.2 S) i =
          scaleProduct t S • (metricLength g c r S)⁻¹ • screenProjection 𝒮 S.1 (r.2 S) i := by
  let R := (Fin m → E3) × (↥𝒮 → Fin m → E3)
  let n : ↥𝒮 → R → ℝ := fun S r => ∑ j ∈ S.1, ‖screenProjection 𝒮 S.1 (r.2 S) j‖ ^ 2
  let l : ↥𝒮 → R → ℝ := fun S r => ∑ j ∈ S.1, metricInChart g (c j)
    (blockMean (nestedBlock 𝒮 j) r.1) (screenProjection 𝒮 S.1 (r.2 S) j)
    (screenProjection 𝒮 S.1 (r.2 S) j)
  let N : Set R := (⋂ S, {r | n S r ≠ 0}) ∩
    ⋂ j, {r | blockMean (nestedBlock 𝒮 j) r.1 ∈ (extChartAt (𝓡 3) (c j)).target}
  have hproj : ∀ (S : ↥𝒮) j, ContDiff ℝ ∞ fun r : R => screenProjection 𝒮 S.1 (r.2 S) j :=
    fun S j => (contDiff_screenProjection S.1 j).comp
      ((contDiff_apply ℝ (Fin m → E3) S).comp contDiff_snd)
  have hbase : ∀ j, ContDiff ℝ ∞ fun r : R => blockMean (nestedBlock 𝒮 j) r.1 := fun j =>
    (contDiff_blockMean _).comp contDiff_fst
  have hn : ∀ S, ContDiff ℝ ∞ (n S) := fun S => ContDiff.sum fun j _ => (hproj S j).norm_sq ℝ
  have hN : IsOpen N := (isOpen_iInter_of_finite fun S =>
    isOpen_ne_fun (hn S).continuous continuous_const).inter (isOpen_iInter_of_finite fun j =>
      (isOpen_extChartAt_target (c j)).preimage (hbase j).continuous)
  have hl : ∀ S, ContDiffOn ℝ ∞ (l S) N := fun S => ContDiffOn.sum fun j _ =>
    contDiffOn_metricInChart_comp (hbase j).contDiffOn (hproj S j).contDiffOn
      fun r hr => mem_iInter.1 hr.2 j
  have hnpos : ∀ S, ∀ r ∈ N, 0 < n S r := fun S r hr =>
    lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _) (Ne.symm (mem_iInter.1 hr.1 S))
  have hlpos : ∀ S, ∀ r ∈ N, 0 < l S r := by
    intro S r hr
    have hle : ∀ j ∈ S.1, 0 ≤ metricInChart g (c j) (blockMean (nestedBlock 𝒮 j) r.1)
        (screenProjection 𝒮 S.1 (r.2 S) j) (screenProjection 𝒮 S.1 (r.2 S) j) := fun j _ => by
      by_cases h0 : screenProjection 𝒮 S.1 (r.2 S) j = 0
      · rw [h0]
        simpa using (metricInChart_smul_left (g := g) (x₀ := c j)
          (blockMean (nestedBlock 𝒮 j) r.1) 0 0 0).ge
      · exact (metricInChart_self_pos (mem_iInter.1 hr.2 j) h0).le
    obtain ⟨j, hj, hj0⟩ : ∃ j ∈ S.1, screenProjection 𝒮 S.1 (r.2 S) j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact (hnpos S r hr).ne' (Finset.sum_eq_zero fun j hj => by
        rw [hall j hj, norm_zero, zero_pow two_ne_zero])
    exact Finset.sum_pos' hle ⟨j, hj, metricInChart_self_pos (mem_iInter.1 hr.2 j) hj0⟩
  obtain ⟨σ, hσ, hσpos, hσeq⟩ := exists_scaleProduct_eq h.nested
    (fun S hS => Finset.card_pos.1 (lt_of_lt_of_le two_pos (h.two_le_card S hS)))
    (ρ := fun S r => √(n S r) / √(l S r)) (N := N)
    (fun S => ((hn S).contDiffOn.sqrt fun r hr => (hnpos S r hr).ne').div
      ((hl S).sqrt fun r hr => (hlpos S r hr).ne') fun r hr => (Real.sqrt_pos.2 (hlpos S r hr)).ne')
    fun S r hr => div_pos (Real.sqrt_pos.2 (hnpos S r hr)) (Real.sqrt_pos.2 (hlpos S r hr))
  refine ⟨N, σ, hN, ⟨mem_iInter.2 fun S => ?_, mem_iInter.2 fun j => ?_⟩, hσ, hσpos,
    fun r hr t S i => ?_⟩
  · show ∑ j ∈ S.1, ‖screenProjection 𝒮 S.1 (u S) j‖ ^ 2 ≠ 0
    rw [screenProjection_screen h S, h.norm_eq_one S]
    exact one_ne_zero
  · show blockMean (nestedBlock 𝒮 j) p ∈ (extChartAt (𝓡 3) (c j)).target
    rw [blockMean_nestedBlock hp]
    exact hpc j
  · have h1 : √(n S r) ≠ 0 := (Real.sqrt_pos.2 (hnpos S r hr)).ne'
    rw [scaleProduct_mul, hσeq S r hr]
    show (scaleProduct t S * (√(n S r) / √(l S r))) • (√(n S r))⁻¹ • _ =
      scaleProduct t S • (√(l S r))⁻¹ • _
    rw [smul_smul, smul_smul]
    congr 1
    field_simp

variable (g) in
/-- The configuration with parameters `q` in the coordinates of a map `e` like the exponential map
of the metric `g`: the centres of the blocks and the screens are given in the charts at `c`, the
screens are normalised with `g`, and `e` moves the centres by the scaled screens. -/
def exponentialCoordinates (e : TangentBundle (𝓡 3) M → M) (c : Fin m → M)
    (q : StratumParameters 𝒮) (i : Fin m) : M :=
  e (chartVector (c i) (blockMean (nestedBlock 𝒮 i) q.1)
    (∑ S : ↥𝒮, scaleProduct q.2.2 S • (metricLength g c (q.1, q.2.1) S)⁻¹ •
      screenProjection 𝒮 S.1 (q.2.1 S) i))

variable [T2Space M] {ι : Type*} [Finite ι]
  {F : (x : Fin m → M) → (ι → (i : Fin m) → TangentSpace (𝓡 3) (x i)) → ℝ}
  {e : TangentBundle (𝓡 3) M → M} {c : Fin m → M}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] in
theorem tendsto_centre_tail (h : IsStratumPoint 𝒮 x u) {p : Fin m → E3}
    (hp : ∀ S ∈ 𝒮, ∀ i ∈ S, ∀ j ∈ S, p i = p j) (i : Fin m) :
    Tendsto (fun q : StratumParameters 𝒮 => (blockMean (nestedBlock 𝒮 i) q.1, tail q i))
      (𝓝 (p, u, 0)) (𝓝 (p i, 0)) := by
  have h1 := (((contDiff_blockMean (nestedBlock 𝒮 i)).comp contDiff_fst).continuous.continuousAt
    (x := ((p, u, 0) : StratumParameters 𝒮))).prodMk ((contDiffOn_tail i).continuousOn.continuousAt
      (isOpen_screenDomain.mem_nhds (mem_screenDomain h p 0)))
  rwa [ContinuousAt, Function.comp_apply, blockMean_nestedBlock hp, tail_zero] at h1

omit [T2Space M] in
/-- The coordinates of an exponential map are those for the lengths of the charts after a change of
the scales. -/
theorem exponentialCoordinates_eq {σ : ↥𝒮 → (Fin m → E3) × (↥𝒮 → Fin m → E3) → ℝ}
    {q : StratumParameters 𝒮} (hσ : ∀ t S i,
      scaleProduct (fun T => t T * σ T (q.1, q.2.1)) S • normalisedScreen 𝒮 S.1 (q.2.1 S) i =
        scaleProduct t S • (metricLength g c (q.1, q.2.1) S)⁻¹ •
          screenProjection 𝒮 S.1 (q.2.1 S) i) (i : Fin m) :
    exponentialCoordinates g e c q i = e (chartVector (c i) (blockMean (nestedBlock 𝒮 i) q.1)
      (tail (q.1, q.2.1, fun S => q.2.2 S * σ S (q.1, q.2.1)) i)) :=
  congrArg (fun v => e (chartVector (c i) (blockMean (nestedBlock 𝒮 i) q.1) v))
    (Finset.sum_congr rfl fun S _ => (hσ q.2.2 S i).symm)

section

variable (he : ∀ p : M, ∀ᶠ v in 𝓝 (⟨p, 0⟩ : TangentBundle (𝓡 3) M),
    ContMDiffAt (𝓡 3).tangent (𝓡 3) ∞ e v)
  (he₀ : ∀ p : M, e ⟨p, 0⟩ = p)
  (he₁ : ∀ (p : M) (v : E3), mfderiv 𝓘(ℝ, E3) (𝓡 3) (fun w : E3 => e ⟨p, w⟩) 0 v = v)
  (h : IsStratumPoint 𝒮 x u) (hc : ∀ i, x i ∈ (chartAt E3 (c i)).source)
  (hceq : ∀ i j, x i = x j → c i = c j)
include he he₀ he₁ h hc hceq

omit [T2Space M] in
variable (g) in
/-- The coordinates of an exponential map through those of the charts. -/
theorem exists_exponentialCoordinates_eq :
    ∃ (Φ : StratumParameters 𝒮 → StratumParameters 𝒮) (u' : ↥𝒮 → Fin m → E3),
      IsStratumPoint 𝒮 x u' ∧
      Φ (fun i => extChartAt (𝓡 3) (c i) (x i), u, 0) =
        (fun i => extChartAt (𝓡 3) (c i) (x i), u', 0) ∧
      ∀ᶠ q in 𝓝 ((fun i => extChartAt (𝓡 3) (c i) (x i), u, 0) : StratumParameters 𝒮),
        ContDiffAt ℝ ∞ Φ q ∧ exponentialCoordinates g e c q = stratumCoordinates c (Φ q) ∧
          ((∀ S, 0 < q.2.2 S) → ∀ S, 0 < (Φ q).2.2 S) := by
  have hsrc : ∀ i, x i ∈ (extChartAt (𝓡 3) (c i)).source := fun i => by
    rw [extChartAt_source]
    exact hc i
  have hx : ∀ S ∈ 𝒮, ∀ i ∈ S, ∀ j ∈ S, x i = x j := fun S hS i hi j hj =>
    (h.eq_iff i j).2 (Or.inr ⟨S, hS, hi, hj⟩)
  set p : Fin m → E3 := fun i => extChartAt (𝓡 3) (c i) (x i)
  have hp : ∀ S ∈ 𝒮, ∀ i ∈ S, ∀ j ∈ S, p i = p j := fun S hS i hi j hj => by
    simp only [p, hceq i j (hx S hS i hi j hj), hx S hS i hi j hj]
  obtain ⟨N, Ψ, u', hN, hqN, hΨ, hu', hΨ₀, hΨpos, hΨeq⟩ := exists_parameters_of_isExponentialNear h
    hp (fun i => isExponentialNear_chart he he₀ he₁ (hsrc i))
    (fun S hS i hi j hj => by rw [hceq i j (hx S hS i hi j hj)])
  obtain ⟨N', σ, hN', hpN', hσ, hσpos, hσeq⟩ := exists_scales_metricLength (g := g) h hp
    fun i => (extChartAt (𝓡 3) (c i)).map_source (hsrc i)
  set q₀ : StratumParameters 𝒮 := (p, u, 0)
  let Θ : StratumParameters 𝒮 → StratumParameters 𝒮 := fun q =>
    (q.1, q.2.1, fun S => q.2.2 S * σ S (q.1, q.2.1))
  have hΘ₀ : Θ q₀ = q₀ := Prod.ext rfl (Prod.ext rfl (funext fun S => zero_mul _))
  have hpos : ∀ᶠ q : StratumParameters 𝒮 in 𝓝 q₀, (q.1, q.2.1) ∈ N' :=
    (hN'.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).mem_nhds hpN'
  have hΘ : ∀ᶠ q in 𝓝 q₀, ContDiffAt ℝ ∞ Θ q := hpos.mono fun q hq =>
    contDiffAt_fst.prodMk ((contDiff_fst.comp contDiff_snd).contDiffAt.prodMk
      (contDiffAt_pi.2 fun S => (((contDiff_apply ℝ ℝ S).comp
        (contDiff_snd.comp contDiff_snd)).contDiffAt).mul (((hσ S).contDiffAt
          (hN'.mem_nhds hq)).comp q (contDiff_fst.prodMk
            (contDiff_fst.comp contDiff_snd)).contDiffAt)))
  have htend : Tendsto Θ (𝓝 q₀) (𝓝 q₀) := by
    have h1 := hΘ.self_of_nhds.continuousAt
    rwa [ContinuousAt, hΘ₀] at h1
  have hmem := eventually_all.2 fun i => (((tendsto_centre_tail h hp i).comp htend).eventually
    (eventually_exponential_mem_source he he₀ (hsrc i)))
  refine ⟨Ψ ∘ Θ, u', hu', by rw [Function.comp_apply, hΘ₀, hΨ₀], ?_⟩
  filter_upwards [hpos, hΘ, htend.eventually (hN.eventually_mem hqN), hmem] with q hqN' hqΘ hqN hq
  refine ⟨(hΨ.contDiffAt (hN.mem_nhds hqN)).comp q hqΘ, funext fun i => ?_, fun hq' =>
    hΨpos (Θ q) hqN fun S => mul_pos (hq' S) (hσpos S _ hqN')⟩
  rw [exponentialCoordinates_eq (hσeq _ hqN') i]
  exact ((congrArg (extChartAt (𝓡 3) (c i)).symm (hΨeq (Θ q) hqN i)).trans
    ((extChartAt (𝓡 3) (c i)).left_inv (hq i))).symm

omit [T2Space M] in
variable (g) in
/-- The coordinates of the charts through those of an exponential map. -/
theorem exists_stratumCoordinates_eq :
    ∃ (Φ : StratumParameters 𝒮 → StratumParameters 𝒮) (u' : ↥𝒮 → Fin m → E3),
      IsStratumPoint 𝒮 x u' ∧
      Φ (fun i => extChartAt (𝓡 3) (c i) (x i), u, 0) =
        (fun i => extChartAt (𝓡 3) (c i) (x i), u', 0) ∧
      ∀ᶠ q in 𝓝 ((fun i => extChartAt (𝓡 3) (c i) (x i), u, 0) : StratumParameters 𝒮),
        ContDiffAt ℝ ∞ Φ q ∧ stratumCoordinates c q = exponentialCoordinates g e c (Φ q) ∧
          ((∀ S, 0 < q.2.2 S) → ∀ S, 0 < (Φ q).2.2 S) := by
  have hsrc : ∀ i, x i ∈ (extChartAt (𝓡 3) (c i)).source := fun i => by
    rw [extChartAt_source]
    exact hc i
  have hx : ∀ S ∈ 𝒮, ∀ i ∈ S, ∀ j ∈ S, x i = x j := fun S hS i hi j hj =>
    (h.eq_iff i j).2 (Or.inr ⟨S, hS, hi, hj⟩)
  set p : Fin m → E3 := fun i => extChartAt (𝓡 3) (c i) (x i)
  have hp : ∀ S ∈ 𝒮, ∀ i ∈ S, ∀ j ∈ S, p i = p j := fun S hS i hi j hj => by
    simp only [p, hceq i j (hx S hS i hi j hj), hx S hS i hi j hj]
  obtain ⟨N, Ψ, u', hN, hqN, hΨ, hu', hΨ₀, hΨpos, hΨeq⟩ := exists_isExponentialNear_parameters h
    hp (fun i => isExponentialNear_chart he he₀ he₁ (hsrc i))
    (fun S hS i hi j hj => by rw [hceq i j (hx S hS i hi j hj)])
  obtain ⟨N', σ, hN', hpN', hσ, hσpos, hσeq⟩ := exists_scales_metricLength (g := g) hu' hp
    fun i => (extChartAt (𝓡 3) (c i)).map_source (hsrc i)
  let Θ : StratumParameters 𝒮 → StratumParameters 𝒮 := fun q =>
    (q.1, q.2.1, fun S => q.2.2 S / σ S (q.1, q.2.1))
  have hpos : ∀ᶠ q : StratumParameters 𝒮 in 𝓝 (p, u', 0), (q.1, q.2.1) ∈ N' :=
    (hN'.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).mem_nhds hpN'
  have hΘ : ∀ᶠ q in 𝓝 (p, u', 0), ContDiffAt ℝ ∞ Θ q := hpos.mono fun q hq =>
    contDiffAt_fst.prodMk ((contDiff_fst.comp contDiff_snd).contDiffAt.prodMk
      (contDiffAt_pi.2 fun S => (((contDiff_apply ℝ ℝ S).comp
        (contDiff_snd.comp contDiff_snd)).contDiffAt).div (((hσ S).contDiffAt
          (hN'.mem_nhds hq)).comp q (contDiff_fst.prodMk
            (contDiff_fst.comp contDiff_snd)).contDiffAt) (hσpos S _ hq).ne'))
  have htend : Tendsto Ψ (𝓝 (p, u, 0)) (𝓝 (p, u', 0)) := by
    have h1 := (hΨ.contDiffAt (hN.mem_nhds hqN)).continuousAt
    rwa [ContinuousAt, hΨ₀] at h1
  have hmem := eventually_all.2 fun i => (((tendsto_centre_tail hu' hp i).comp htend).eventually
    (eventually_exponential_mem_source he he₀ (hsrc i)))
  refine ⟨Θ ∘ Ψ, u', hu', ?_, ?_⟩
  · rw [Function.comp_apply, hΨ₀]
    exact Prod.ext rfl (Prod.ext rfl (funext fun S => zero_div _))
  filter_upwards [hN.eventually_mem hqN, htend.eventually (hpos.and hΘ), hmem] with q hqN hqΘ hq
  refine ⟨hqΘ.2.comp q (hΨ.contDiffAt (hN.mem_nhds hqN)), funext fun i => ?_, fun hq' S =>
    div_pos (hΨpos q hqN hq' S) (hσpos S _ hqΘ.1)⟩
  have h1 : (fun S => (Θ (Ψ q)).2.2 S * σ S ((Ψ q).1, (Ψ q).2.1)) = (Ψ q).2.2 :=
    funext fun S => div_mul_cancel₀ _ (hσpos S _ hqΘ.1).ne'
  refine ((congrArg (extChartAt (𝓡 3) (c i)).symm (hΨeq q hqN i)).trans
    ((extChartAt (𝓡 3) (c i)).left_inv (hq i))).trans (Eq.trans ?_
      (exponentialCoordinates_eq (q := Θ (Ψ q)) (hσeq _ hqΘ.1) i).symm)
  exact congrArg (fun t => e (chartVector (c i) (blockMean (nestedBlock 𝒮 i) (Ψ q).1)
    (tail ((Ψ q).1, (Ψ q).2.1, t) i))) h1.symm

end

/-- The map `e` is like the exponential map of a metric: it is smooth near the zero vectors, and the
zero vector at each point is sent to this point, with the identity as derivative. -/
structure IsLocalAddition (e : TangentBundle (𝓡 3) M → M) : Prop where
  /-- The map is smooth near the zero vectors. -/
  contMDiffAt : ∀ p : M, ∀ᶠ v in 𝓝 (⟨p, 0⟩ : TangentBundle (𝓡 3) M),
    ContMDiffAt (𝓡 3).tangent (𝓡 3) ∞ e v
  /-- The zero vector at `p` is sent to `p`. -/
  apply_zero : ∀ p : M, e ⟨p, 0⟩ = p
  /-- The derivative on the tangent space at its zero vector is the identity. -/
  mfderiv_zero : ∀ (p : M) (v : E3),
    mfderiv 𝓘(ℝ, E3) (𝓡 3) (fun w : E3 => e ⟨p, w⟩) 0 v = v

/-- Around each point of each stratum the form `F` extends in the coordinates by the metric `g` and
the map `e`. -/
def ExtendsInMetric
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : M => TangentSpace (𝓡 3) x))
    (e : TangentBundle (𝓡 3) M → M)
    (F : (x : Fin m → M) → (ι → (i : Fin m) → TangentSpace (𝓡 3) (x i)) → ℝ) : Prop :=
  ∀ (𝒮 : Finset (Finset (Fin m))) (x : Fin m → M) (u : ↥𝒮 → Fin m → E3), IsStratumPoint 𝒮 x u →
    ∀ c : Fin m → M, (∀ i, x i ∈ (chartAt E3 (c i)).source) → (∀ i j, x i = x j → c i = c j) →
      ExtendsAlong F (exponentialCoordinates g e c) (fun i => extChartAt (𝓡 3) (c i) (x i), u, 0)

/-- **The extension does not depend on the metric.**  Let `g` be a Riemannian metric and `e` its
exponential map, or a map like it.  A form on configurations extends to the compactification exactly
when it extends in the coordinates by `g` and `e` around each point of each stratum. -/
theorem extendsToCompactification_iff_extendsInMetric
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : M => TangentSpace (𝓡 3) x))
    (he : IsLocalAddition e)
    (hF : ∀ x : Fin m → M, Function.Injective x →
      ∃ η : ((i : Fin m) → TangentSpace (𝓡 3) (x i)) [⋀^ι]→ₗ[ℝ] ℝ, ∀ w, F x w = η w) :
    ExtendsToCompactification F ↔ ExtendsInMetric g e F := by
  obtain ⟨he, he₀, he₁⟩ := he
  refine (and_iff_right hF).trans
    ⟨fun H 𝒮 x u h c hc hceq => ?_, fun H 𝒮 x u h c hc hceq => ?_⟩
  · obtain ⟨Φ, u', hu', hΦ₀, hΦ⟩ := exists_exponentialCoordinates_eq g he he₀ he₁ h hc hceq
    refine ExtendsAlong.comp hF (Y' := stratumCoordinates c) (Ψ := Φ) ?_
      (hΦ.mono fun q hq => hq.1) (hΦ.mono fun q hq => hq.2.1) (hΦ.mono fun q hq => hq.2.2) ?_ ?_
    · rw [hΦ₀]
      exact H 𝒮 x u' hu' c hc hceq
    · rw [hΦ₀]
      exact eventually_injective_stratumCoordinates hu' hc hceq
    · rw [hΦ₀]
      exact eventually_mdifferentiableAt_stratumCoordinates hu' hc hceq
  · obtain ⟨Φ, u', hu', hΦ₀, hΦ⟩ := exists_stratumCoordinates_eq g he he₀ he₁ h hc hceq
    obtain ⟨Φ', u'', hu'', hΦ'₀, hΦ'⟩ := exists_exponentialCoordinates_eq g he he₀ he₁ hu' hc hceq
    have htend : Tendsto Φ' (𝓝 (fun i => extChartAt (𝓡 3) (c i) (x i), u', 0))
        (𝓝 (fun i => extChartAt (𝓡 3) (c i) (x i), u'', 0)) := by
      have h1 := hΦ'.self_of_nhds.1.continuousAt
      rwa [ContinuousAt, hΦ'₀] at h1
    refine ExtendsAlong.comp hF (Y' := exponentialCoordinates g e c) (Ψ := Φ) ?_
      (hΦ.mono fun q hq => hq.1) (hΦ.mono fun q hq => hq.2.1) (hΦ.mono fun q hq => hq.2.2) ?_ ?_
    · rw [hΦ₀]
      exact H 𝒮 x u' hu' c hc hceq
    · rw [hΦ₀]
      filter_upwards [hΦ', htend.eventually
        (eventually_injective_stratumCoordinates hu'' hc hceq)] with q hq hinj hpos
      rw [hq.2.1]
      exact hinj (hq.2.2 hpos)
    · rw [hΦ₀]
      filter_upwards [eventually_eventually_nhds.2 hΦ', htend.eventually
        (eventually_mdifferentiableAt_stratumCoordinates hu'' hc hceq)] with q hq hdq i
      exact ((hdq i).comp q
        (hq.self_of_nhds.1.differentiableAt (by simp)).mdifferentiableAt).congr_of_eventuallyEq
          (hq.mono fun q' hq' => congrFun hq'.2.1 i)

end FurtherNotions.StratumCoordinates

end
