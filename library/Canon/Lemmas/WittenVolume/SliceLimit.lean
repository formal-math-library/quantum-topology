/-
The limit of averages against an approximate unit near a slice.
-/
import Canon.Lemmas.WittenVolume.OrbitMass
import Canon.Lemmas.WittenVolume.SliceIntegral

/-!
# The local limit near a slice

Let `ψ` be a continuous invariant function supported among the conjugates of a slice and `χ` an
approximate unit of class functions.  The integrals of `ψ x * χ i (relator x)` tend to the
integral of `ψ` over the slice `u ↦ τ (u, 0)` with its density, multiplied by a power of the
constant of the exponential chart and divided by the order of the centre.

## Main statements

* `WittenVolume.tendsto_setIntegral_expCoord`: approximate units in exponential coordinates.
* `WittenVolume.Slice.exists_conj_of_relator_eq_one`: the slice at `w = 0` meets every orbit of
  the representations near the tuple.
* `WittenVolume.Slice.tendsto_integral`: the local limit.
-/

open Filter Topology MeasureTheory NormedSpace Matrix
open scoped ContDiff ENNReal

namespace WittenVolume

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
  {ι : G →* 𝔸} (hι : Continuous ι) (hinj : Function.Injective ι)
  {𝔤 : Submodule ℝ 𝔸} (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι))
  {ν : Type*} [Fintype ν] (bs : Module.Basis ν ℝ 𝔤)
  {ec : (ν → ℝ) → G} (hec : ∀ w, ι (ec w) = exp (ofCoordCLM bs w))
  {U₀ : Set (ν → ℝ)} {c : ℝ≥0∞}

omit [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
include hι hinj h𝔤 hec in
/-- The exponential of a neighbourhood of `0` is a neighbourhood of `1`. -/
theorem image_expCoord_mem_nhds {V : Set (ν → ℝ)} (hV : V ∈ 𝓝 0) : ec '' V ∈ 𝓝 (1 : G) := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  obtain ⟨O, U, lg, hO, h1, -, hU0, hlg, hleft, hright⟩ := exists_smoothLog hι hinj h𝔤 bs hec
  have hlg1 : lg (ι 1) = 0 := by
    have h := (hleft 0 hU0).2
    rwa [map_zero, exp_zero, ← map_one ι] at h
  have hO1 : ι ⁻¹' O ∈ 𝓝 (1 : G) := hι.continuousAt.preimage_mem_nhds
    (hO.mem_nhds (by rwa [map_one]))
  have hcont : ContinuousAt (fun z => lg (ι z)) (1 : G) :=
    ContinuousAt.comp (hlg.continuousOn.continuousAt (hO.mem_nhds (by rwa [map_one])))
      hι.continuousAt
  refine mem_of_superset (inter_mem hO1 (hcont.preimage_mem_nhds (hlg1.symm ▸ hV))) ?_
  rintro z ⟨hz, hzV⟩
  exact ⟨_, hzV, (hright z hz).2⟩

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [IsProbabilityMeasure μ]
  [SecondCountableTopology G] in
/-- The Haar integral over the image of a set of coordinates. -/
theorem setIntegral_image_expCoord (hec : Continuous ec) (hU₀i : Set.InjOn ec U₀)
    (hμ : μ.restrict (ec '' U₀) = c • Measure.map ec ((volume.restrict U₀).withDensity
      fun w => ENNReal.ofReal (coordDensity bs w)))
    {W : Set (ν → ℝ)} (hW : MeasurableSet W) (hWU : W ⊆ U₀) {f : G → ℝ} (hf : Continuous f) :
    ∫ z in ec '' W, f z ∂μ = c.toReal * ∫ w in W, f (ec w) * coordDensity bs w := by
  have himg : MeasurableSet (ec '' W) :=
    hW.image_of_continuousOn_injOn hec.continuousOn (hU₀i.mono hWU)
  have hpre : ec ⁻¹' (ec '' W) ∩ U₀ = W := Set.Subset.antisymm
    (fun w ⟨⟨w', hw', h⟩, hw⟩ => hU₀i (hWU hw') hw h ▸ hw')
    fun w hw => ⟨Set.mem_image_of_mem _ hw, hWU hw⟩
  have h : μ.restrict (ec '' W) = c • Measure.map ec ((volume.restrict W).withDensity
      fun w => ENNReal.ofReal (coordDensity bs w)) := by
    rw [← Set.inter_eq_left.2 (Set.image_mono hWU), ← Measure.restrict_restrict himg, hμ,
      Measure.restrict_smul, Measure.restrict_map hec.measurable himg,
      restrict_withDensity (hec.measurable himg),
      Measure.restrict_restrict (hec.measurable himg), hpre]
  rw [h, integral_smul_measure, integral_map hec.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul
      (continuous_coordDensity bs).measurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top),
    smul_eq_mul]
  congr 1
  refine integral_congr_ae (.of_forall fun w => ?_)
  simp only [ENNReal.toReal_ofReal (coordDensity_nonneg bs w), smul_eq_mul, mul_comm]

include hι hinj h𝔤 hec in
omit [IsTopologicalGroup G] [SecondCountableTopology G] [IsProbabilityMeasure μ]
  [μ.IsHaarMeasure] in
/-- **Approximate units in exponential coordinates.** -/
theorem tendsto_setIntegral_expCoord (hU₀i : Set.InjOn ec U₀) (hc0 : c ≠ 0) (hc : c ≠ ⊤)
    (hμ : μ.restrict (ec '' U₀) = c • Measure.map ec ((volume.restrict U₀).withDensity
      fun w => ENNReal.ofReal (coordDensity bs w)))
    {W : Set (ν → ℝ)} (hW : IsOpen W) (hW0 : (0 : ν → ℝ) ∈ W) (hWU : W ⊆ U₀)
    (hWfin : volume W ≠ ⊤) {f : (ν → ℝ) → ℝ}
    (hfm : AEStronglyMeasurable f (volume.restrict W)) {M : ℝ} (hfM : ∀ w ∈ W, |f w| ≤ M)
    (hf : ContinuousAt f 0) {α : Type*} {l : Filter α} {χ : α → G → ℝ}
    (hχ : IsApproxUnit l μ χ) :
    Tendsto (fun i => ∫ w in W, χ i (ec w) * f w) l (𝓝 (f 0 / c.toReal)) := by
  have hecc : Continuous ec := continuous_expCoord hι hinj bs hec
  have hcR : 0 < c.toReal := ENNReal.toReal_pos hc0 hc
  set j := coordDensity bs
  have hjc : Continuous j := continuous_coordDensity bs
  have hj0 : j 0 = 1 := coordDensity_zero bs
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set η := ε * c.toReal / 2 with hη
  have hη0 : 0 < η := by positivity
  have hnear : ∀ᶠ w in 𝓝 (0 : ν → ℝ), |f w - f 0 * j w| ≤ η * j w := by
    have h₁ : Tendsto (fun w => |f w - f 0 * j w| - η * j w) (𝓝 0) (𝓝 (-η)) := by
      have h := (show ContinuousAt (fun w => |f w - f 0 * j w| - η * j w) 0 by fun_prop).tendsto
      simpa [hj0] using h
    exact (h₁.eventually (gt_mem_nhds (neg_lt_zero.2 hη0))).mono fun w hw => by linarith
  obtain ⟨W', hW'sub, hW'o, hW'0⟩ :=
    mem_nhds_iff.1 (inter_mem (hW.mem_nhds hW0) hnear)
  have hW'W : W' ⊆ W := fun w hw => (hW'sub hw).1
  have hne : IsFiniteMeasure (volume.restrict W : Measure (ν → ℝ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hWfin.lt_top⟩
  obtain ⟨Cj, hCj⟩ : ∃ Cj, ∀ w ∈ W', |f w - f 0 * j w| ≤ Cj * j w :=
    ⟨η, fun w hw => (hW'sub hw).2⟩
  filter_upwards [hχ.eventually_eq_zero _
    (image_expCoord_mem_nhds hι hinj h𝔤 bs hec (hW'o.mem_nhds hW'0))] with i hi
  have hvan : ∀ w ∈ W, w ∉ W' → χ i (ec w) = 0 := fun w hw hw' =>
    hi _ fun ⟨w', hw'', h⟩ => hw' (hU₀i (hWU (hW'W hw'')) (hWU hw) h ▸ hw'')
  -- the normalisation
  have hone : ∫ w in W', χ i (ec w) * j w = 1 / c.toReal := by
    have h := setIntegral_image_expCoord μ bs hecc hU₀i hμ hW'o.measurableSet (hW'W.trans hWU)
      (hχ.continuous i)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hi, hχ.integral_eq_one i] at h
    rw [h, mul_div_cancel_left₀ _ hcR.ne']
  have hχc : Continuous fun w => χ i (ec w) := (hχ.continuous i).comp hecc
  obtain ⟨Cχ, hCχ⟩ := isCompact_univ.exists_bound_of_continuousOn (hχ.continuous i).continuousOn
  have hfint : IntegrableOn (fun w => χ i (ec w) * f w) W' volume := by
    refine IntegrableOn.mono_set ?_ hW'W
    refine Integrable.of_bound (hχc.aestronglyMeasurable.mul hfm) (Cχ * M) ?_
    refine (ae_restrict_mem hW.measurableSet).mono fun w hw => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hCχ _ trivial) (hfM w hw) (abs_nonneg _)
      ((norm_nonneg _).trans (hCχ (ec w) trivial))
  have hjint : IntegrableOn (fun w => χ i (ec w) * j w) W' volume := by
    by_contra h
    rw [integral_undef h] at hone
    exact (one_div_pos.2 hcR).ne hone
  have hW : ∫ w in W, χ i (ec w) * f w = ∫ w in W', χ i (ec w) * f w :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hW.measurableSet hW'W
      fun w hw => by rw [hvan w hw.1 hw.2, zero_mul]
  rw [Real.dist_eq, hW]
  have hdiff : (∫ w in W', χ i (ec w) * f w) - f 0 / c.toReal =
      ∫ w in W', (χ i (ec w) * f w - f 0 * (χ i (ec w) * j w)) := by
    rw [integral_sub hfint (hjint.const_mul _), integral_const_mul, hone, mul_one_div]
  rw [hdiff, ← Real.norm_eq_abs]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hjint.const_mul η) ?_) ?_
  · refine (ae_restrict_mem hW'o.measurableSet).mono fun w hw => ?_
    rw [Real.norm_eq_abs, show χ i (ec w) * f w - f 0 * (χ i (ec w) * j w) =
      χ i (ec w) * (f w - f 0 * j w) by ring, abs_mul, abs_of_nonneg (hχ.nonneg i _),
      mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hW'sub hw).2 (hχ.nonneg i _)
  · rw [integral_const_mul, hone, hη, mul_one_div, div_div]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hε hcR]

variable {g : ℕ} {κ : Type*} [Fintype κ] {x₀ : Fin g × Fin 2 → G}

namespace Slice

variable (S : Slice x₀ ec U₀ ι κ) (e : (ν ⊕ κ) ⊕ ν ≃ (Fin g × Fin 2) × ν)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ 𝔸] in
include hec hinj in
/-- A tuple of the conjugates of the slice with relator `1` is a conjugate of a point of the
slice with `w = 0`. -/
theorem exists_conj_of_relator_eq_one (hU₀i : Set.InjOn ec U₀) {x : Fin g × Fin 2 → G}
    (hx : x ∈ S.orbitSet) (hrel : relator x g = 1) :
    ∃ k : G, ∃ u ∈ S.Bu, ∀ i, x i = k * S.τ u 0 i * k⁻¹ := by
  obtain ⟨k, q, hq, hxq⟩ := hx
  refine ⟨k, q.1, hq.1, ?_⟩
  suffices h : q.2 = 0 by intro i; rw [hxq i, h]
  rw [funext hxq, relator_conj, S.relator_τ q.1 hq.1 q.2 hq.2, conj_eq_one_iff] at hrel
  refine hU₀i (S.Bw_subset hq.2) (S.Bw_subset S.zero_mem_Bw) (hinj ?_)
  rw [hrel, hec 0, map_zero, exp_zero, map_one]

omit [FiniteDimensional ℝ 𝔸] [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
include hι hinj in
/-- A function supported among the conjugates of the slice is continuous along it. -/
theorem continuousOn_comp_τ {ψ : (Fin g × Fin 2 → G) → ℝ} (hψ : Continuous ψ) :
    ContinuousOn (fun q : (κ → ℝ) × (ν → ℝ) => ψ (S.τ q.1 q.2)) (S.Bu ×ˢ S.Bw) :=
  hψ.comp_continuousOn (S.continuousOn_τ (hι.isClosedEmbedding hinj).isInducing)

include hι hinj h𝔤 hec in
/-- **The local limit.**  The averages of an invariant continuous function supported among the
conjugates of the slice against an approximate unit of class functions at the relator tend to the
integral over the slice at `w = 0`. -/
theorem tendsto_integral (hU₀ : IsOpen U₀) (hU₀i : Set.InjOn ec U₀) (himg : IsOpen (ec '' U₀))
    (hc0 : c ≠ 0) (hc : c ≠ ⊤)
    (hμ : μ.restrict (ec '' U₀) = c • Measure.map ec ((volume.restrict U₀).withDensity
      fun w => ENNReal.ofReal (coordDensity bs w)))
    [Finite (Subgroup.center G)] {ψ : (Fin g × Fin 2 → G) → ℝ} (hψ : Continuous ψ)
    (hψinv : ∀ (k : G) x, ψ (fun i => k * x i * k⁻¹) = ψ x)
    (hψS : tsupport ψ ⊆ S.orbitSet) {α : Type*} {l : Filter α} {χ : α → G → ℝ}
    (hχ : IsApproxUnit l μ χ) (hχinv : ∀ i a z, χ i (a * z * a⁻¹) = χ i z) :
    IntegrableOn (fun u => ψ (S.τ u 0) * S.jac bs e (0, u, 0)) S.Bu ∧
      Tendsto (fun i => ∫ x, ψ x * χ i (relator x g) ∂Measure.pi (fun _ => μ)) l
        (𝓝 (c.toReal ^ (2 * g) / ((Nat.card (Subgroup.center G) : ℝ) * c.toReal ^ 2) *
          ∫ u in S.Bu, ψ (S.τ u 0) * S.jac bs e (0, u, 0))) := by
  classical
  have hecc : Continuous ec := continuous_expCoord hι hinj bs hec
  have hιi := (hι.isClosedEmbedding hinj).isInducing
  obtain ⟨K, hK, hBK, hjc⟩ := S.exists_compact_jac bs e
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hjc
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hψ.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x₀ trivial)
  set Bq := S.Bu ×ˢ S.Bw with hBq
  have hBqo : IsOpen Bq := S.isOpen_Bu.prod S.isOpen_Bw
  set Φ := fun q : (κ → ℝ) × (ν → ℝ) => ψ (S.τ q.1 q.2) * S.jac bs e (0, q) with hΦ
  have hΦc : ContinuousOn Φ Bq := (S.continuousOn_comp_τ hι hinj hψ).mul
    (hjc.comp (Continuous.prodMk_right 0).continuousOn fun q hq => hBK ⟨S.zero_mem_B, hq⟩)
  have hΦb : ∀ q ∈ Bq, ‖Φ q‖ ≤ M * C := fun q hq => by
    rw [hΦ, norm_mul]
    exact mul_le_mul (hM _ trivial) (hC _ (hBK ⟨S.zero_mem_B, hq⟩)) (norm_nonneg _) hM0
  have hKu : IsCompact ((fun p : (ν → ℝ) × (κ → ℝ) × (ν → ℝ) => p.2.1) '' K) :=
    hK.image (by fun_prop)
  have hBufin : volume S.Bu < ⊤ := lt_of_le_of_lt
    (measure_mono fun u hu =>
      show u ∈ _ '' K from ⟨(0, u, 0), hBK ⟨S.zero_mem_B, hu, S.zero_mem_Bw⟩, rfl⟩)
    hKu.measure_lt_top
  have hBwfin : volume S.Bw < ⊤ := lt_of_le_of_lt
    (measure_mono fun w hw =>
      show w ∈ _ '' K from ⟨(0, 0, w), hBK ⟨S.zero_mem_B, S.zero_mem_Bu, hw⟩, rfl⟩)
    ((hK.image (show Continuous fun p : (ν → ℝ) × (κ → ℝ) × (ν → ℝ) => p.2.2 by fun_prop))
      |>.measure_lt_top)
  have : IsFiniteMeasure (volume.restrict S.Bu : Measure (κ → ℝ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hBufin⟩
  have hΦm : AEStronglyMeasurable Φ
      ((volume.restrict S.Bu).prod (volume.restrict S.Bw)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hΦc.aestronglyMeasurable hBqo.measurableSet
  set Gw := fun w => ∫ u in S.Bu, Φ (u, w) with hGw
  have hGm : AEStronglyMeasurable Gw (volume.restrict S.Bw) :=
    hΦm.prod_swap.integral_prod_right'
  have hsec : ∀ w ∈ S.Bw, AEStronglyMeasurable (fun u => Φ (u, w)) (volume.restrict S.Bu) :=
    fun w hw => (hΦc.comp (Continuous.prodMk_left w).continuousOn
      fun u hu => ⟨hu, hw⟩).aestronglyMeasurable S.isOpen_Bu.measurableSet
  have hsecb : ∀ w ∈ S.Bw, ∀ᵐ u ∂volume.restrict S.Bu, ‖Φ (u, w)‖ ≤ M * C := fun w hw =>
    (ae_restrict_mem S.isOpen_Bu.measurableSet).mono fun u hu => hΦb _ ⟨hu, hw⟩
  have hGb : ∀ w ∈ S.Bw, |Gw w| ≤ M * C * volume.real S.Bu := fun w hw =>
    norm_setIntegral_le_of_norm_le_const hBufin fun u hu => hΦb _ ⟨hu, hw⟩
  have hGc : ContinuousAt Gw 0 := by
    refine continuousAt_of_dominated (bound := fun _ => M * C) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [S.isOpen_Bw.mem_nhds S.zero_mem_Bw] with w hw using hsec w hw
    · filter_upwards [S.isOpen_Bw.mem_nhds S.zero_mem_Bw] with w hw using hsecb w hw
    · exact (ae_restrict_mem S.isOpen_Bu.measurableSet).mono fun u hu =>
        (hΦc.comp (Continuous.prodMk_right u).continuousOn
          fun w hw => ⟨hu, hw⟩).continuousAt (S.isOpen_Bw.mem_nhds S.zero_mem_Bw)
  refine ⟨Integrable.of_bound (hsec 0 S.zero_mem_Bw) (M * C) (hsecb 0 S.zero_mem_Bw), ?_⟩
  -- the averages in slice coordinates
  have hid : ∀ i, ∫ x, ψ x * χ i (relator x g) ∂Measure.pi (fun _ => μ) =
      c.toReal ^ (2 * g) / ((Nat.card (Subgroup.center G) : ℝ) * c.toReal) *
        ∫ w in S.Bw, χ i (ec w) * Gw w := by
    intro i
    obtain ⟨Cχ, hCχ⟩ := isCompact_univ.exists_bound_of_continuousOn (hχ.continuous i).continuousOn
    have hCχ0 : 0 ≤ Cχ := (norm_nonneg _).trans (hCχ 1 trivial)
    have hF : Continuous fun x => ψ x * χ i (relator x g) :=
      hψ.mul ((hχ.continuous i).comp (continuous_relator g))
    have h := S.integral_eq μ bs e hιi hU₀ hecc hU₀i himg hc hμ hF.measurable (M := M * Cχ)
      (fun x => by
        rw [abs_mul]
        exact mul_le_mul (hM x trivial) (hCχ _ trivial) (abs_nonneg _) hM0)
      (fun k x => by simp only [hψinv, relator_conj, hχinv])
      (fun x hx => by rw [image_eq_zero_of_notMem_tsupport fun h => hx (hψS h), zero_mul])
    have hfub : ∫ q in Bq, ψ (S.τ q.1 q.2) * χ i (relator (S.τ q.1 q.2) g) * S.jac bs e (0, q) =
        ∫ w in S.Bw, χ i (ec w) * Gw w := by
      rw [setIntegral_congr_fun hBqo.measurableSet (g := fun q => χ i (ec q.2) * Φ q)
        fun q hq => by
          rw [S.relator_τ q.1 hq.1 q.2 hq.2, hΦ]
          ring]
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm]
      · exact integral_congr_ae (.of_forall fun w => by simp only [hGw, integral_const_mul])
      · have : IsFiniteMeasure (volume.restrict S.Bw : Measure (ν → ℝ)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact hBwfin⟩
        refine Integrable.of_bound ((((hχ.continuous i).comp hecc).comp
          continuous_snd).aestronglyMeasurable.mul hΦm) (Cχ * (M * C)) ?_
        rw [Measure.prod_restrict]
        exact (ae_restrict_mem hBqo.measurableSet).mono fun q hq =>
          (norm_mul_le _ _).trans
            (mul_le_mul (hCχ _ trivial) (hΦb q hq) (norm_nonneg _) hCχ0)
    rw [hfub] at h
    have hcR : (0 : ℝ) < c.toReal := ENNReal.toReal_pos hc0 hc
    have hZ : (0 : ℝ) < Nat.card (Subgroup.center G) := Nat.cast_pos.2 Nat.card_pos
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity), ← h]
    ring
  simp only [hid]
  have hlim := tendsto_setIntegral_expCoord μ hι hinj h𝔤 bs hec hU₀i hc0 hc hμ S.isOpen_Bw
    S.zero_mem_Bw S.Bw_subset hBwfin.ne hGm hGb hGc hχ
  convert hlim.const_mul
    (c.toReal ^ (2 * g) / ((Nat.card (Subgroup.center G) : ℝ) * c.toReal)) using 2
  simp only [hGw, hΦ]
  ring

end Slice

end WittenVolume
