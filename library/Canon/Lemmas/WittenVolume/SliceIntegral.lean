/-
Integrals of invariant functions near a slice.
-/
import Canon.Lemmas.WittenVolume.SliceUnique

/-!
# Integrals of invariant functions near a slice

The integral of a function on tuples that is invariant under conjugation and vanishes outside
the conjugates of a slice is, up to a constant and the order of the centre, its integral over the
slice with the density of the slice chart at `ξ = 0`: the function may be multiplied by the
indicator of a small conjugation parameter, averaged over the group, and the parameter shrunk.

## Main statements

* `WittenVolume.Slice.lintegral_mul_eq`: the identity for a small set of conjugation parameters.
* `WittenVolume.Slice.integral_eq`: the integral formula.
-/

open Filter Topology MeasureTheory NormedSpace Matrix
open scoped ContDiff ENNReal

namespace WittenVolume

/-- If the integrals of a function that is continuous at a point over all small balls around the
point vanish, the function vanishes at the point. -/
theorem eq_zero_of_forall_setIntegral_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {f : E → ℝ} {x : E} (hf : ContinuousAt f x) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hint : IntegrableOn f (Metric.ball x r₀) μ)
    (h : ∀ r, 0 < r → r < r₀ → ∫ y in Metric.ball x r, f y ∂μ = 0) : f x = 0 := by
  by_contra hne
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hf (|f x| / 2) (by positivity)
  set r := min δ r₀ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hrδ : r < δ := by rw [hr]; have := min_le_left δ r₀; linarith
  have hrr₀ : r < r₀ := by rw [hr]; have := min_le_right δ r₀; linarith
  have hfin : μ (Metric.ball x r) < ⊤ := measure_ball_lt_top
  have hvol : 0 < μ.real (Metric.ball x r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos μ x hr0).ne' hfin.ne
  have hb : ‖∫ y in Metric.ball x r, (f y - f x) ∂μ‖ ≤ |f x| / 2 * μ.real (Metric.ball x r) :=
    norm_setIntegral_le_of_norm_le_const hfin fun y hy =>
      (hball ((Metric.mem_ball.1 hy).trans hrδ)).le
  rw [integral_sub (hint.mono_set (Metric.ball_subset_ball hrr₀.le))
    (integrableOn_const hfin.ne), h r hr0 hrr₀, setIntegral_const, zero_sub, norm_neg,
    norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hvol, mul_comm] at hb
  nlinarith [abs_pos.2 hne]

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
  {ι : G →* 𝔸} {𝔤 : Submodule ℝ 𝔸} {ν : Type*} [Fintype ν]
  (bs : Module.Basis ν ℝ 𝔤) {ec : (ν → ℝ) → G} {g : ℕ} {κ : Type*} [Fintype κ]
  {x₀ : Fin g × Fin 2 → G} {U₀ : Set (ν → ℝ)}

omit [T2Space G] [SecondCountableTopology G] [IsProbabilityMeasure μ] in
/-- Conjugation preserves the Haar measure. -/
theorem measurePreserving_conj (k : G) : MeasurePreserving (fun y => k * y * k⁻¹) μ μ := by
  have : μ.IsMulRightInvariant := ContinuousMap.isMulRightInvariant_of_isHaarMeasure μ
  exact (measurePreserving_mul_right μ k⁻¹).comp (measurePreserving_mul_left μ k)

omit [T2Space G] [SecondCountableTopology G] [IsProbabilityMeasure μ] in
/-- Conjugation of tuples preserves the product of the Haar measures. -/
theorem measurePreserving_conj_pi {I : Type*} [Fintype I] (k : G) :
    MeasurePreserving (fun (x : I → G) i => k * x i * k⁻¹) (Measure.pi fun _ => μ)
      (Measure.pi fun _ => μ) :=
  measurePreserving_pi _ _ fun _ => measurePreserving_conj μ k

namespace Slice

variable (S : Slice x₀ ec U₀ ι κ) (e : (ν ⊕ κ) ⊕ ν ≃ (Fin g × Fin 2) × ν)

/-- The density of the slice chart. -/
noncomputable def jac (p : (ν → ℝ) × (κ → ℝ) × (ν → ℝ)) : ℝ :=
  tupleDensity bs (S.T p) * |((fderiv ℝ S.T p).comp (coordSplit e).toContinuousLinearMap).det|

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- The density of the slice chart is nonnegative. -/
theorem jac_nonneg (p : (ν → ℝ) × (κ → ℝ) × (ν → ℝ)) : 0 ≤ S.jac bs e p :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => coordDensity_nonneg bs _) (abs_nonneg _)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- The density of the slice chart is continuous on a compact set around the parameters. -/
theorem exists_compact_jac : ∃ K, IsCompact K ∧ S.B ×ˢ S.Bu ×ˢ S.Bw ⊆ K ∧
    ContinuousOn (S.jac bs e) K := by
  obtain ⟨K, D, hK, hD, hBK, hKD, hT⟩ := S.exists_compact
  refine ⟨K, hK, hBK, ContinuousOn.mono ?_ hKD⟩
  refine ContinuousOn.mul ?_ ?_
  · exact continuousOn_finsetProd _ fun i _ =>
      (continuous_coordDensity bs).comp_continuousOn
        ((continuous_apply i).comp_continuousOn hT.continuousOn)
  · exact (ContinuousLinearMap.continuous_det.comp_continuousOn
      ((hT.continuousOn_fderiv_of_isOpen hD (by simp)).clm_comp continuousOn_const)).abs

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ 𝔸] in
/-- The slice is continuous in its parameters. -/
theorem continuousOn_τ (hι : IsInducing ι) :
    ContinuousOn (fun q : (κ → ℝ) × (ν → ℝ) => S.τ q.1 q.2) (S.Bu ×ˢ S.Bw) :=
  continuousOn_pi.2 fun i q hq => (hι.continuousAt_iff.2
    (S.contDiffAt_τ q.1 hq.1 q.2 hq.2 i).continuousAt).continuousWithinAt

variable {c : ℝ≥0∞}

omit [T2Space G] [IsProbabilityMeasure μ] in
/-- The integral over the image of an open set of parameters of the slice chart. -/
theorem setLIntegral_image (hU₀ : IsOpen U₀) (hec : Continuous ec) (hU₀i : Set.InjOn ec U₀)
    (himg : IsOpen (ec '' U₀)) (hc : c ≠ ⊤)
    (hμ : μ.restrict (ec '' U₀) = c • Measure.map ec ((volume.restrict U₀).withDensity
      fun w => ENNReal.ofReal (coordDensity bs w)))
    {s : Set ((ν → ℝ) × (κ → ℝ) × (ν → ℝ))} (hs : s ⊆ S.B ×ˢ S.Bu ×ˢ S.Bw) (hso : IsOpen s)
    {F : (Fin g × Fin 2 → G) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y in tupleChart ec x₀ '' (S.T '' s), F y ∂Measure.pi (fun _ => μ) =
      c ^ (2 * g) * ∫⁻ p in s,
        F (tupleChart ec x₀ (S.T p)) * ENNReal.ofReal (S.jac bs e p) := by
  classical
  have hA : MeasurableSet (tupleChart ec x₀ '' (S.T '' s)) :=
    (S.isOpen_image s hs hso).measurableSet
  have hmem : ∀ v ∈ S.T '' s, v ∈ Set.univ.pi fun _ => U₀ := by
    rintro _ ⟨p, hp, rfl⟩ i -
    exact S.T_mem p (hs hp) i
  have hsub : tupleChart ec x₀ '' (S.T '' s) ⊆
      Set.univ.pi fun i => (fun z => z * x₀ i) '' (ec '' U₀) := by
    rintro _ ⟨v, hv, rfl⟩ i -
    exact ⟨ec (v i), ⟨v i, hmem v hv i trivial, rfl⟩, rfl⟩
  have hcard : Fintype.card (Fin g × Fin 2) = 2 * g := by simp [mul_comm]
  have h := setLIntegral_tupleChart μ bs hec himg hc hμ x₀ (hF.indicator hA)
  rw [lintegral_indicator hA, Measure.restrict_restrict hA, Set.inter_eq_left.2 hsub, hcard] at h
  rw [h]
  congr 1
  set L := coordSplit e with hL
  set W := L ⁻¹' s with hW
  have himW : S.T '' s = (fun v => S.T (L v)) '' W := by
    rw [show (fun v => S.T (L v)) '' W = S.T '' (L '' W) from (Set.image_comp _ _ _),
      hW, Set.image_preimage_eq _ L.surjective]
  have hWo : IsOpen W := hso.preimage L.continuous
  obtain ⟨K, D, -, hD, hBK, hKD, hTc⟩ := S.exists_compact
  have hd : ∀ v ∈ W, HasFDerivWithinAt (fun v => S.T (L v))
      ((fderiv ℝ S.T (L v)).comp L.toContinuousLinearMap) W v := fun v hv =>
    (((hTc.contDiffAt (hD.mem_nhds (hKD (hBK (hs hv))))).differentiableAt
      (by simp)).hasFDerivAt.comp v L.hasFDerivAt).hasFDerivWithinAt
  have hinjW : Set.InjOn (fun v => S.T (L v)) W := fun v hv v' hv' hvv =>
    L.injective (S.injOn_T (hs hv) (hs hv') hvv)
  have hTs : MeasurableSet (S.T '' s) := himW ▸
    measurable_image_of_fderivWithin hWo.measurableSet hd hinjW
  have hind : ∀ v ∈ Set.univ.pi fun _ : Fin g × Fin 2 => U₀,
      (tupleChart ec x₀ '' (S.T '' s)).indicator F (tupleChart ec x₀ v) *
          ENNReal.ofReal (tupleDensity bs v) =
        (S.T '' s).indicator
          (fun v => F (tupleChart ec x₀ v) * ENNReal.ofReal (tupleDensity bs v)) v := by
    intro v hv
    by_cases hvs : v ∈ S.T '' s
    · rw [Set.indicator_of_mem hvs, Set.indicator_of_mem (Set.mem_image_of_mem _ hvs)]
    · rw [Set.indicator_of_notMem hvs, Set.indicator_of_notMem, zero_mul]
      rintro ⟨v', hv', heq⟩
      refine hvs (?_ : v ∈ S.T '' s)
      have : v' = v := funext fun i =>
        hU₀i (hmem v' hv' i trivial) (hv i trivial) (mul_right_cancel (congrFun heq i))
      exact this ▸ hv'
  rw [setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ => hU₀.measurableSet) hind,
    lintegral_indicator hTs, Measure.restrict_restrict hTs, Set.inter_eq_left.2 hmem, himW,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hWo.measurableSet hd hinjW]
  rw [← (measurePreserving_coordSplit e).setLIntegral_comp_preimage_emb
    L.toHomeomorph.measurableEmbedding]
  refine setLIntegral_congr_fun hWo.measurableSet fun v _ => ?_
  rw [jac, ENNReal.ofReal_mul' (abs_nonneg _)]
  ring

omit [FiniteDimensional ℝ 𝔸] [SecondCountableTopology G] [IsProbabilityMeasure μ] in
/-- The measure of the exponentials of small parameters, up to the centre. -/
theorem measure_biUnion_center (hec : Continuous ec) [Finite (Subgroup.center G)]
    {s : Set (ν → ℝ)} (hs : s ⊆ S.B) (hsm : MeasurableSet s) :
    μ (⋃ z ∈ (Subgroup.center G : Set G), (fun y => y * z) '' (ec '' s)) =
      Nat.card (Subgroup.center G) * μ (ec '' s) := by
  have : μ.IsMulRightInvariant := ContinuousMap.isMulRightInvariant_of_isHaarMeasure μ
  have : Fintype (Subgroup.center G) := Fintype.ofFinite _
  have himg : MeasurableSet (ec '' s) := hsm.image_of_continuousOn_injOn hec.continuousOn
    fun ξ hξ ξ' hξ' h =>
      (S.expCoord_B ξ (hs hξ) ξ' (hs hξ') 1 (one_mem _) (by rw [mul_one]; exact h)).1
  rw [Set.biUnion_eq_iUnion]
  rw [measure_iUnion]
  · have h : ∀ z : G, μ ((fun y => y * z) '' (ec '' s)) = μ (ec '' s) := fun z => by
      rw [Set.image_mul_right, measure_preimage_mul_right]
    simp only [h, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Nat.card_eq_fintype_card]
    rfl
  · rintro ⟨z, hz⟩ ⟨z', hz'⟩ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩ ⟨_, ⟨ξ', hξ', rfl⟩, h⟩
    apply hne
    have h' : ec ξ' = ec ξ * (z * z'⁻¹) := by
      rw [← mul_assoc, ← show ec ξ' * z' = ec ξ * z from h, mul_inv_cancel_right]
    exact Subtype.ext (mul_inv_eq_one.1 (S.expCoord_B ξ' (hs hξ') ξ (hs hξ) _
      ((Subgroup.center G).mul_mem hz ((Subgroup.center G).inv_mem hz')) h').2)
  · exact fun z => (Homeomorph.mulRight (z : G)).measurableEmbedding.measurableSet_image.2 himg

/-- The identity for a set `s` of small conjugation parameters. -/
theorem lintegral_mul_eq (hU₀ : IsOpen U₀) (hec : Continuous ec) (hU₀i : Set.InjOn ec U₀)
    (himg : IsOpen (ec '' U₀)) (hc : c ≠ ⊤)
    (hμ : μ.restrict (ec '' U₀) = c • Measure.map ec ((volume.restrict U₀).withDensity
      fun w => ENNReal.ofReal (coordDensity bs w)))
    [Finite (Subgroup.center G)] {s : Set (ν → ℝ)} (hs : s ⊆ S.B) (hso : IsOpen s)
    {F : (Fin g × Fin 2 → G) → ℝ≥0∞} (hF : Measurable F)
    (hFinv : ∀ (k : G) x, F (fun i => k * x i * k⁻¹) = F x)
    (hF0 : ∀ x ∉ S.orbitSet, F x = 0) :
    (Nat.card (Subgroup.center G) * (c * ∫⁻ ξ in s, ENNReal.ofReal (coordDensity bs ξ))) *
        ∫⁻ x, F x ∂Measure.pi (fun _ => μ) =
      c ^ (2 * g) * ∫⁻ p in s ×ˢ S.Bu ×ˢ S.Bw,
        F (S.τ p.2.1 p.2.2) * ENNReal.ofReal (S.jac bs e p) := by
  classical
  set π := Measure.pi (fun _ : Fin g × Fin 2 => μ) with hπ
  have hsub : s ×ˢ S.Bu ×ˢ S.Bw ⊆ S.B ×ˢ S.Bu ×ˢ S.Bw := Set.prod_mono_left hs
  have hpo : IsOpen (s ×ˢ S.Bu ×ˢ S.Bw) := hso.prod (S.isOpen_Bu.prod S.isOpen_Bw)
  set A := tupleChart ec x₀ '' (S.T '' (s ×ˢ S.Bu ×ˢ S.Bw)) with hA
  have hAo : IsOpen A := S.isOpen_image _ hsub hpo
  have h₁ : ∫⁻ y in A, F y ∂π = c ^ (2 * g) * ∫⁻ p in s ×ˢ S.Bu ×ˢ S.Bw,
      F (S.τ p.2.1 p.2.2) * ENNReal.ofReal (S.jac bs e p) := by
    rw [S.setLIntegral_image μ bs e hU₀ hec hU₀i himg hc hμ hsub hpo hF]
    congr 1
    refine setLIntegral_congr_fun hpo.measurableSet fun p hp => ?_
    congr 1
    rw [show tupleChart ec x₀ (S.T p) = fun i => ec p.1 * S.τ p.2.1 p.2.2 i * (ec p.1)⁻¹ from
      funext fun i => S.chart_eq p (hsub hp) i]
    exact hFinv _ _
  rw [← h₁]
  set β : (Fin g × Fin 2 → G) → ℝ≥0∞ := A.indicator fun _ => 1 with hβ
  have hβm : Measurable β := measurable_const.indicator hAo.measurableSet
  have hconj : Measurable fun p : G × (Fin g × Fin 2 → G) => fun i => p.1 * p.2 i * p.1⁻¹ :=
    (continuous_pi fun i => by fun_prop : Continuous _).measurable
  have hswap : ∀ k : G, ∫⁻ x, F x * β x ∂π = ∫⁻ x, F x * β (fun i => k * x i * k⁻¹) ∂π := by
    intro k
    rw [← (measurePreserving_conj_pi μ k).lintegral_comp (f := fun x => F x * β x) (hF.mul hβm)]
    simp only [hFinv, hπ]
  have hsum : ∫⁻ x, F x * β x ∂π =
      ∫⁻ x, F x * ∫⁻ k, β (fun i => k * x i * k⁻¹) ∂μ ∂π := by
    calc ∫⁻ x, F x * β x ∂π = ∫⁻ _k, ∫⁻ x, F x * β x ∂π ∂μ := by
          rw [lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ k, ∫⁻ x, F x * β (fun i => k * x i * k⁻¹) ∂π ∂μ := by simp_rw [← hswap]
      _ = ∫⁻ x, ∫⁻ k, F x * β (fun i => k * x i * k⁻¹) ∂μ ∂π :=
          lintegral_lintegral_swap ((hF.comp measurable_snd).mul (hβm.comp hconj)).aemeasurable
      _ = ∫⁻ x, F x * ∫⁻ k, β (fun i => k * x i * k⁻¹) ∂μ ∂π := by
          refine lintegral_congr fun x => ?_
          rw [lintegral_const_mul]
          exact hβm.comp (hconj.comp measurable_prodMk_right)
  have hμs : μ (ec '' s) = c * ∫⁻ ξ in s, ENNReal.ofReal (coordDensity bs ξ) := by
    have hsU : s ⊆ U₀ := hs.trans S.B_subset
    have himgs : MeasurableSet (ec '' s) :=
      hso.measurableSet.image_of_continuousOn_injOn hec.continuousOn (hU₀i.mono hsU)
    have h := congrArg (fun m : Measure G => m (ec '' s)) hμ
    simp only [Measure.restrict_apply himgs, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply hec.measurable himgs, Set.inter_eq_left.2 (Set.image_mono hsU)] at h
    rw [h, withDensity_apply _ (hec.measurable himgs),
      Measure.restrict_restrict (hec.measurable himgs)]
    congr 2
    have : ec ⁻¹' (ec '' s) ∩ U₀ = s := Set.Subset.antisymm
      (fun ξ ⟨⟨ξ', hξ', h⟩, hξ⟩ => hU₀i (hsU hξ') hξ h ▸ hξ')
      fun ξ hξ => ⟨Set.mem_image_of_mem _ hξ, hsU hξ⟩
    rw [this]
  have hbar : ∀ x ∈ S.orbitSet, ∫⁻ k, β (fun i => k * x i * k⁻¹) ∂μ =
      Nat.card (Subgroup.center G) * μ (ec '' s) := by
    have : μ.IsMulRightInvariant := ContinuousMap.isMulRightInvariant_of_isHaarMeasure μ
    rintro x ⟨k₀, q, hq, hx⟩
    set Kset := ⋃ z ∈ (Subgroup.center G : Set G), (fun y => y * z) '' (ec '' s) with hKset
    have hpre : ∀ k, β (fun i => k * x i * k⁻¹) = Kset.indicator 1 (k * k₀) := by
      intro k
      have hiff : (fun i => k * x i * k⁻¹) ∈ A ↔ k * k₀ ∈ Kset := by
        constructor
        · rintro ⟨_, ⟨p, hp, rfl⟩, h⟩
          have h' : ∀ i, k * k₀ * S.τ q.1 q.2 i * (k * k₀)⁻¹ =
              ec p.1 * S.τ p.2.1 p.2.2 i * (ec p.1)⁻¹ := fun i => by
            have h'' := congrFun h i
            rw [tupleChart, S.chart_eq p (hsub hp) i, hx i] at h''
            simp only [h'', mul_assoc, _root_.mul_inv_rev]
          obtain ⟨-, hz⟩ := S.conj_mem _ q hq p (hsub hp) h'
          exact Set.mem_iUnion₂.2 ⟨_, hz, ec p.1, ⟨p.1, hp.1, rfl⟩, mul_inv_cancel_left _ _⟩
        · intro hk
          obtain ⟨z, hz, _, ⟨ξ, hξ, rfl⟩, hzξ⟩ := Set.mem_iUnion₂.1 hk
          refine ⟨_, ⟨(ξ, q), ⟨hξ, hq⟩, rfl⟩, funext fun i => ?_⟩
          rw [tupleChart, S.chart_eq _ (hsub ⟨hξ, hq⟩) i, hx i]
          have hz' : ∀ y : G, z * y * z⁻¹ = y := fun y => by
            rw [← Subgroup.mem_center_iff.1 hz y, mul_inv_cancel_right]
          have : k * (k₀ * S.τ q.1 q.2 i * k₀⁻¹) * k⁻¹ =
              ec ξ * (z * S.τ q.1 q.2 i * z⁻¹) * (ec ξ)⁻¹ := by
            rw [show k = ec ξ * z * k₀⁻¹ from eq_mul_inv_of_mul_eq hzξ.symm]
            simp only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_mul_cancel_left]
          rw [this, hz']
      by_cases h : k * k₀ ∈ Kset
      · rw [hβ, Set.indicator_of_mem (hiff.2 h), Set.indicator_of_mem h, Pi.one_apply]
      · rw [hβ, Set.indicator_of_notMem (fun h' => h (hiff.1 h')), Set.indicator_of_notMem h]
    simp_rw [hpre]
    rw [lintegral_mul_right_eq_self (μ := μ) (Kset.indicator 1) k₀, lintegral_indicator_one,
      S.measure_biUnion_center μ hec hs hso.measurableSet]
    have himgs : MeasurableSet (ec '' s) := hso.measurableSet.image_of_continuousOn_injOn
      hec.continuousOn (hU₀i.mono (hs.trans S.B_subset))
    exact MeasurableSet.biUnion (Set.toFinite _).countable fun z _ =>
      (Homeomorph.mulRight (z : G)).measurableEmbedding.measurableSet_image.2 himgs
  have hFbar : ∀ x, F x * ∫⁻ k, β (fun i => k * x i * k⁻¹) ∂μ =
      (Nat.card (Subgroup.center G) * μ (ec '' s)) * F x := by
    intro x
    by_cases hx : x ∈ S.orbitSet
    · rw [hbar x hx, mul_comm]
    · rw [hF0 x hx, zero_mul, mul_zero]
  rw [← hμs, ← lintegral_const_mul _ hF, ← lintegral_congr hFbar, ← hsum,
    ← lintegral_indicator hAo.measurableSet]
  exact lintegral_congr fun x => by
    by_cases hx : x ∈ A
    · rw [hβ, Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_one]
    · rw [hβ, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]

/-- The integral formula for a bounded nonnegative function. -/
theorem integral_eq_of_nonneg (hι : IsInducing ι) (hU₀ : IsOpen U₀) (hec : Continuous ec)
    (hU₀i : Set.InjOn ec U₀) (himg : IsOpen (ec '' U₀)) (hc : c ≠ ⊤)
    (hμ : μ.restrict (ec '' U₀) = c • Measure.map ec ((volume.restrict U₀).withDensity
      fun w => ENNReal.ofReal (coordDensity bs w)))
    [Finite (Subgroup.center G)] {F : (Fin g × Fin 2 → G) → ℝ} (hF : Measurable F)
    (hF₀ : ∀ x, 0 ≤ F x) {M : ℝ} (hFM : ∀ x, |F x| ≤ M)
    (hFinv : ∀ (k : G) x, F (fun i => k * x i * k⁻¹) = F x)
    (hF0 : ∀ x ∉ S.orbitSet, F x = 0) :
    (Nat.card (Subgroup.center G) : ℝ) * c.toReal * ∫ x, F x ∂Measure.pi (fun _ => μ) =
      c.toReal ^ (2 * g) * ∫ q in S.Bu ×ˢ S.Bw, F (S.τ q.1 q.2) * S.jac bs e (0, q) := by
  obtain ⟨K, hK, hBK, hjc⟩ := S.exists_compact_jac bs e
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hjc
  set Bq := S.Bu ×ˢ S.Bw with hBq
  have hBqo : IsOpen Bq := S.isOpen_Bu.prod S.isOpen_Bw
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hFM x₀)
  have hjm : AEStronglyMeasurable (S.jac bs e) (volume.restrict (S.B ×ˢ Bq)) :=
    (hjc.mono hBK).aestronglyMeasurable (S.isOpen_B.prod hBqo).measurableSet
  have hτm : AEMeasurable (fun q : (κ → ℝ) × (ν → ℝ) => S.τ q.1 q.2) (volume.restrict Bq) :=
    (S.continuousOn_τ hι).aemeasurable hBqo.measurableSet
  have hFτ : AEStronglyMeasurable (fun q : (κ → ℝ) × (ν → ℝ) => F (S.τ q.1 q.2))
      (volume.restrict Bq) := (hF.comp_aemeasurable hτm).aestronglyMeasurable
  have hBqfin : volume Bq < ⊤ := by
    refine lt_of_le_of_lt (measure_mono fun q hq => ?_)
      (hK.image continuous_snd).measure_lt_top
    exact ⟨((0 : ν → ℝ), q), hBK ⟨S.zero_mem_B, hq⟩, rfl⟩
  have hjpt : ∀ ξ ∈ S.B, ∀ q ∈ Bq, |F (S.τ q.1 q.2) * S.jac bs e (ξ, q)| ≤ M * C :=
    fun ξ hξ q hq => by
      rw [abs_mul]
      exact mul_le_mul (hFM _) (hC _ (hBK ⟨hξ, hq⟩)) (abs_nonneg _) hM0
  set gfun := fun ξ => ∫ q in Bq, F (S.τ q.1 q.2) * S.jac bs e (ξ, q) with hgfun
  have hmeasξ : ∀ ξ ∈ S.B, AEStronglyMeasurable
      (fun q => F (S.τ q.1 q.2) * S.jac bs e (ξ, q)) (volume.restrict Bq) := fun ξ hξ =>
    hFτ.mul ((hjc.comp (Continuous.prodMk_right ξ).continuousOn
      fun q hq => hBK ⟨hξ, hq⟩).aestronglyMeasurable hBqo.measurableSet)
  have : IsFiniteMeasure (volume.restrict Bq : Measure ((κ → ℝ) × (ν → ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hBqfin⟩
  have hgc : ContinuousAt gfun 0 := by
    refine continuousAt_of_dominated (bound := fun _ => M * C) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [S.isOpen_B.mem_nhds S.zero_mem_B] with ξ hξ using hmeasξ ξ hξ
    · filter_upwards [S.isOpen_B.mem_nhds S.zero_mem_B] with ξ hξ
      exact (ae_restrict_mem hBqo.measurableSet).mono fun q hq => hjpt ξ hξ q hq
    · refine (ae_restrict_mem hBqo.measurableSet).mono fun q hq => ?_
      refine continuousAt_const.mul ?_
      exact ((hjc.comp (Continuous.prodMk_left q).continuousOn
        fun ξ hξ => hBK ⟨hξ, hq⟩).continuousAt (S.isOpen_B.mem_nhds S.zero_mem_B))
  obtain ⟨r₀, hr₀, hr₀B⟩ := Metric.isOpen_iff.1 S.isOpen_B 0 S.zero_mem_B
  set Z := (Nat.card (Subgroup.center G) : ℝ) with hZ
  set I := ∫ x, F x ∂Measure.pi (fun _ : Fin g × Fin 2 => μ) with hI
  set φ := fun ξ => Z * c.toReal * I * coordDensity bs ξ - c.toReal ^ (2 * g) * gfun ξ with hφ
  have hφc : ContinuousAt φ 0 :=
    (continuousAt_const.mul (continuous_coordDensity bs).continuousAt).sub
      (continuousAt_const.mul hgc)
  have hprod : IntegrableOn (fun p : (ν → ℝ) × (κ → ℝ) × (ν → ℝ) =>
      F (S.τ p.2.1 p.2.2) * S.jac bs e p) (Metric.ball 0 r₀ ×ˢ Bq) volume := by
    refine IntegrableOn.of_bound ?_ ?_ (M * C) ?_
    · rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_ball_lt_top hBqfin
    · refine AEStronglyMeasurable.mul ?_ (hjm.mono_measure
        (Measure.restrict_mono (Set.prod_mono_left hr₀B) le_rfl))
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hFτ.comp_snd
    · exact (ae_restrict_mem (Metric.isOpen_ball.prod hBqo).measurableSet).mono
        fun p hp => hjpt p.1 (hr₀B hp.1) p.2 hp.2
  have hgint : IntegrableOn gfun (Metric.ball 0 r₀) volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hprod
    exact hprod.integral_prod_left
  have hjint : IntegrableOn (coordDensity bs) (Metric.ball 0 r₀) volume :=
    ((continuous_coordDensity bs).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 r₀)).mono_set Metric.ball_subset_closedBall
  have hzero := eq_zero_of_forall_setIntegral_ball volume hφc hr₀
    ((hjint.const_mul _).sub (hgint.const_mul _)) fun r hr hrr₀ => ?_
  · rw [hφ] at hzero
    simp only [coordDensity_zero, mul_one, sub_eq_zero] at hzero
    exact hzero
  set s := Metric.ball (0 : ν → ℝ) r
  have hsB : s ⊆ S.B := (Metric.ball_subset_ball hrr₀.le).trans hr₀B
  have hjs : IntegrableOn (coordDensity bs) s volume :=
    hjint.mono_set (Metric.ball_subset_ball hrr₀.le)
  have hps : IntegrableOn (fun p : (ν → ℝ) × (κ → ℝ) × (ν → ℝ) =>
      F (S.τ p.2.1 p.2.2) * S.jac bs e p) (s ×ˢ Bq) volume :=
    hprod.mono_set (Set.prod_mono_left (Metric.ball_subset_ball hrr₀.le))
  have key := S.lintegral_mul_eq μ bs e hU₀ hec hU₀i himg hc hμ hsB Metric.isOpen_ball
    (F := fun x => ENNReal.ofReal (F x)) hF.ennreal_ofReal
    (fun k x => by simp only [hFinv]) (fun x hx => by simp only [hF0 x hx, ENNReal.ofReal_zero])
  have hFint : Integrable F (Measure.pi fun _ : Fin g × Fin 2 => μ) :=
    Integrable.of_bound hF.aestronglyMeasurable M (.of_forall hFM)
  have key' := congrArg ENNReal.toReal key
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_mul, ENNReal.toReal_pow,
    ← integral_eq_lintegral_of_nonneg_ae (.of_forall fun ξ => coordDensity_nonneg bs ξ)
      hjs.aestronglyMeasurable,
    ← integral_eq_lintegral_of_nonneg_ae (.of_forall hF₀) hF.aestronglyMeasurable] at key'
  simp_rw [← ENNReal.ofReal_mul (hF₀ _)] at key'
  rw [← integral_eq_lintegral_of_nonneg_ae (.of_forall fun p =>
      mul_nonneg (hF₀ _) (S.jac_nonneg bs e p)) hps.aestronglyMeasurable] at key'
  rw [hφ, integral_sub ((hjs.const_mul _)) ((hgint.mono_set
      (Metric.ball_subset_ball hrr₀.le)).const_mul _), integral_const_mul, integral_const_mul,
    sub_eq_zero, hgfun]
  rw [Measure.volume_eq_prod] at hps key'
  rw [setIntegral_prod _ hps] at key'
  rw [← key', hI, hZ]
  ring

/-- **The integral formula.**  The integral of a bounded invariant function that vanishes outside
the conjugates of the slice is an integral over the slice. -/
theorem integral_eq (hι : IsInducing ι) (hU₀ : IsOpen U₀) (hec : Continuous ec)
    (hU₀i : Set.InjOn ec U₀) (himg : IsOpen (ec '' U₀)) (hc : c ≠ ⊤)
    (hμ : μ.restrict (ec '' U₀) = c • Measure.map ec ((volume.restrict U₀).withDensity
      fun w => ENNReal.ofReal (coordDensity bs w)))
    [Finite (Subgroup.center G)] {F : (Fin g × Fin 2 → G) → ℝ} (hF : Measurable F)
    {M : ℝ} (hFM : ∀ x, |F x| ≤ M)
    (hFinv : ∀ (k : G) x, F (fun i => k * x i * k⁻¹) = F x)
    (hF0 : ∀ x ∉ S.orbitSet, F x = 0) :
    (Nat.card (Subgroup.center G) : ℝ) * c.toReal * ∫ x, F x ∂Measure.pi (fun _ => μ) =
      c.toReal ^ (2 * g) * ∫ q in S.Bu ×ˢ S.Bw, F (S.τ q.1 q.2) * S.jac bs e (0, q) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hFM x₀)
  have hb : ∀ x, |max (F x) 0| ≤ M := fun x => by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hFM x)) hM0
  have hb' : ∀ x, |max (-F x) 0| ≤ M := fun x => by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((neg_le_abs _).trans (hFM x)) hM0
  have hp := S.integral_eq_of_nonneg μ bs e hι hU₀ hec hU₀i himg hc hμ
    (F := fun x => max (F x) 0) (hF.max measurable_const) (fun _ => le_max_right _ _) hb
    (fun k x => by simp only [hFinv]) (fun x hx => by simp [hF0 x hx])
  have hn := S.integral_eq_of_nonneg μ bs e hι hU₀ hec hU₀i himg hc hμ
    (F := fun x => max (-F x) 0) (hF.neg.max measurable_const) (fun _ => le_max_right _ _) hb'
    (fun k x => by simp only [hFinv]) (fun x hx => by simp [hF0 x hx])
  obtain ⟨K, hK, hBK, hjc⟩ := S.exists_compact_jac bs e
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hjc
  set Bq := S.Bu ×ˢ S.Bw with hBq
  have hBqo : IsOpen Bq := S.isOpen_Bu.prod S.isOpen_Bw
  have hBqfin : volume Bq < ⊤ := by
    refine lt_of_le_of_lt (measure_mono fun q hq => ?_)
      (hK.image continuous_snd).measure_lt_top
    exact ⟨((0 : ν → ℝ), q), hBK ⟨S.zero_mem_B, hq⟩, rfl⟩
  have hint : ∀ H : (Fin g × Fin 2 → G) → ℝ, Measurable H → (∀ x, |H x| ≤ M) →
      Integrable H (Measure.pi fun _ : Fin g × Fin 2 => μ) ∧
      IntegrableOn (fun q => H (S.τ q.1 q.2) * S.jac bs e (0, q)) Bq := fun H hH hHM =>
    ⟨Integrable.of_bound hH.aestronglyMeasurable M (.of_forall hHM),
    IntegrableOn.of_bound hBqfin
      ((hH.comp_aemeasurable ((S.continuousOn_τ hι).aemeasurable
        hBqo.measurableSet)).aestronglyMeasurable.mul
        ((hjc.comp (Continuous.prodMk_right 0).continuousOn
          fun q hq => hBK ⟨S.zero_mem_B, hq⟩).aestronglyMeasurable hBqo.measurableSet)) (M * C)
      ((ae_restrict_mem hBqo.measurableSet).mono fun q hq => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hHM _) (hC _ (hBK ⟨S.zero_mem_B, hq⟩)) (abs_nonneg _) hM0)⟩
  have hsplit : ∀ x, F x = max (F x) 0 - max (-F x) 0 := fun x =>
    (max_zero_sub_eq_self (F x)).symm
  have h₁ : ∫ x, F x ∂Measure.pi (fun _ : Fin g × Fin 2 => μ) =
      ∫ x, max (F x) 0 ∂Measure.pi (fun _ => μ) -
        ∫ x, max (-F x) 0 ∂Measure.pi (fun _ => μ) := by
    rw [← integral_sub (hint (fun x => max (F x) 0) (hF.max measurable_const) hb).1
      (hint (fun x => max (-F x) 0) (hF.neg.max measurable_const) hb').1]
    exact integral_congr_ae (.of_forall hsplit)
  have h₂ : ∫ q in Bq, F (S.τ q.1 q.2) * S.jac bs e (0, q) =
      (∫ q in Bq, max (F (S.τ q.1 q.2)) 0 * S.jac bs e (0, q)) -
        ∫ q in Bq, max (-F (S.τ q.1 q.2)) 0 * S.jac bs e (0, q) := by
    rw [← integral_sub (hint (fun x => max (F x) 0) (hF.max measurable_const) hb).2
      (hint (fun x => max (-F x) 0) (hF.neg.max measurable_const) hb').2]
    refine integral_congr_ae (.of_forall fun q => ?_)
    simp only [← sub_mul, max_zero_sub_eq_self]
  rw [h₁, h₂, mul_sub, mul_sub, hp, hn]

end Slice

end WittenVolume
