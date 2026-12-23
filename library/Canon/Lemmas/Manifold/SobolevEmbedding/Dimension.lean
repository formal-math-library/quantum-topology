/-
The Sobolev embedding of `L²_1` in `L^q` on a closed manifold of any dimension.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.Reading
import Canon.Lemmas.Manifold.WeakFrameDeriv
import Canon.Manifold.SobolevJets
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The Sobolev embedding on a closed manifold of any dimension

Let `M` be a closed manifold of dimension `n` with a smooth frame.  A function on `M` with square
integrable weak derivatives along the frame is of class `L^q` for every finite exponent `q` with
`n / 2 - 1 ≤ n / q`.  In the model space this is the inequality of Gagliardo, Nirenberg and Sobolev
for `n ≥ 2`, applied with the exponent `(1 / n + 1 / q)⁻¹ ≤ 2` for the derivative, and the
fundamental theorem of calculus for `n = 1`; on the manifold the function is cut off in charts.

## Main results

* `Manifold.SobolevEmbedding.exists_eLpNorm_le_fderiv`: smooth functions with support in a compact
  set of the model space.
* `Manifold.SobolevEmbedding.exists_eLpNorm_le_of_weakDeriv`: functions with weak derivatives.
* `Manifold.SobolevEmbedding.exists_eLpNorm_fst_le_of_dim`: the embedding for the space of jets on a
  closed manifold.
-/

open MeasureTheory Filter Metric Module Set Function
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace Manifold.SobolevEmbedding

/-- On functions which vanish outside a compact set the norm in `Lᵖ` is bounded by the norm in
`L^q` when `p ≤ q`. -/
theorem exists_eLpNorm_le_of_le {X F : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [NormedAddCommGroup F] (μ : Measure X) [IsFiniteMeasureOnCompacts μ] {K : Set X}
    (hK : IsCompact K) {p q : ℝ≥0∞} (hpq : p ≤ q) :
    ∃ C : ℝ≥0, ∀ u : X → F, AEStronglyMeasurable u μ → (∀ x ∉ K, u x = 0) →
      eLpNorm u p μ ≤ C * eLpNorm u q μ := by
  rcases eq_or_ne p 0 with rfl | hp0
  · exact ⟨0, fun u _ _ => by simp⟩
  have hpow : μ K ^ (1 / p.toReal - 1 / q.toReal) ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ hK.measure_ne_top
    rcases eq_or_ne q ⊤ with rfl | hq
    · simp
    · rw [sub_nonneg]
      exact one_div_le_one_div_of_le (ENNReal.toReal_pos hp0 (ne_top_of_le_ne_top hq hpq))
        (ENNReal.toReal_mono hq hpq)
  refine ⟨(μ K ^ (1 / p.toReal - 1 / q.toReal)).toNNReal, fun u hu hu0 => ?_⟩
  have hs : Function.support u ⊆ K := fun x hx => by_contra fun h => hx (hu0 x h)
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq (hu.restrict (s := K))
  rw [Measure.restrict_apply_univ, eLpNorm_restrict_eq_of_support_subset hs,
    eLpNorm_restrict_eq_of_support_subset hs] at h
  rwa [ENNReal.coe_toNNReal hpow, mul_comm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- On a line the values of a smooth function with compact support are bounded by the integral of
its derivative. -/
theorem exists_enorm_le_eLpNorm_fderiv (hE : finrank ℝ E = 1) :
    ∃ C : ℝ≥0, ∀ u : E → ℝ, ContDiff ℝ 1 u → HasCompactSupport u → ∀ x,
      ‖u x‖ₑ ≤ C * eLpNorm (fderiv ℝ u) 1 μ := by
  let L : ℝ ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by simp [hE])
  have : (volume.map L).IsAddHaarMeasure := L.isAddHaarMeasure_map volume
  have hμ := Measure.isAddLeftInvariant_eq_smul (volume.map L) μ
  set c := Measure.addHaarScalarFactor (volume.map L) μ
  refine ⟨‖L 1‖₊ * c, fun u hu hc x => ?_⟩
  have hd y : deriv (u ∘ L) y = fderiv ℝ u (L y) (L 1) :=
    ((hu.differentiable one_ne_zero (L y)).hasFDerivAt.comp_hasDerivAt y
      (L : ℝ →L[ℝ] E).hasDerivAt).deriv
  have hm : Measurable fun z => ‖fderiv ℝ u z‖ₑ :=
    (hu.continuous_fderiv one_ne_zero).enorm.measurable
  calc ‖u x‖ₑ = ‖(u ∘ L) (L.symm x)‖ₑ := by simp
    _ ≤ ∫⁻ y in Iic (L.symm x), ‖deriv (u ∘ L) y‖ₑ :=
      HasCompactSupport.enorm_le_lintegral_Ici_deriv (hu.comp L.contDiff)
        (hc.comp_homeomorph L.toHomeomorph) _
    _ ≤ ∫⁻ y, ‖L 1‖ₑ * ‖fderiv ℝ u (L y)‖ₑ := by
      refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans (lintegral_mono fun y => ?_)
      rw [hd, mul_comm]
      exact (fderiv ℝ u (L y)).le_opENorm _
    _ = ‖L 1‖ₑ * ∫⁻ z, ‖fderiv ℝ u z‖ₑ ∂(volume.map L) := by
      rw [lintegral_map hm L.continuous.measurable]
      exact lintegral_const_mul _ (hm.comp L.continuous.measurable)
    _ = _ := by
      rw [hμ, lintegral_smul_measure, eLpNorm_one_eq_lintegral_enorm, ENNReal.coe_mul, mul_assoc]
      rfl

/-- **The Sobolev inequality for smooth functions with support in a compact set**, in every
dimension `n` and for every finite exponent `q` with `n / 2 - 1 ≤ n / q`. -/
theorem exists_eLpNorm_le_fderiv {K : Set E} (hK : IsCompact K) {q : ℝ≥0∞} (hq : q ≠ ⊤)
    (hqE : (finrank ℝ E : ℝ) / 2 - 1 ≤ finrank ℝ E / q.toReal) :
    ∃ C : ℝ≥0, ∀ u : E → ℝ, ContDiff ℝ 1 u → (∀ x ∉ K, u x = 0) →
      eLpNorm u q μ ≤ C * (eLpNorm u 2 μ + eLpNorm (fderiv ℝ u) 2 μ) := by
  have hd0 (u : E → ℝ) (hu : ∀ x ∉ K, u x = 0) : ∀ x ∉ K, fderiv ℝ u x = 0 := fun x hx => by
    have h : u =ᶠ[𝓝 x] fun _ => 0 :=
      Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) hu
    rw [h.fderiv_eq, fderiv_fun_const, Pi.zero_apply]
  rcases le_or_gt q 2 with h2 | h2
  · obtain ⟨C, hC⟩ := exists_eLpNorm_le_of_le (F := ℝ) μ hK h2
    exact ⟨C, fun u hu hu0 => (hC u hu.continuous.aestronglyMeasurable hu0).trans
      (mul_le_mul' le_rfl le_self_add)⟩
  rcases lt_trichotomy (finrank ℝ E) 1 with h0 | h1 | hn
  · have : Subsingleton E := finrank_zero_iff.1 (Nat.lt_one_iff.1 h0)
    have ha : μ univ ≠ 0 := (isOpen_univ.measure_pos μ univ_nonempty).ne'
    have ha' : μ univ ≠ ⊤ := (Set.subsingleton_univ.isCompact).measure_ne_top
    set a := μ univ
    have hb : a ^ (1 / q.toReal - 1 / 2) ≠ ⊤ := by simp [ENNReal.rpow_eq_top_iff, ha, ha']
    refine ⟨(a ^ (1 / q.toReal - 1 / 2)).toNNReal, fun u _ _ => le_trans (le_of_eq ?_)
      (mul_le_mul' le_rfl le_self_add)⟩
    have hu : u = fun _ => u 0 := funext fun x => by rw [Subsingleton.elim x 0]
    have hμ : μ ≠ 0 := fun h => ha (by simp [a, h])
    rw [hu, eLpNorm_const _ (two_pos.trans h2).ne' hμ, eLpNorm_const _ two_ne_zero hμ,
      ENNReal.coe_toNNReal hb, mul_left_comm, ← ENNReal.rpow_add _ _ ha ha']
    simp [a]
  · obtain ⟨C₁, h₁⟩ := exists_eLpNorm_le_of_le (F := ℝ) μ hK (le_top (a := q))
    obtain ⟨C₂, h₂⟩ := exists_enorm_le_eLpNorm_fderiv μ h1
    obtain ⟨C₃, h₃⟩ := exists_eLpNorm_le_of_le (F := E →L[ℝ] ℝ) μ hK (one_le_two (α := ℝ≥0∞))
    refine ⟨C₁ * (C₂ * C₃), fun u hu hu0 => ?_⟩
    have hs : eLpNorm u ⊤ μ ≤ C₂ * eLpNorm (fderiv ℝ u) 1 μ := by
      rw [eLpNorm_exponent_top]
      exact essSup_le_of_ae_le _ (ae_of_all _ (h₂ u hu (HasCompactSupport.intro hK hu0)))
    rw [ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc, mul_assoc]
    refine (h₁ u hu.continuous.aestronglyMeasurable hu0).trans
      (mul_le_mul' le_rfl (hs.trans (mul_le_mul' le_rfl ?_)))
    exact (h₃ _ (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable (hd0 u hu0)).trans
      (mul_le_mul' le_rfl le_add_self)
  · lift q to ℝ≥0 using hq
    set n := finrank ℝ E
    have hn0 : (0 : ℝ) < n := by positivity
    have hq2 : (2 : ℝ) < q := by exact_mod_cast h2
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [ENNReal.coe_toReal] at hqE
    set r : ℝ≥0 := ((n : ℝ≥0)⁻¹ + q⁻¹)⁻¹
    have hr : (r : ℝ)⁻¹ = (n : ℝ)⁻¹ + (q : ℝ)⁻¹ := by simp [r]
    have hr0 : (0 : ℝ) < r := by
      rw [← inv_pos, hr]
      positivity
    have hr1 : (1 : ℝ) ≤ r := by
      rw [← inv_le_one₀ hr0, hr]
      linarith [inv_anti₀ two_pos hn2, inv_anti₀ two_pos hq2.le]
    have hr2 : (r : ℝ) ≤ 2 := by
      rw [← inv_le_inv₀ two_pos hr0, hr]
      have h := mul_le_mul_of_nonneg_left hqE (inv_pos.2 hn0).le
      field_simp at h ⊢
      linarith
    obtain ⟨C, hC⟩ := exists_eLpNorm_le_of_le (F := E →L[ℝ] ℝ) μ hK
      (show (r : ℝ≥0∞) ≤ 2 by exact_mod_cast hr2)
    refine ⟨SNormLESNormFDerivOfEqConst ℝ μ r * C, fun u hu hu0 => ?_⟩
    rw [ENNReal.coe_mul, mul_assoc]
    refine (eLpNorm_le_eLpNorm_fderiv_of_eq μ hu (HasCompactSupport.intro hK hu0)
      (by exact_mod_cast hr1) (zero_lt_one.trans hn) (by rw [NNReal.coe_inv, hr]; ring)).trans
      (mul_le_mul' le_rfl ?_)
    exact (hC _ (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable (hd0 u hu0)).trans
      (mul_le_mul' le_rfl le_add_self)

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The norm in square mean of a derivative is bounded by those of the derivatives along the vectors
of a basis. -/
theorem exists_eLpNorm_fderiv_le_sum {κ : Type*} [Fintype κ] (v : Basis κ ℝ E) :
    ∃ C : ℝ≥0, ∀ u : E → ℝ, ContDiff ℝ 1 u →
      eLpNorm (fderiv ℝ u) 2 μ ≤ C * ∑ j, eLpNorm (fun x => fderiv ℝ u x (v j)) 2 μ := by
  obtain ⟨C, -, hop⟩ := v.exists_opNorm_le (F := ℝ)
  refine ⟨C.toNNReal, fun u hu => ?_⟩
  have hd j : AEStronglyMeasurable (fun x => ‖fderiv ℝ u x (v j)‖) μ :=
    ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.aestronglyMeasurable
  calc eLpNorm (fderiv ℝ u) 2 μ
      ≤ ENNReal.ofReal C * eLpNorm (fun x => ∑ j, ‖fderiv ℝ u x (v j)‖) 2 μ := by
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => ?_) 2
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg _)]
        exact hop (Finset.sum_nonneg fun j _ => norm_nonneg _) fun j =>
          Finset.single_le_sum (f := fun j => ‖fderiv ℝ u x (v j)‖)
            (fun j _ => norm_nonneg _) (Finset.mem_univ j)
    _ = ENNReal.ofReal C * eLpNorm (∑ j, fun x => ‖fderiv ℝ u x (v j)‖) 2 μ := by
        congr 2
        funext x
        simp
    _ ≤ _ := mul_le_mul' le_rfl ((eLpNorm_sum_le (fun j _ => hd j) one_le_two).trans_eq
        (by simp only [eLpNorm_norm]))

/-- **The Sobolev inequality for weak derivatives in a compact set**, in every dimension `n` and for
every finite exponent `q` with `n / 2 - 1 ≤ n / q`. -/
theorem exists_eLpNorm_le_of_weakDeriv {κ : Type*} [Fintype κ] (v : Basis κ ℝ E) {K : Set E}
    (hK : IsCompact K) {q : ℝ≥0∞} (hq : q ≠ ⊤)
    (hqE : (finrank ℝ E : ℝ) / 2 - 1 ≤ finrank ℝ E / q.toReal) :
    ∃ C : ℝ≥0, ∀ w : E → ℝ, MemLp w 2 μ → (∀ x ∉ K, w x = 0) →
      ∀ g : κ → E → ℝ, (∀ j, MemLp (g j) 2 μ) →
      (∀ j, ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∫ x, fderiv ℝ ψ x (v j) * w x ∂μ = -∫ x, ψ x * g j x ∂μ) →
      eLpNorm w q μ ≤ C * (eLpNorm w 2 μ + ∑ j, eLpNorm (g j) 2 μ) := by
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_fderiv_le_sum μ v
  obtain ⟨C₂, hC₂⟩ := exists_eLpNorm_le_fderiv μ (hK.cthickening (r := 1)) hq hqE
  refine ⟨C₂ * (1 + C₁), fun w hw hw0 g hg h => ?_⟩
  obtain ⟨u, hu, hu2, hdu⟩ := exists_seq_contDiff_tendsto (fun j => v j) hw hw0 hg h
  obtain ⟨φ, hφ, hφt⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    (fun n => (hu n).1.continuous.aestronglyMeasurable) hw.1 hu2).exists_seq_tendsto_ae
  have hu1 n : ContDiff ℝ 1 (u n) := (hu n).1.of_le (by simp)
  have hm n j : AEStronglyMeasurable (fun x => fderiv ℝ (u n) x (v j)) μ :=
    (((hu1 n).continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable
  have hbound n : eLpNorm (u n) q μ ≤ (C₂ * (1 + C₁) : ℝ≥0) *
      ((eLpNorm (u n - w) 2 μ + eLpNorm w 2 μ) +
        ∑ j, (eLpNorm ((fun x => fderiv ℝ (u n) x (v j)) - g j) 2 μ + eLpNorm (g j) 2 μ)) := by
    have h1 : eLpNorm (u n) 2 μ ≤ eLpNorm (u n - w) 2 μ + eLpNorm w 2 μ := by
      refine le_of_eq_of_le (by rw [sub_add_cancel])
        (eLpNorm_add_le ((hu n).1.continuous.aestronglyMeasurable.sub hw.1) hw.1 one_le_two)
    have h2 j : eLpNorm (fun x => fderiv ℝ (u n) x (v j)) 2 μ ≤
        eLpNorm ((fun x => fderiv ℝ (u n) x (v j)) - g j) 2 μ + eLpNorm (g j) 2 μ := by
      refine le_of_eq_of_le (by rw [sub_add_cancel])
        (eLpNorm_add_le ((hm n j).sub (hg j).1) (hg j).1 one_le_two)
    refine (hC₂ _ (hu1 n) (hu n).2).trans ?_
    rw [ENNReal.coe_mul, mul_assoc, ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
    refine mul_le_mul' le_rfl (add_le_add (h1.trans le_self_add) ?_)
    exact (hC₁ _ (hu1 n)).trans
      (mul_le_mul' le_rfl ((Finset.sum_le_sum fun j _ => h2 j).trans le_add_self))
  have hlim : Tendsto (fun n => ((C₂ * (1 + C₁) : ℝ≥0) : ℝ≥0∞) *
      ((eLpNorm (u n - w) 2 μ + eLpNorm w 2 μ) +
        ∑ j, (eLpNorm ((fun x => fderiv ℝ (u n) x (v j)) - g j) 2 μ + eLpNorm (g j) 2 μ))) atTop
      (𝓝 (((C₂ * (1 + C₁) : ℝ≥0) : ℝ≥0∞) * (eLpNorm w 2 μ + ∑ j, eLpNorm (g j) 2 μ))) := by
    refine ENNReal.Tendsto.const_mul (.add ?_ (tendsto_finsetSum _ fun j _ => ?_))
      (Or.inr ENNReal.coe_ne_top)
    · simpa using hu2.add (tendsto_const_nhds (x := eLpNorm w 2 μ))
    · simpa using (hdu j).add (tendsto_const_nhds (x := eLpNorm (g j) 2 μ))
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun n => (hu (φ n)).1.continuous.aestronglyMeasurable) w hφt).trans ?_
  exact (liminf_le_liminf (Eventually.of_forall fun n => hbound (φ n))).trans
    ((hlim.comp hφ.tendsto_atTop).liminf_eq).le

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- The Sobolev inequality for one cut-off in a chart. -/
theorem exists_eLpNorm_cutoff_le (he : IsLocalFrameOn I E ∞ e univ) (x₀ : M) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ (chartAt H x₀).source) {q : ℝ≥0∞} (hq : q ≠ ⊤)
    (hqE : (finrank ℝ E : ℝ) / 2 - 1 ≤ finrank ℝ E / q.toReal) :
    ∃ C : ℝ≥0, ∀ (f : M → ℝ) (g : ι → M → ℝ), MemLp f 2 (frameVolume e) →
      (∀ i, MemLp (g i) 2 (frameVolume e)) → (∀ i, IsWeakFrameDeriv he i f (g i)) →
      eLpNorm (fun x => χ x * f x) q (frameVolume e) ≤
        C * (eLpNorm f 2 (frameVolume e) + ∑ i, eLpNorm (g i) 2 (frameVolume e)) := by
  classical
  have := isLocallyFiniteMeasure_frameVolume he
  choose c C₁ hc hcv hC₁ using fun j => exists_reading he x₀ hχ hχc hχs (finBasis ℝ E j)
  have hK : IsCompact (extChartAt I x₀ '' tsupport χ) :=
    hχc.isCompact.image_of_continuousOn
      ((continuousOn_extChartAt x₀).mono (by rwa [extChartAt_source]))
  obtain ⟨C₂, hC₂⟩ :=
    exists_eLpNorm_le_of_weakDeriv (finBasis ℝ E).addHaar (finBasis ℝ E) hK hq hqE
  obtain ⟨C₃, hC₃⟩ := exists_eLpNorm_chartExtend (V := ℝ) he x₀ hχc.isCompact hχs hq
  obtain ⟨C₄, hC₄⟩ := exists_eLpNorm_chartExtend (V := ℝ) he x₀ hχc.isCompact hχs
    (p := 2) ENNReal.ofNat_ne_top
  obtain ⟨C₅, hC₅⟩ := exists_eLpNorm_mul_le (frameVolume e) hχ.continuous hχc 2
  refine ⟨C₃ * C₂ * (C₄ * C₅ + ∑ j, C₁ j), fun f g hf hg hfg => ?_⟩
  set A := eLpNorm f 2 (frameVolume e) + ∑ i, eLpNorm (g i) 2 (frameVolume e)
  have hf0 : ∀ x ∉ tsupport χ, χ x * f x = 0 := fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨hm, h5⟩ := hC₅ f hf.1
  obtain ⟨h4m, h4, -⟩ := hC₄ _ hm hf0
  have h45 : eLpNorm (chartExtend I x₀ fun x => χ x * f x) 2 (finBasis ℝ E).addHaar ≤
      (C₄ * C₅ : ℝ≥0) * A := by
    rw [ENNReal.coe_mul, mul_assoc]
    exact h4.trans (mul_le_mul' le_rfl (h5.trans (mul_le_mul' le_rfl le_self_add)))
  have hA : A < ⊤ :=
    ENNReal.add_lt_top.2 ⟨hf.eLpNorm_lt_top, ENNReal.sum_lt_top.2 fun i _ => (hg i).eLpNorm_lt_top⟩
  have h2 := hC₂ _ ⟨h4m, h45.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hA)⟩
    (fun y hy => chartExtend_eq_zero x₀ hf0 hy) _
    (fun j => (hC₁ j f g hf hg hfg).2.1) fun j => (hC₁ j f g hf hg hfg).2.2.2
  refine (hC₃ _ hm hf0).2.2.trans ((mul_le_mul' le_rfl (h2.trans (mul_le_mul' le_rfl
    (add_le_add h45 (Finset.sum_le_sum fun j _ => (hC₁ j f g hf hg hfg).2.2.1))))).trans
    (le_of_eq ?_))
  push_cast
  rw [← Finset.sum_mul]
  ring

variable [CompactSpace M]

/-- The embedding of `L²_1` in `L^q` for real functions on a closed manifold. -/
theorem exists_eLpNorm_le_real (he : IsLocalFrameOn I E ∞ e univ) {q : ℝ≥0∞} (hq1 : 1 ≤ q)
    (hq : q ≠ ⊤) (hqE : (finrank ℝ E : ℝ) / 2 - 1 ≤ finrank ℝ E / q.toReal) :
    ∃ C : ℝ≥0, ∀ (f : M → ℝ) (g : ι → M → ℝ), MemLp f 2 (frameVolume e) →
      (∀ i, MemLp (g i) 2 (frameVolume e)) → (∀ i, IsWeakFrameDeriv he i f (g i)) →
      eLpNorm f q (frameVolume e) ≤
        C * (eLpNorm f 2 (frameVolume e) + ∑ i, eLpNorm (g i) 2 (frameVolume e)) := by
  classical
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source_of_isClosed
    (I := I) (M := M) isClosed_univ
  have hfin : {c | (support (ρ c)).Nonempty}.Finite := ρ.locallyFinite.finite_nonempty_of_compact
  choose C hC using fun c : (univ : Set M) => exists_eLpNorm_cutoff_le he (c : M) (ρ c).contMDiff
    (HasCompactSupport.of_compactSpace _) (hρ c) hq hqE
  refine ⟨∑ c ∈ hfin.toFinset, C c, fun f g hf hg hfg => ?_⟩
  have hsum : f = ∑ c ∈ hfin.toFinset, fun x => ρ c x * f x := by
    funext x
    rw [Finset.sum_apply, ← Finset.sum_mul,
      ← finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ fun c hc => by
        simp only [Finset.mem_coe, Set.Finite.mem_toFinset, mem_ofPred_eq]
        exact ⟨x, hc⟩, ρ.sum_eq_one (mem_univ x), one_mul]
  rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
  refine le_trans ?_ (Finset.sum_le_sum fun c _ => hC c f g hf hg hfg)
  refine le_of_eq_of_le (congrArg (fun h => eLpNorm h q _) hsum) ?_
  exact eLpNorm_sum_le (fun c _ => (ρ c).contMDiff.continuous.aestronglyMeasurable.mul hf.1) hq1

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The Sobolev embedding of `L²_1` in `L^q` on a closed manifold** of dimension `n`, for every
finite exponent `q` with `n / 2 - 1 ≤ n / q`: the function of a jet of class `L²_1` is of class
`L^q`, with norm bounded by that of the jet. -/
theorem exists_eLpNorm_fst_le_of_dim (he : IsLocalFrameOn I E ∞ e univ) {q : ℝ≥0∞} (hq1 : 1 ≤ q)
    (hq : q ≠ ⊤) (hqE : (finrank ℝ E : ℝ) / 2 - 1 ≤ finrank ℝ E / q.toReal) :
    ∃ C : ℝ≥0, ∀ J : ↥(frameSobolevJets V he),
      MemLp (fun x => (J.1 x).1) q (frameVolume e) ∧
        eLpNorm (fun x => (J.1 x).1) q (frameVolume e) ≤
          C * eLpNorm (J.1 : M → V × (ι → V)) 2 (frameVolume e) := by
  classical
  obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_le_real he hq1 hq hqE
  set ν := frameVolume e
  set b := finBasis ℝ V
  let L (k : Fin (finrank ℝ V)) : V →L[ℝ] ℝ := (b.coord k).toContinuousLinearMap
  refine ⟨∑ k, ‖b k‖₊ * (C₀ * (‖L k‖₊ * (1 + Fintype.card ι))), fun J => ?_⟩
  set A := eLpNorm (J.1 : M → V × (ι → V)) 2 ν
  have hJ := Lp.memLp J.1
  have h1 : MemLp (fun x => (J.1 x).1) 2 ν := (ContinuousLinearMap.fst ℝ V (ι → V)).comp_memLp' hJ
  have h2 i : MemLp (fun x => (J.1 x).2 i) 2 ν :=
    ((ContinuousLinearMap.proj i : (ι → V) →L[ℝ] V).comp
      (ContinuousLinearMap.snd ℝ V (ι → V))).comp_memLp' hJ
  have hL k {f : M → V} (hf : ∀ x, ‖f x‖ ≤ ‖(J.1 : M → V × (ι → V)) x‖) :
      eLpNorm (fun x => L k (f x)) 2 ν ≤ ‖L k‖₊ * A :=
    eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      (ae_of_all _ fun x => ((L k).le_opNNNorm _).trans (mul_le_mul' le_rfl (hf x))) _
  have hk k : eLpNorm (fun x => L k (J.1 x).1 • b k) q ν ≤
      (‖b k‖₊ * (C₀ * (‖L k‖₊ * (1 + Fintype.card ι))) : ℝ≥0) * A := by
    have h := hC₀ _ _ ((L k).comp_memLp' h1) (fun i => (L k).comp_memLp' (h2 i))
      fun i => IsWeakFrameDeriv.clm_comp (J.2 i) (L k)
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (g := fun x => L k (J.1 x).1) (c := ‖b k‖₊)
      (ae_of_all _ fun x => by rw [nnnorm_smul, mul_comm]) _).trans ?_
    rw [ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc, mul_assoc]
    refine mul_le_mul' le_rfl (h.trans (mul_le_mul' le_rfl ((add_le_add
      (hL k fun x => norm_fst_le _) (Finset.sum_le_sum fun i _ =>
        hL k fun x => (norm_le_pi_norm _ i).trans (norm_snd_le _))).trans (le_of_eq ?_))))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast
    ring
  have hrepr : (fun x => (J.1 x).1) = ∑ k, fun x => L k (J.1 x).1 • b k := by
    funext x
    simp [L, b.sum_repr]
  have hle : eLpNorm (fun x => (J.1 x).1) q ν ≤
      (∑ k, ‖b k‖₊ * (C₀ * (‖L k‖₊ * (1 + Fintype.card ι))) : ℝ≥0) * A := by
    rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
    refine le_trans (le_of_eq_of_le (congrArg (fun h => eLpNorm h q ν) hrepr) ?_)
      (Finset.sum_le_sum fun k _ => hk k)
    exact eLpNorm_sum_le (fun k _ =>
      ((L k).continuous.comp_aestronglyMeasurable h1.1).smul_const _) hq1
  exact ⟨⟨h1.1, hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hJ.eLpNorm_lt_top)⟩, hle⟩

end Manifold.SobolevEmbedding
