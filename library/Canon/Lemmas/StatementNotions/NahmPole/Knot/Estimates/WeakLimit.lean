/-
Limits of almost eigenfunctions of the angular operator.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Limit
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Pieces

/-!
# Limits of almost eigenfunctions

A limit in square mean of sections `h n` with `T h n - λ h n → 0` weakly gives a weak solution
`R ^ (-λ) h` of the system of degree `-1 - λ`, so it vanishes unless this is a root.

## Main results

* `KapustinWitten.KnotEstimate.System.eq_zero_of_limit`: it vanishes.
-/

open Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace ContDiff

noncomputable section

namespace KapustinWitten.KnotEstimate

/-- The distance vanishes only at the origin. -/
theorem radius_pos_of_ne {x : Fin 3 → ℝ} (hx : x ≠ 0) : 0 < radius x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  exact Real.sqrt_pos.2 (Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩)

/-- A power of the distance has a radial derivative. -/
theorem hasFDerivAt_radius_rpow (p : ℝ) {x : Fin 3 → ℝ} (hx : x ∈ upperThree) :
    HasFDerivAt (fun y => radius y ^ p) ((p * radius x ^ (p - 2)) •
      ∑ b, x b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) b) x := by
  refine ((hasFDerivAt_radius hx).rpow_const (p := p) (Or.inl (radius_pos hx).ne')).congr_fderiv ?_
  simp only [Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  rw [show p - 2 = p - 1 - 1 by ring, Real.rpow_sub_one (radius_pos hx).ne' (p - 1)]
  ring

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A function smooth on the half space that vanishes with a test function is a test function. -/
theorem isTest_of_support {ψ g : (Fin 3 → ℝ) → F} (hψ : IsTest ψ)
    (hg : ContDiffOn ℝ ∞ g upperThree) (h0 : ∀ x, ψ x = 0 → g x = 0) : IsTest g := by
  have hsub : tsupport g ⊆ tsupport ψ := closure_mono fun x hx h => hx (h0 x h)
  refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, hψ.2.1.of_isClosed_subset (isClosed_tsupport _)
    hsub, hsub.trans hψ.2.2⟩
  by_cases hx : x ∈ tsupport ψ
  · exact hg.contDiffAt (isOpen_upperThree.mem_nhds (hψ.2.2 hx))
  · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
    exact h0 y hy

omit [InnerProductSpace ℝ F] in
/-- A compact set off the origin lies in an annulus. -/
theorem exists_lintegral_sq_le {K : Set (Fin 3 → ℝ)} (hK : IsCompact K) (h0 : 0 ∉ K) :
    ∃ a b : ℝ, 0 < a ∧ ∀ h : (Fin 3 → ℝ) → F,
      ∫⁻ x in K ∩ upperThree, ENNReal.ofReal (‖h x‖ ^ 2) ≤
        ENNReal.ofReal b * ∫⁻ x, (Icc a b).indicator 1 (radius x) * density h x := by
  obtain ⟨b, hb⟩ := (hK.image continuous_radius).bddAbove
  obtain ⟨a, ha, hab⟩ : ∃ a, 0 < a ∧ ∀ x ∈ K, a ≤ radius x := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun x hx => (notMem_empty x hx).elim⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne continuous_radius.continuousOn
      exact ⟨radius x₀, radius_pos_of_ne fun h => h0 (h ▸ hx₀), fun x hx => hmin hx⟩
  refine ⟨a, b, ha, fun h => ?_⟩
  rw [← lintegral_indicator (hK.isClosed.measurableSet.inter isOpen_upperThree.measurableSet),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ K ∩ upperThree
  · have hR := radius_pos hx.2
    have hxb : radius x ≤ b := hb (mem_image_of_mem _ hx.1)
    simp only [indicator_of_mem hx, indicator_of_mem
        (show radius x ∈ Icc a b from ⟨hab x hx.1, hxb⟩),
      density, indicator_of_mem hx.2, Pi.one_apply, one_mul,
      ← ENNReal.ofReal_mul (hR.le.trans hxb)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_assoc, ← div_eq_mul_inv]
    exact le_mul_of_one_le_left (sq_nonneg _) ((one_le_div hR).2 hxb)
  · simp [indicator_of_notMem hx]

/-- Square integrability of a limit and convergence in square mean off the origin. -/
theorem integrableOn_sq_limit {f : ℕ → (Fin 3 → ℝ) → F} {g : (Fin 3 → ℝ) → F}
    (hc : ∀ n, ContinuousOn (f n) upperThree)
    (hhom : ∀ n, ∀ c : ℝ, 0 < c → ∀ x ∈ upperThree, f n (c • x) = c⁻¹ • f n x)
    (hfin : ∀ n, baseMass (f n) ≠ ⊤)
    (hg : AEStronglyMeasurable g (volume.restrict upperThree))
    (hlim : ∀ a b : ℝ, 0 < a → Tendsto
      (fun n => ∫⁻ x, (Icc a b).indicator 1 (radius x) * density (f n - g) x) atTop (𝓝 0))
    {K : Set (Fin 3 → ℝ)} (hK : IsCompact K) (h0 : 0 ∉ K) :
    IntegrableOn (fun x => ‖g x‖ ^ 2) (K ∩ upperThree) ∧
      (∀ n, IntegrableOn (fun x => ‖f n x - g x‖ ^ 2) (K ∩ upperThree)) ∧
      Tendsto (fun n => ∫ x in K ∩ upperThree, ‖f n x - g x‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨a, b, ha, hle⟩ := exists_lintegral_sq_le (F := F) hK h0
  set μ := volume.restrict (K ∩ upperThree)
  have hμ : μ ≤ volume.restrict upperThree := Measure.restrict_mono inter_subset_right le_rfl
  have hfm : ∀ n, AEStronglyMeasurable (f n) μ := fun n =>
    ((hc n).aestronglyMeasurable isOpen_upperThree.measurableSet).mono_measure hμ
  have hgm := hg.mono_measure hμ
  have hκ : profileRatio ((Icc a b).indicator 1) ≠ ⊤ := ENNReal.div_ne_top
    (profileLength_ne_top (a := a) (b := b) ha 1 fun s => by simp [Pi.one_def]) annulusLength_ne.1
  have hfi : ∀ n, IntegrableOn (fun x => ‖f n x‖ ^ 2) (K ∩ upperThree) := fun n => by
    refine lintegral_ofReal_ne_top_iff_integrable ((hfm n).norm.pow 2)
      (ae_of_all _ fun x => sq_nonneg _) |>.1 (ne_top_of_le_ne_top ?_ (hle (f n)))
    rw [lintegral_profile (hc n) (hhom n) (measurable_annulus a b)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hκ (hfin n))
  have htend : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (‖f n x - g x‖ ^ 2) ∂μ) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal b) (hlim a b ha)
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => zero_le)
      fun n => hle (f n - g)
  have hgi : IntegrableOn (fun x => ‖g x‖ ^ 2) (K ∩ upperThree) := by
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 from zero_lt_one))).exists
    have hdi : Integrable (fun x => ‖f n x - g x‖ ^ 2) μ :=
      lintegral_ofReal_ne_top_iff_integrable (((hfm n).sub hgm).norm.pow 2)
        (ae_of_all _ fun x => sq_nonneg _) |>.1 (hn.trans ENNReal.one_lt_top).ne
    refine ((hdi.const_mul 2).add (Integrable.const_mul (hfi n) 2)).mono' (hgm.norm.pow 2)
      (ae_of_all _ fun x => ?_)
    have h1 : ‖g x‖ ≤ ‖f n x‖ + ‖f n x - g x‖ := norm_le_insert (f n x) (g x)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    show ‖g x‖ ^ 2 ≤ 2 * ‖f n x - g x‖ ^ 2 + 2 * ‖f n x‖ ^ 2
    nlinarith [pow_le_pow_left₀ (norm_nonneg (g x)) h1 2,
      sq_nonneg (‖f n x‖ - ‖f n x - g x‖)]
  have hdi : ∀ n, IntegrableOn (fun x => ‖f n x - g x‖ ^ 2) (K ∩ upperThree) := fun n => by
    refine ((Integrable.const_mul (hfi n) 2).add (Integrable.const_mul hgi 2)).mono'
      (((hfm n).sub hgm).norm.pow 2) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    show ‖f n x - g x‖ ^ 2 ≤ 2 * ‖f n x‖ ^ 2 + 2 * ‖g x‖ ^ 2
    nlinarith [pow_le_pow_left₀ (norm_nonneg (f n x - g x)) (norm_sub_le (f n x) (g x)) 2,
      sq_nonneg (‖f n x‖ - ‖g x‖)]
  refine ⟨hgi, hdi, ?_⟩
  have e : ∀ n, ∫ x, ‖f n x - g x‖ ^ 2 ∂μ = (∫⁻ x, ENNReal.ofReal (‖f n x - g x‖ ^ 2) ∂μ).toReal :=
    fun n => integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _)
      (hdi n).aestronglyMeasurable
  simp only [e, μ] at htend ⊢
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend

end KapustinWitten.KnotEstimate

namespace KapustinWitten.KnotEstimate.System

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (S : System F)

/-- **Limits of almost eigenfunctions vanish.** -/
theorem eq_zero_of_limit [FiniteDimensional ℝ F] {l : ℝ} (hl : ¬S.HasRoot (-1 - l))
    {h : ℕ → (Fin 3 → ℝ) → F} {g : (Fin 3 → ℝ) → F}
    (hs : ∀ n, ContDiffOn ℝ ∞ (h n) upperThree)
    (hhom : ∀ n, ∀ c : ℝ, 0 < c → ∀ x ∈ upperThree, h n (c • x) = c⁻¹ • h n x)
    (hfin : ∀ n, baseMass (h n) ≠ ⊤)
    (hg : AEStronglyMeasurable g (volume.restrict upperThree))
    (hghom : ∀ c : ℝ, 0 < c → ∀ᵐ x ∂volume.restrict upperThree, g (c • x) = c⁻¹ • g x)
    (hlim : ∀ a b : ℝ, 0 < a → Tendsto
      (fun n => ∫⁻ x, (Icc a b).indicator 1 (radius x) * density (h n - g) x) atTop (𝓝 0))
    (hw : ∀ η, IsTest η → Tendsto
      (fun n => ∫ x, (radius x)⁻¹ * ⟪S.angular (h n) x - l • h n x, η x⟫) atTop (𝓝 0)) :
    g =ᵐ[volume.restrict upperThree] 0 := by
  have hU := isOpen_upperThree
  have hL2 := fun {K} => integrableOn_sq_limit (fun n => (hs n).continuousOn) hhom hfin hg hlim
    (K := K)
  set k : (Fin 3 → ℝ) → F := fun x => radius x ^ (-l) • g x with hk
  have hpc : ContinuousOn (fun x => radius x ^ (-l)) upperThree :=
    continuous_radius.continuousOn.rpow_const
    fun x hx => Or.inl (radius_pos hx).ne'
  have hrk : ∀ (c : ℝ) (x : Fin 3 → ℝ) (p : F), 0 < c →
      radius (c • x) ^ (-l) • c⁻¹ • p = c ^ (-1 - l) • radius x ^ (-l) • p := fun c x p hc => by
    rw [radius_smul hc.le, Real.mul_rpow hc.le (show 0 ≤ radius x from Real.sqrt_nonneg _),
      smul_smul, smul_smul,
      show -1 - l = -l + -1 by ring, Real.rpow_add hc, Real.rpow_neg_one]
    congr 1
    ring
  have h0 : k =ᵐ[volume.restrict upperThree] 0 := by
    refine S.eq_zero_of_weak hl ((hpc.aestronglyMeasurable hU.measurableSet).smul hg)
      (fun K hK h0 => ?_) (fun c hc => ?_) fun ψ hψ hψc hψs => ?_
    · obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
        (f := fun x => radius x ^ (-l)) (continuous_radius.continuousOn.rpow_const fun x hx =>
          Or.inl (radius_pos_of_ne fun h => h0 (h ▸ hx)).ne')
      refine ((hL2 hK h0).1.const_mul (M ^ 2)).mono'
        (((hpc.aestronglyMeasurable hU.measurableSet).smul hg).norm.pow 2 |>.mono_measure
          (Measure.restrict_mono inter_subset_right le_rfl)) ?_
      filter_upwards [ae_restrict_mem (hK.isClosed.measurableSet.inter hU.measurableSet)] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_smul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hM x hx.1) 2)
        (sq_nonneg _)
    · filter_upwards [hghom c hc] with x hx
      simp only [k, hx, hrk c x (g x) hc]
    · set K := tsupport ψ
      set H := S.opThreeAdj ψ
      set W : (Fin 3 → ℝ) → F := fun x => radius x ^ (-l) • H x
      set η : (Fin 3 → ℝ) → F := fun x => radius x ^ (-l - 1) • S.radialAdj x (ψ x)
      have hη : IsTest η := isTest_of_support ⟨hψ, hψc, hψs⟩ (fun x hx => ((((contDiffAt_radius
          hx).rpow_const_of_ne (radius_pos hx).ne').smul
          ((ContDiff.sum fun b _ => (contDiff_apply ℝ ℝ b).smul contDiff_const).contDiffAt.clm_apply
            hψ.contDiffAt))).contDiffWithinAt) fun x hx => by simp [η, hx]
      have h0K : (0 : Fin 3 → ℝ) ∉ K := fun h => lt_irrefl (0 : ℝ) (hψs h)
      have hKU : K ∩ upperThree = K := inter_eq_left.2 hψs
      have hH0 : ∀ x ∉ K, H x = 0 := fun x hx => by
        simp [H, opThreeAdj, fderiv_of_notMem_tsupport ℝ hx, image_eq_zero_of_notMem_tsupport hx]
      have hHc : ContinuousOn H upperThree :=
        ((continuous_finsetSum _ fun b _ => (S.spatialAdj b).continuous.comp
          ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)).neg.continuousOn).add
          (S.contDiffOn_zero.continuousOn.clm_apply hψ.continuous.continuousOn)
      have hWi : IntegrableOn (fun x => ‖W x‖ ^ 2) K :=
        ((((hpc.smul hHc).norm.pow 2).mono hψs)).integrableOn_compact hψc
      obtain ⟨hgi, hdi, hdt⟩ := hL2 hψc h0K
      rw [hKU] at hgi hdt
      replace hdi : ∀ n, IntegrableOn (fun x => ‖h n x - g x‖ ^ 2) K := fun n => hKU ▸ hdi n
      have hμ : volume.restrict K ≤ volume.restrict upperThree := Measure.restrict_mono hψs le_rfl
      have hWm : AEStronglyMeasurable W (volume.restrict K) :=
        ((hpc.smul hHc).aestronglyMeasurable hU.measurableSet).mono_measure hμ
      have hgW : IntegrableOn (fun x => ⟪g x, W x⟫) K := by
        refine (hgi.add hWi).mono' ((hg.mono_measure hμ).inner hWm) (ae_of_all _ fun x => ?_)
        refine (abs_real_inner_le_norm _ _).trans ?_
        show ‖g x‖ * ‖W x‖ ≤ ‖g x‖ ^ 2 + ‖W x‖ ^ 2
        nlinarith [sq_nonneg (‖g x‖ - ‖W x‖), mul_nonneg (norm_nonneg (g x)) (norm_nonneg (W x))]
      have key : ∀ n, ∫ x in K, ⟪h n x, W x⟫ =
          ∫ x, (radius x)⁻¹ * ⟪S.angular (h n) x - l • h n x, η x⟫ := fun n => by
        set kn : (Fin 3 → ℝ) → F := fun x => radius x ^ (-l) • h n x
        have hkn : ContDiffOn ℝ ∞ kn upperThree := fun x hx =>
          ((((contDiffAt_radius hx).rpow_const_of_ne (radius_pos hx).ne')).smul
            ((hs n).contDiffAt (hU.mem_nhds hx))).contDiffWithinAt
        have hkhom : ∀ c : ℝ, 0 < c → ∀ x ∈ upperThree, kn (c • x) = c ^ (-1 - l) • kn x :=
          fun c hc x hx => by simp only [kn, hhom n c hc x hx, hrk c x (h n x) hc]
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [W, hH0 x hx]]
        calc ∫ x, ⟪h n x, W x⟫ = ∫ x, ⟪kn x, H x⟫ := by
              simp only [W, kn, real_inner_smul_left, real_inner_smul_right]
          _ = ∫ x, ⟪S.opThree kn x, ψ x⟫ :=
              S.integral_inner_opThreeAdj (hkn.of_le (by simp)) (hψ.of_le (by simp)) hψc hψs
          _ = _ := by
              refine integral_congr_ae (ae_of_all _ fun x => ?_)
              by_cases hx : x ∈ K
              · have hR := radius_pos (hψs hx)
                have hd : DifferentiableAt ℝ (h n) x :=
                  ((hs n).contDiffAt (hU.mem_nhds (hψs hx))).differentiableAt (by simp)
                have e : S.radialAdj x (S.opThree kn x) =
                    radius x ^ (-l) • (S.angular (h n) x - l • h n x) := by
                  rw [S.radialAdj_opThree, fderiv_self_of_homogeneous hkhom (hψs hx)
                    ((hkn.contDiffAt (hU.mem_nhds (hψs hx))).differentiableAt (by simp)),
                    S.angular_smul hd (hasFDerivAt_radius_rpow (-l) (hψs hx))]
                  simp only [kn]
                  module
                have e' : radius x ^ 2 * ⟪S.opThree kn x, ψ x⟫ = radius x ^ (-l) *
                    ⟪S.angular (h n) x - l • h n x, S.radialAdj x (ψ x)⟫ := by
                  rw [← S.inner_radialAdj_radialAdj, e, real_inner_smul_left]
                simp only [η, real_inner_smul_right, Real.rpow_sub_one hR.ne' (-l)]
                field_simp
                linear_combination e'
              · simp [η, image_eq_zero_of_notMem_tsupport hx]
      have hconv : Tendsto (fun n => ∫ x in K, ⟪h n x, W x⟫) atTop
          (𝓝 (∫ x in K, ⟪g x, W x⟫)) := by
        rw [← tendsto_sub_nhds_zero_iff, Metric.tendsto_nhds]
        intro ε hε
        set B := ∫ x in K, ‖W x‖ ^ 2
        have hB : 0 ≤ B := integral_nonneg fun x => sq_nonneg _
        set s := (B + 1) / ε
        have hs0 : 0 < s := by positivity
        filter_upwards [hdt.eventually (gt_mem_nhds (show (0 : ℝ) < ε / (2 * s) by positivity))]
          with n hn
        have hhW : IntegrableOn (fun x => ⟪h n x, W x⟫) K :=
          ((((hs n).continuousOn.inner (hpc.smul hHc))).mono hψs).integrableOn_compact hψc
        rw [dist_zero_right, Real.norm_eq_abs, ← integral_sub hhW hgW]
        refine lt_of_le_of_lt (abs_integral_le_integral_abs.trans (integral_mono
          (hhW.sub hgW).abs (((hdi n).const_mul s).add (hWi.const_mul (4 * s)⁻¹)) fun x => ?_)) ?_
        · show |⟪h n x, W x⟫ - ⟪g x, W x⟫| ≤ _
          rw [← inner_sub_left]
          refine (abs_real_inner_le_norm _ _).trans ?_
          show _ ≤ s * ‖h n x - g x‖ ^ 2 + (4 * s)⁻¹ * ‖W x‖ ^ 2
          rw [← mul_le_mul_iff_right₀ (show (0 : ℝ) < 4 * s by positivity)]
          field_simp
          nlinarith [sq_nonneg (2 * s * ‖h n x - g x‖ - ‖W x‖)]
        · show ∫ x in K, (s * ‖h n x - g x‖ ^ 2 + (4 * s)⁻¹ * ‖W x‖ ^ 2) < ε
          rw [integral_add ((hdi n).const_mul s) (hWi.const_mul _), integral_const_mul,
            integral_const_mul]
          calc s * (∫ x in K, ‖h n x - g x‖ ^ 2) + (4 * s)⁻¹ * B
              < s * (ε / (2 * s)) + ε / 2 := add_lt_add_of_lt_of_le
                (mul_lt_mul_of_pos_left hn hs0) (by
                  rw [inv_mul_le_iff₀ (by positivity),
                    show 4 * s * (ε / 2) = 2 * (B + 1) by simp only [s]; field_simp; ring]
                  linarith)
            _ = ε := by field_simp; ring
      have hzero := tendsto_nhds_unique hconv ((hw η hη).congr fun n => (key n).symm)
      rw [← hzero, setIntegral_eq_integral_of_forall_compl_eq_zero
        fun x hx => by simp [W, hH0 x hx]]
      simp only [k, W, H, real_inner_smul_left, real_inner_smul_right]
  filter_upwards [h0, ae_restrict_mem hU.measurableSet] with x hx hxU
  exact (smul_eq_zero.1 hx).resolve_left (Real.rpow_pos_of_pos (radius_pos hxU) _).ne'

end KapustinWitten.KnotEstimate.System

end
