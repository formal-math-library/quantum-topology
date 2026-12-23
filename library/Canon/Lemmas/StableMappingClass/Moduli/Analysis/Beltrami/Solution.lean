/-
Solutions of the Beltrami equation near the identity, on a square.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Beltrami.Approximation
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Beltrami.Square
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Beltrami.Transfer

/-!
# Solutions of the Beltrami equation near the identity

Let `μ` with `|μ| ≤ ε` be the dilatation of `C¹` coordinates of an open square.  Approximate
solutions `φ`, normalised to mean zero, converge in `L¹` with their derivatives by the
inequality of Poincaré; in each coordinate the limit `z + u` is holomorphic almost everywhere.
This gives a continuously differentiable solution with `u` and its derivatives `O(ε)` in `L¹`.

## Main statements

* `StableMappingClass.Moduli.exists_beltrami_solution`: the solution on the open square.
-/

open Complex Filter Function MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- A sequence which is Cauchy in `L¹` of a set has a limit there. -/
theorem exists_tendsto_setIntegral_norm {f : ℕ → ℂ → ℂ} {S : Set ℂ} {b : ℕ → ℝ}
    (hf : ∀ n, IntegrableOn (f n) S) (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ m n, ∫ z in S, ‖f m z - f n z‖ ≤ b m + b n) :
    ∃ u : ℂ → ℂ, IntegrableOn u S ∧
      Tendsto (fun n => ∫ z in S, ‖f n z - u z‖) atTop (𝓝 0) := by
  set F : ℕ → Lp ℂ 1 (volume.restrict S) := fun n => (hf n).toL1 (f n)
  have hdist : ∀ m n, dist (F m) (F n) ≤ b m + b n := fun m n => by
    rw [dist_eq_norm, ← Integrable.toL1_sub _ _ (hf m) (hf n), L1.norm_of_fun_eq_integral_norm]
    exact h m n
  have hc : CauchySeq F := by
    refine Metric.cauchySeq_iff.2 fun η hη => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hb.eventually (Iio_mem_nhds (half_pos hη)))
    exact ⟨N, fun m hm n hn => (hdist m n).trans_lt (by linarith [hN m hm, hN n hn])⟩
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨u, L1.integrable_coeFn u, (tendsto_iff_dist_tendsto_zero.1 hu).congr fun n => ?_⟩
  rw [dist_eq_norm, L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (F n) u, (hf n).coeFn_toL1] with z h1 h2
  simp only [F] at h1 ⊢
  rw [h1, Pi.sub_apply, h2]

/-- Norms in `L¹` pass to the limit. -/
theorem setIntegral_norm_le_of_tendsto {f : ℕ → ℂ → ℂ} {u : ℂ → ℂ} {S : Set ℂ} {M : ℝ} {b : ℕ → ℝ}
    (hf : ∀ n, IntegrableOn (f n) S) (hu : IntegrableOn u S)
    (hlim : Tendsto (fun n => ∫ z in S, ‖f n z - u z‖) atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 0)) (hM : ∀ n, ∫ z in S, ‖f n z‖ ≤ M + b n) :
    ∫ z in S, ‖u z‖ ≤ M := by
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds
    (by simpa using (hb.const_add M).add hlim) fun n => ?_
  calc ∫ z in S, ‖u z‖ ≤ ∫ z in S, (‖f n z‖ + ‖f n z - u z‖) :=
        integral_mono hu.norm ((hf n).norm.add ((hf n).sub hu).norm) fun z =>
          norm_le_norm_add_norm_sub (f n z) (u z)
    _ = (∫ z in S, ‖f n z‖) + ∫ z in S, ‖f n z - u z‖ :=
        integral_add (hf n).norm ((hf n).sub hu).norm
    _ ≤ M + b n + ∫ z in S, ‖f n z - u z‖ := add_le_add (hM n) le_rfl

/-- The derivative of a `C¹` function which is the `L¹` limit of smooth functions with Cauchy
derivatives is bounded in `L¹` by their bound. -/
theorem setIntegral_norm_fderiv_le_of_tendsto {f : ℕ → ℂ → ℂ} {u : ℂ → ℂ} {U : Set ℂ} {v : ℂ}
    {M : ℝ} {b : ℕ → ℝ} (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) (hui : IntegrableOn u U)
    (hf : ∀ n, ContDiff ℝ 1 (f n)) (hfi : ∀ n, IntegrableOn (f n) U)
    (hdi : ∀ n, IntegrableOn (fun z => fderiv ℝ (f n) z v) U)
    (hlim : Tendsto (fun n => ∫ z in U, ‖f n z - u z‖) atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 0))
    (hC : ∀ m n, ∫ z in U, ‖fderiv ℝ (f m) z v - fderiv ℝ (f n) z v‖ ≤ b m + b n)
    (hM : ∀ n, ∫ z in U, ‖fderiv ℝ (f n) z v‖ ≤ M + b n) :
    IntegrableOn (fun z => fderiv ℝ u z v) U ∧ ∫ z in U, ‖fderiv ℝ u z v‖ ≤ M := by
  obtain ⟨w, hwi, hwlim⟩ := exists_tendsto_setIntegral_norm hdi hb hC
  have hduc : ContinuousOn (fun z => fderiv ℝ u z v) U :=
    (hu.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hae : ∀ᵐ z, z ∈ U → fderiv ℝ u z v - w z = 0 := by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hduc.locallyIntegrableOn hU.measurableSet).sub hwi.locallyIntegrableOn)
      fun t ht htc htU => ?_
    set s : ℂ → ℂ := fun z => (t z : ℂ) with hs
    have hsd : ContDiff ℝ 1 s := ofRealCLM.contDiff.comp (ht.of_le (by simp))
    have hsc : HasCompactSupport s := htc.comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero
    have hsU : tsupport s ⊆ U := (tsupport_comp_subset ofReal_zero t).trans htU
    have hds : Continuous fun z => fderiv ℝ s z v :=
      (hsd.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hdsc : HasCompactSupport fun z => fderiv ℝ s z v := hsc.fderiv_apply ℝ v
    obtain ⟨Ms, hMs⟩ := hsd.continuous.bounded_above_of_compact_support hsc
    obtain ⟨Md, hMd⟩ := hds.bounded_above_of_compact_support hdsc
    -- integration by parts on `U`
    have hparts : ∀ {h : ℂ → ℂ}, ContDiffOn ℝ 1 h U →
        ∫ z in U, fderiv ℝ h z v * s z = -∫ z in U, h z * fderiv ℝ s z v := by
      intro h hh
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
          simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hsU hm)],
        setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
          simp [fderiv_of_notMem_tsupport ℝ fun hm => hz (hsU hm)],
        integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
          (integrable_mul_of_tsupport_subset hU
            ((hh.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)
            hsd.continuous hsc hsU)
          (integrable_mul_of_tsupport_subset hU hh.continuousOn hds hdsc
            ((tsupport_fderiv_apply_subset_tsupport s v).trans hsU))
          (integrable_mul_of_tsupport_subset hU hh.continuousOn hsd.continuous hsc hsU)
          (fun z hz => (hh.differentiableOn one_ne_zero).differentiableAt
            (hU.mem_nhds (hsU hz)))
          (fun z _ => hsd.differentiable one_ne_zero z), neg_neg]
    -- integrals against bounded functions pass to the limit
    have hpass : ∀ {g : ℕ → ℂ → ℂ} {g₀ c : ℂ → ℂ} {K : ℝ}, (∀ n, IntegrableOn (g n) U) →
        IntegrableOn g₀ U → Continuous c → (∀ z, ‖c z‖ ≤ K) →
        Tendsto (fun n => ∫ z in U, ‖g n z - g₀ z‖) atTop (𝓝 0) →
        Tendsto (fun n => ∫ z in U, g n z * c z) atTop (𝓝 (∫ z in U, g₀ z * c z)) := by
      intro g g₀ c K hg hg₀ hc hK hl
      have hi : ∀ {k : ℂ → ℂ}, IntegrableOn k U → IntegrableOn (fun z => k z * c z) U :=
        fun hk => hk.mul_bdd hc.aestronglyMeasurable.restrict (ae_of_all _ hK)
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
        (fun n => ?_) (by simpa using hl.const_mul K))
      rw [← integral_sub (hi (hg n)) (hi hg₀), ← integral_const_mul]
      refine norm_integral_le_of_norm_le (((hg n).sub hg₀).norm.const_mul K)
        (ae_of_all _ fun z => ?_)
      rw [← sub_mul, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hK z) (norm_nonneg _)
    have h1 := hpass hdi hwi hsd.continuous hMs hwlim
    have h2 := (hpass hfi hui hds hMd hlim).neg
    rw [← hparts hu] at h2
    have heq := tendsto_nhds_unique (h1.congr fun n => hparts (hf n).contDiffOn) h2
    have hiu : Integrable fun z => fderiv ℝ u z v * s z :=
      integrable_mul_of_tsupport_subset hU hduc hsd.continuous hsc hsU
    have hiw : IntegrableOn (fun z => w z * s z) U :=
      hwi.mul_bdd hsd.continuous.aestronglyMeasurable.restrict (ae_of_all _ hMs)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun z hz => by
      simp [image_eq_zero_of_notMem_tsupport fun hm => hz (htU hm)]]
    have : ∀ z, t z • (fderiv ℝ u z v - w z) = fderiv ℝ u z v * s z - w z * s z := fun z => by
      simp [hs, Complex.real_smul]; ring
    simp only [this]
    rw [integral_sub hiu.integrableOn hiw, heq, sub_self]
  have hae' : (fun z => fderiv ℝ u z v) =ᵐ[volume.restrict U] w :=
    (ae_restrict_iff' hU.measurableSet).2 (hae.mono fun z hz hzU => sub_eq_zero.1 (hz hzU))
  refine ⟨hwi.congr hae'.symm, ?_⟩
  rw [integral_congr_ae (g := fun z => ‖w z‖) (hae'.mono fun z hz => congrArg norm hz)]
  exact setIntegral_norm_le_of_tendsto hdi hwi hwlim hb hM

/-- **A solution of the Beltrami equation near the identity.**  On an open square of half side
`r`, covered by `C¹` coordinates `g p` of dilatation `μ` with `|μ| ≤ ε ≤ 1/2`, there is a `C¹`
function `F` which is a holomorphic function of each coordinate and differs from the identity,
with its derivatives, by `O(ε)` in `L¹`. -/
theorem exists_beltrami_solution {μ : ℂ → ℂ} {ε r : ℝ} (hr : 0 < r)
    (hμ : AEStronglyMeasurable μ volume) (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hbound : ∀ z, ‖μ z‖ ≤ ε) (g : ℂ → ℂ → ℂ) (V : ℂ → Set ℂ)
    (hV : ∀ p ∈ interior (centredSquare 0 r), IsOpen (V p) ∧ p ∈ V p ∧
      V p ⊆ interior (centredSquare 0 r) ∧ ContDiffOn ℝ 1 (g p) (V p) ∧ InjOn (g p) (V p) ∧
      ∀ z ∈ V p, normSq (wirtingerBar (g p) z) < normSq (wirtinger (g p) z) ∧
        wirtingerBar (g p) z = μ z * wirtinger (g p) z) :
    ∃ F : ℂ → ℂ, ContDiffOn ℝ 1 F (interior (centredSquare 0 r)) ∧
      (∀ p ∈ interior (centredSquare 0 r),
        ∃ k : ℂ → ℂ, DifferentiableOn ℂ k (g p '' V p) ∧ EqOn F (k ∘ g p) (V p)) ∧
      IntegrableOn (fun z => F z - z) (interior (centredSquare 0 r)) ∧
      (∀ v ∈ ({1, I} : Set ℂ),
        IntegrableOn (fun z => fderiv ℝ (fun w => F w - w) z v) (interior (centredSquare 0 r)) ∧
        ∫ z in interior (centredSquare 0 r), ‖fderiv ℝ (fun w => F w - w) z v‖ ≤
          16 * r ^ 2 * ε) ∧
      ∫ z in interior (centredSquare 0 r), ‖F z - z‖ ≤ 64 * r ^ 3 * ε := by
  set Q := centredSquare 0 r
  set U := interior Q
  have hQ : IsCompact Q := isCompact_centredSquare 0 r
  have hU : IsOpen U := isOpen_interior
  have hUQ : U ⊆ Q := interior_subset
  set A := volume.real Q with hAdef
  have hA : A = 4 * r ^ 2 := by rw [hAdef, volume_real_centredSquare 0 hr.le]; ring
  obtain ⟨φ, hφ, hd1, hd2, hc1, hc2, hdef⟩ :=
    exists_seq_almost_beltrami hμ hε₀ hε hbound hQ.measurableSet hQ.measure_ne_top
  have hφ1 : ∀ n, ContDiff ℝ 1 (φ n) := fun n => (hφ n).1.of_le (by simp)
  have hφd : ∀ n z, DifferentiableAt ℝ (φ n) z := fun n z => (hφ1 n).differentiable one_ne_zero z
  set f : ℕ → ℂ → ℂ := fun n z => φ n z - A⁻¹ • ∫ w in Q, φ n w with hfdef
  have hf : ∀ n, ContDiff ℝ 1 (f n) := fun n => (hφ1 n).sub contDiff_const
  have hfQ : ∀ n, IntegrableOn (f n) Q := fun n =>
    (hf n).continuous.continuousOn.integrableOn_compact hQ
  have hfderiv : ∀ n z, fderiv ℝ (f n) z = fderiv ℝ (φ n) z := fun n z => fderiv_sub_const _
  have hdQ : ∀ n v, IntegrableOn (fun z => fderiv ℝ (φ n) z v) Q := fun n v =>
    (((hφ1 n).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).continuousOn.integrableOn_compact hQ
  have hwc : ∀ n, Continuous (wirtinger (φ n)) ∧ Continuous (wirtingerBar (φ n)) := fun n =>
    ⟨(contDiff_wirtinger (hφ n).1).1.continuous, (contDiff_wirtinger (hφ n).1).2.continuous⟩
  have hiQ : ∀ {k : ℂ → ℝ}, Continuous k → IntegrableOn k Q := fun hk =>
    hk.continuousOn.integrableOn_compact hQ
  set b : ℕ → ℝ := fun n => 2 * (Real.sqrt A * (1 / (n + 1)))
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa [b] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      (Real.sqrt A)).const_mul 2
  have hv : ∀ v ∈ ({1, I} : Set ℂ), ∀ k z,
      ‖fderiv ℝ k z v‖ ≤ ‖wirtinger k z‖ + ‖wirtingerBar k z‖ := by
    rintro v (rfl | rfl) k z
    · rw [fderiv_apply_one_eq]
      exact norm_add_le _ _
    · rw [fderiv_apply_I_eq, norm_mul, norm_I, one_mul]
      exact norm_sub_le _ _
  have hbd : ∀ v ∈ ({1, I} : Set ℂ), ∀ n,
      ∫ z in Q, ‖fderiv ℝ (φ n) z v‖ ≤ 16 * r ^ 2 * ε + b n := by
    intro v hv' n
    refine (integral_mono (hdQ n v).norm ((hiQ (hwc n).1.norm).add (hiQ (hwc n).2.norm))
      fun z => hv v hv' (φ n) z).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (hiQ (hwc n).1.norm) (hiQ (hwc n).2.norm)]
    refine (add_le_add (hd1 n) (hd2 n)).trans_eq ?_
    simp only [b, ← hAdef]
    rw [hA]
    ring
  have hbc : ∀ v ∈ ({1, I} : Set ℂ), ∀ m n,
      ∫ z in Q, ‖fderiv ℝ (φ m) z v - fderiv ℝ (φ n) z v‖ ≤ b m + b n := by
    intro v hv' m n
    have hp : ∀ z, ‖fderiv ℝ (φ m) z v - fderiv ℝ (φ n) z v‖ ≤
        ‖wirtinger (φ m) z - wirtinger (φ n) z‖ +
          ‖wirtingerBar (φ m) z - wirtingerBar (φ n) z‖ := fun z => by
      rcases hv' with rfl | rfl
      · rw [fderiv_apply_one_eq, fderiv_apply_one_eq, add_sub_add_comm]
        exact norm_add_le _ _
      · rw [fderiv_apply_I_eq, fderiv_apply_I_eq, ← mul_sub, norm_mul, norm_I, one_mul,
          sub_sub_sub_comm]
        exact norm_sub_le _ _
    refine (integral_mono ((hdQ m v).sub (hdQ n v)).norm
      ((hiQ ((hwc m).1.sub (hwc n).1).norm).add (hiQ ((hwc m).2.sub (hwc n).2).norm)) hp).trans ?_
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [integral_add (hiQ (k := fun z => ‖wirtinger (φ m) z - wirtinger (φ n) z‖)
        ((hwc m).1.sub (hwc n).1).norm)
      (hiQ (k := fun z => ‖wirtingerBar (φ m) z - wirtingerBar (φ n) z‖)
        ((hwc m).2.sub (hwc n).2).norm)]
    refine (add_le_add (hc1 m n) (hc2 m n)).trans_eq ?_
    simp only [b, ← hAdef]
    ring
  -- the approximants converge in `L¹` of the square
  have hfd : ∀ m n, ∫ z in Q, ‖f m z - f n z‖ ≤ 4 * r * b m + 4 * r * b n := by
    intro m n
    have hi : ∀ k, IntegrableOn (φ k) Q := fun k =>
      (hφ1 k).continuous.continuousOn.integrableOn_compact hQ
    have h : ∫ z in Q, ‖φ m z - φ n z - A⁻¹ • ∫ w in Q, (φ m w - φ n w)‖ ≤
        2 * r * ((∫ z in Q, ‖fderiv ℝ (fun w => φ m w - φ n w) z 1‖) +
          ∫ z in Q, ‖fderiv ℝ (fun w => φ m w - φ n w) z I‖) :=
      setIntegral_norm_sub_mean_le ((hφ1 m).sub (hφ1 n)) 0 hr
    simp only [fderiv_fun_sub (hφd m _) (hφd n _), sub_apply] at h
    rw [integral_sub (hi m) (hi n)] at h
    have he : ∀ z, f m z - f n z =
        φ m z - φ n z - A⁻¹ • ((∫ w in Q, φ m w) - ∫ w in Q, φ n w) := fun z => by
      simp only [hfdef, smul_sub]; abel
    simp only [he]
    refine h.trans ?_
    nlinarith [hbc 1 (Or.inl rfl) m n, hbc I (Or.inr rfl) m n]
  obtain ⟨u, hu, hulim⟩ := exists_tendsto_setIntegral_norm hfQ
    (by simpa using hb.const_mul (4 * r) : Tendsto (fun n => 4 * r * b n) atTop (𝓝 0)) hfd
  have hunorm : ∫ z in Q, ‖u z‖ ≤ 64 * r ^ 3 * ε := by
    refine setIntegral_norm_le_of_tendsto hfQ hu hulim
      (by simpa using hb.const_mul (4 * r) : Tendsto (fun n => 4 * r * b n) atTop (𝓝 0))
      fun n => ?_
    refine (setIntegral_norm_sub_mean_le (hφ1 n) 0 hr).trans ?_
    nlinarith [hbd 1 (Or.inl rfl) n, hbd I (Or.inr rfl) n]
  have hlimV : ∀ {S : Set ℂ}, S ⊆ Q →
      Tendsto (fun n => ∫ z in S, ‖f n z - u z‖) atTop (𝓝 0) := fun {S} hS =>
    squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun n => setIntegral_mono_set ((hfQ n).sub hu).norm (ae_of_all _ fun _ => norm_nonneg _)
        hS.eventuallyLE) hulim
  have hidQ : IntegrableOn (fun z : ℂ => z) Q := continuous_id.continuousOn.integrableOn_compact hQ
  -- in each coordinate the limit is holomorphic
  have hloc : ∀ p ∈ U, ∃ k : ℂ → ℂ, DifferentiableOn ℂ k (g p '' V p) ∧
      (fun z => z + u z) =ᵐ[volume.restrict (V p)] k ∘ g p := by
    intro p hp
    obtain ⟨hVo, -, hVU, hgd, hgi, hgz⟩ := hV p hp
    have hVQ : V p ⊆ Q := hVU.trans hUQ
    have hw : ∀ n z, wirtingerBar (fun w => w + f n w) z - μ z * wirtinger (fun w => w + f n w) z =
        wirtingerBar (φ n) z - μ z * (1 + wirtinger (φ n) z) := fun n z => by
      obtain ⟨a1, a2⟩ := wirtinger_add (f := fun w : ℂ => w) (g := f n) differentiableAt_fun_id
        ((hf n).differentiable one_ne_zero z)
      obtain ⟨i1, i2⟩ := wirtinger_of_differentiableAt (f := fun w : ℂ => w) (z := z)
        differentiableAt_fun_id
      rw [a1, a2, i1, i2, deriv_id'', zero_add]
      simp only [wirtinger, wirtingerBar, hfderiv]
    refine exists_differentiableOn_comp_ae_eq (Fn := fun n z => z + f n z) hVo hgd hgi
      (fun z hz => (hgz z hz).1) (fun z hz => (hgz z hz).2) ((hidQ.add hu).mono_set hVQ)
      (fun n => contDiff_id.add (hf n)) (fun n => (hidQ.add (hfQ n)).mono_set hVQ) (fun n => ?_)
      ((hlimV hVQ).congr fun n => by simp) ?_
    · simp only [hw]
      refine IntegrableOn.mono_set (Integrable.sub ((hwc n).2.continuousOn.integrableOn_compact hQ)
        ?_) hVQ
      exact ((continuous_const.add (hwc n).1).continuousOn.integrableOn_compact hQ).bdd_mul
        hμ.restrict (ae_of_all _ hbound)
    · refine squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) hdef
      simp only [hw]
      exact setIntegral_mono_set (Integrable.norm (Integrable.sub
        ((hwc n).2.continuousOn.integrableOn_compact hQ)
        (((continuous_const.add (hwc n).1).continuousOn.integrableOn_compact hQ).bdd_mul
          hμ.restrict (ae_of_all _ hbound)))) (ae_of_all _ fun _ => norm_nonneg _)
        hVQ.eventuallyLE
  choose! k hk hkae using hloc
  set F : ℂ → ℂ := fun z => k z (g z z)
  have hcont : ∀ p ∈ U, ContinuousOn (k p ∘ g p) (V p) := fun p hp =>
    (hk p hp).continuousOn.comp (hV p hp).2.2.2.1.continuousOn (mapsTo_image _ _)
  have hagree : ∀ p ∈ U, EqOn F (k p ∘ g p) (V p) := by
    intro p hp z hz
    have hzU : z ∈ U := (hV p hp).2.2.1 hz
    refine Measure.eqOn_open_of_ae_eq (μ := volume) (U := V z ∩ V p) ?_
      ((hV z hzU).1.inter (hV p hp).1) ((hcont z hzU).mono inter_subset_left)
      ((hcont p hp).mono inter_subset_right) ⟨(hV z hzU).2.1, hz⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left (hkae z hzU),
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hkae p hp)] with y h1 h2
    exact h1.symm.trans h2
  have hFd : ContDiffOn ℝ 1 F U := by
    intro p hp
    obtain ⟨hVo, hpV, -, hgd, hgi, hgz⟩ := hV p hp
    have hWo : IsOpen (g p '' V p) := isOpen_iff_mem_nhds.2 (by
      rintro w ⟨z, hz, rfl⟩
      rw [← map_nhds_eq_of_normSq_lt (hgd.contDiffAt (hVo.mem_nhds hz)) (hgz z hz).1]
      exact image_mem_map (hVo.mem_nhds hz))
    have hkd : ContDiffAt ℝ 1 (k p) (g p p) :=
      ((hk p hp).contDiffOn hWo |>.contDiffAt
        (hWo.mem_nhds (mem_image_of_mem _ hpV))).restrict_scalars ℝ
    exact ((hkd.comp p (hgd.contDiffAt (hVo.mem_nhds hpV))).congr_of_eventuallyEq
      ((hagree p hp).eventuallyEq_of_mem (hVo.mem_nhds hpV))).contDiffWithinAt
  have hae : (fun z => F z - z) =ᵐ[volume.restrict U] u := by
    obtain ⟨S, hSU, hS, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := U) (f := V)
      fun p hp => mem_nhdsWithin_of_mem_nhds ((hV p hp).1.mem_nhds (hV p hp).2.1)
    rw [Filter.EventuallyEq, ae_restrict_iff' hU.measurableSet]
    have hall : ∀ᵐ z, ∀ p ∈ S, z ∈ V p → z + u z = k p (g p z) := (ae_ball_iff hS).2 fun p hp =>
      (ae_restrict_iff' (hV p (hSU hp)).1.measurableSet).1 (hkae p (hSU hp))
    filter_upwards [hall] with z hz hzU
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 (hcov hzU)
    rw [hagree p (hSU hp) hzp, Function.comp_apply, ← hz p hp hzp, add_sub_cancel_left]
  have hint : IntegrableOn (fun z => F z - z) U := (hu.mono_set hUQ).congr hae.symm
  refine ⟨F, hFd, fun p hp => ⟨k p, hk p hp, hagree p hp⟩, hint, fun v hv' => ?_, ?_⟩
  · refine setIntegral_norm_fderiv_le_of_tendsto hU (hFd.sub contDiffOn_id) hint hf
      (fun n => (hfQ n).mono_set hUQ)
      (fun n => by simpa only [hfderiv] using (hdQ n v).mono_set hUQ)
      ((hlimV hUQ).congr fun n => integral_congr_ae (hae.mono fun z hz => by simp only [hz]))
      hb (fun m n => ?_) fun n => ?_
    · simp only [hfderiv]
      exact (setIntegral_mono_set ((hdQ m v).sub (hdQ n v)).norm
        (ae_of_all _ fun _ => norm_nonneg _) hUQ.eventuallyLE).trans (hbc v hv' m n)
    · simp only [hfderiv]
      exact (setIntegral_mono_set (hdQ n v).norm (ae_of_all _ fun _ => norm_nonneg _)
        hUQ.eventuallyLE).trans (hbd v hv' n)
  · rw [integral_congr_ae (g := fun z => ‖u z‖) (hae.mono fun z hz => congrArg norm hz)]
    exact (setIntegral_mono_set hu.norm (ae_of_all _ fun _ => norm_nonneg _)
      hUQ.eventuallyLE).trans hunorm

end StableMappingClass.Moduli
