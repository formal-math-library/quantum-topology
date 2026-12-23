/-
Local solutions of the Beltrami equation factor through normalised solutions.
-/
import Canon.Lemmas.Kleinian.Teichmueller.Solution
import Canon.Lemmas.MeasurableRiemannMapping.AreaFormula
import Canon.Lemmas.MeasurableRiemannMapping.Closure
import Canon.Lemmas.MeasurableRiemannMapping.Smoothing

/-!
# Local solutions

A continuous function on an open set `W` with weak derivatives there of bounded dilatation is a
holomorphic function of a normalised quasiconformal map of the plane: cut off near a point it is a
function with weak derivatives on the plane, and composed with the inverse of the normalised
solution of its coefficient it is weakly, hence genuinely, holomorphic.

## Main results

* `MeasurableRiemann.differentiableOn_comp_symm`: a local solution is a holomorphic function of the
  normalised one.
* `MeasurableRiemann.exists_differentiableOn_factor`: the factorisation.
-/

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff
open StableMappingClass.Moduli

noncomputable section

namespace MeasurableRiemann

variable {k : ℝ} {g p q : ℂ → ℂ} {W : Set ℂ}

/-- A cut-off local solution has weak derivatives on the plane. -/
theorem hasWeakWirtinger_cutoff (hW : IsOpen W) (hg : ContinuousOn g W)
    (hmem : ∀ K ⊆ W, IsCompact K → MemLp p 2 (volume.restrict K) ∧ MemLp q 2 (volume.restrict K))
    (hl : ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W →
      ∫ z, g z * wirtinger φ z = -∫ z, p z * φ z)
    (hr : ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W →
      ∫ z, g z * wirtingerBar φ z = -∫ z, q z * φ z)
    {χ : ℂ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχW : tsupport χ ⊆ W) :
    Continuous (fun z => g z * χ z) ∧ HasWeakWirtinger (fun z => g z * χ z)
      (fun z => p z * χ z + g z * wirtinger χ z)
      (fun z => q z * χ z + g z * wirtingerBar χ z) := by
  obtain ⟨hχ1, hχ2⟩ := contDiff_wirtinger hχ
  have hd : ∀ z, DifferentiableAt ℝ χ z := fun z => hχ.differentiable (by simp) z
  have hmul : ∀ {a : ℂ → ℂ}, Continuous a → tsupport a ⊆ W → Continuous fun z => g z * a z :=
    fun {a} ha hs => continuous_iff_continuousAt.2 fun z => by
      by_cases hz : z ∈ W
      · exact (hg.continuousAt (hW.mem_nhds hz)).mul ha.continuousAt
      · refine (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hs h)] with x hx
        simp [hx]
  have hs1 : tsupport (wirtinger χ) ⊆ tsupport χ :=
    closure_minimal (fun z hz => by_contra fun h => hz (wirtinger_of_notMem_tsupport h).1)
      (isClosed_tsupport χ)
  have hs2 : tsupport (wirtingerBar χ) ⊆ tsupport χ :=
    closure_minimal (fun z hz => by_contra fun h => hz (wirtinger_of_notMem_tsupport h).2)
      (isClosed_tsupport χ)
  have hpχ : ∀ {r a : ℂ → ℂ}, MemLp r 2 (volume.restrict (tsupport χ)) → Continuous a →
      tsupport a ⊆ tsupport χ → MemLp (fun z => r z * a z) 2 volume := fun {r a} hr' ha hs => by
    obtain ⟨M, hM⟩ := ha.bounded_above_of_compact_support
      (hχc.of_isClosed_subset (isClosed_tsupport a) hs)
    have h : MemLp (fun z => r z * a z) 2 (volume.restrict (tsupport χ)) :=
      hr'.of_le_mul (c := M) (hr'.1.mul ha.aestronglyMeasurable) (ae_of_all _ fun z => by
        rw [norm_mul, mul_comm M]; gcongr; exact hM z)
    have hsupp : (tsupport χ).indicator (fun z => r z * a z) = fun z => r z * a z :=
      indicator_eq_self.2 fun z hz => hs (subset_tsupport a fun e => hz (by simp [e]))
    rw [← memLp_indicator_iff_restrict (isClosed_tsupport χ).measurableSet, hsupp] at h
    exact h
  have hgd : ∀ {a : ℂ → ℂ}, Continuous a → tsupport a ⊆ tsupport χ →
      MemLp (fun z => g z * a z) 2 volume := fun {a} ha hs =>
    (hmul ha (hs.trans hχW)).memLp_of_hasCompactSupport
      (hχc.mono' fun z hz => hs (subset_tsupport a fun e => hz (by simp [e])))
  obtain ⟨hp2, hq2⟩ := hmem _ hχW hχc
  have P1 := hpχ hp2 hχ.continuous Subset.rfl
  have Q1 := hpχ hq2 hχ.continuous Subset.rfl
  have P2 := hgd hχ1.continuous hs1
  have Q2 := hgd hχ2.continuous hs2
  refine ⟨hmul hχ.continuous hχW, fun K _ => (P1.add P2).restrict K,
    fun K _ => (Q1.add Q2).restrict K, fun φ hφ hc => ?_, fun φ hφ hc => ?_⟩
  all_goals
    have hcχ : HasCompactSupport fun z => χ z * φ z := hχc.mul_right
    have hsχ : tsupport (fun z => χ z * φ z) ⊆ W :=
      (closure_mono (support_mul_subset_left χ φ)).trans hχW
    have hint : ∀ {r : ℂ → ℂ}, MemLp r 2 volume → Integrable fun z => r z * φ z := fun hr' =>
      hr'.integrable_mul (hφ.continuous.memLp_of_hasCompactSupport (p := 2) hc)
    have hint' : ∀ {a : ℂ → ℂ}, Continuous a → tsupport a ⊆ W → HasCompactSupport a →
        Integrable fun z => g z * a z := fun {a} ha hs hac =>
      (hmul ha hs).integrable_of_hasCompactSupport hac.mul_left
    have hsd : tsupport (wirtinger fun z => χ z * φ z) ⊆ tsupport (fun z => χ z * φ z) ∧
        tsupport (wirtingerBar fun z => χ z * φ z) ⊆ tsupport (fun z => χ z * φ z) :=
      ⟨closure_minimal (fun z hz => by_contra fun h => hz (wirtinger_of_notMem_tsupport h).1)
          (isClosed_tsupport _),
        closure_minimal (fun z hz => by_contra fun h => hz (wirtinger_of_notMem_tsupport h).2)
          (isClosed_tsupport _)⟩
    have hdφ : ∀ z, DifferentiableAt ℝ φ z := fun z => hφ.differentiable (by simp) z
  · calc ∫ z, g z * χ z * wirtinger φ z
        = (∫ z, g z * wirtinger (fun z => χ z * φ z) z) - ∫ z, g z * wirtinger χ z * φ z := by
          rw [← integral_sub (hint' (contDiff_wirtinger (hχ.mul hφ)).1.continuous
            (hsd.1.trans hsχ)
            (hasCompactSupport_wirtinger hcχ).1) (hint P2)]
          exact integral_congr_ae (ae_of_all _ fun z => by
            simp only [(wirtinger_mul (hd z) (hdφ z)).1]; ring)
      _ = -((∫ z, p z * χ z * φ z) + ∫ z, g z * wirtinger χ z * φ z) := by
          rw [hl _ (hχ.mul hφ) hcχ hsχ, neg_add, sub_eq_add_neg]
          simp only [mul_assoc]
      _ = _ := by
          rw [← integral_add (hint P1) (hint P2)]
          simp only [add_mul]
  · calc ∫ z, g z * χ z * wirtingerBar φ z
        = (∫ z, g z * wirtingerBar (fun z => χ z * φ z) z) -
            ∫ z, g z * wirtingerBar χ z * φ z := by
          rw [← integral_sub (hint' (contDiff_wirtinger (hχ.mul hφ)).2.continuous
            (hsd.2.trans hsχ)
            (hasCompactSupport_wirtinger hcχ).2) (hint Q2)]
          exact integral_congr_ae (ae_of_all _ fun z => by
            simp only [(wirtinger_mul (hd z) (hdφ z)).2]; ring)
      _ = -((∫ z, q z * χ z * φ z) + ∫ z, g z * wirtingerBar χ z * φ z) := by
          rw [hr _ (hχ.mul hφ) hcχ hsχ, neg_add, sub_eq_add_neg]
          simp only [mul_assoc]
      _ = _ := by
          rw [← integral_add (hint Q1) (hint Q2)]
          simp only [add_mul]

/-- **Local solutions.**  A continuous local solution of a Beltrami equation is a holomorphic
function of the normalised solution. -/
theorem differentiableOn_comp_symm (h₀ : 0 ≤ k) (h₁ : k < 1) (hW : IsOpen W) (hg : ContinuousOn g W)
    (hmem : ∀ K ⊆ W, IsCompact K → MemLp p 2 (volume.restrict K) ∧ MemLp q 2 (volume.restrict K))
    (hl : ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W →
      ∫ z, g z * wirtinger φ z = -∫ z, p z * φ z)
    (hr : ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W →
      ∫ z, g z * wirtingerBar φ z = -∫ z, q z * φ z)
    {μ pF : ℂ → ℂ} (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z, ‖μ z‖ ≤ k)
    (hqμ : ∀ᵐ z, z ∈ W → q z = μ z * p z) {F : ℂ ≃ₜ ℂ} (F0 : F 0 = 0) (F1 : F 1 = 1)
    (hF : HasWeakWirtinger F pF fun z => μ z * pF z) :
    DifferentiableOn ℂ (fun w => g (F.symm w)) (F '' W) := by
  have hlμ := locallyIntegrable_of_ae_bound hμm hμb
  choose e he hs hbel using fun n => exists_smooth_normalised h₁ (contDiff_mollifyCutoff hlμ n)
    (hasCompactSupport_mollifyCutoff (g := μ) n) (norm_mollifyCutoff_le hμb n)
  obtain ⟨σ, hσ, hu⟩ := exists_subseq_tendsto_of_coefficients h₀ h₁
    (fun n => (contDiff_mollifyCutoff hlμ n).continuous) (norm_mollifyCutoff_le hμb) hμm hμb
    (ae_tendsto_mollifyCutoff hlμ) he hs hbel F0 F1 hF (ae_of_all _ fun z => rfl)
  rintro _ ⟨z₀, hz₀, rfl⟩
  obtain ⟨r, hr0, hrW⟩ := nhds_basis_closedBall.mem_iff.1 (hW.mem_nhds hz₀)
  set b : ContDiffBump z₀ := ⟨r / 2, r, by linarith, by linarith⟩
  set χ : ℂ → ℂ := fun z => (b z : ℂ)
  have hχ : ContDiff ℝ ∞ χ := ofRealCLM.contDiff.comp b.contDiff
  have hχts : tsupport χ ⊆ W := by
    have : tsupport χ = tsupport b := by simp [tsupport, Function.support, χ]
    rw [this, b.tsupport_eq]
    exact hrW
  have hone : ∀ z ∈ ball z₀ (r / 2), χ z = 1 ∧ wirtinger χ z = 0 ∧ wirtingerBar χ z = 0 :=
    fun z hz => by
      have h1 : χ =ᶠ[𝓝 z] fun _ => 1 := by
        filter_upwards [isOpen_ball.mem_nhds hz] with x hx
        simp [χ, b.one_of_mem_closedBall (ball_subset_closedBall hx)]
      obtain ⟨e1, e2⟩ := wirtinger_congr h1
      exact ⟨h1.eq_of_nhds, by rw [e1]; simp [wirtinger], by rw [e2]; simp [wirtingerBar]⟩
  obtain ⟨hGc, hG⟩ := hasWeakWirtinger_cutoff hW hg hmem hl hr hχ
    (b.hasCompactSupport.comp_left ofReal_zero) hχts
  set U := F '' ball z₀ (r / 2)
  have hU : IsOpen U := F.isOpenMap _ isOpen_ball
  have hzero : ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ w, g (F.symm w) * χ (F.symm w) * wirtingerBar φ w = 0 := fun φ hφ hc hφU => by
    have hsub : F.symm '' tsupport φ ⊆ ball z₀ (r / 2) :=
      image_subset_iff.2 fun w hw => by
        obtain ⟨z, hz, rfl⟩ := hφU hw
        simpa using hz
    obtain ⟨δ, hδ, hδb⟩ :=
      (hc.isCompact.image F.symm.continuous).exists_thickening_subset_open isOpen_ball hsub
    obtain ⟨T, hT⟩ := hc.isBounded.subset_closedBall 0
    refine integral_comp_limit_mul_wirtingerBar_eq_zero h₀ h₁ hμm
      (fun n => (contDiff_mollifyCutoff hlμ (σ n)).continuous)
      (fun n => norm_mollifyCutoff_le hμb (σ n)) hμb
      ((ae_tendsto_mollifyCutoff hlμ).mono fun z hz => hz.comp hσ.tendsto_atTop)
      (fun n => he _) (fun n => hs _) (fun n => hbel _)
      (fun w => (hu ‖w‖).2.tendsto_at (mem_closedBall_zero_iff.2 le_rfl))
      (G := fun z => g z * χ z) hGc hG (W := ball z₀ (r / 2)) ?_ hφ hc ?_
    · filter_upwards [hqμ] with z hz hzb
      obtain ⟨e1, e2, e3⟩ := hone z hzb
      simp [e1, e2, e3, hz (hrW (mem_closedBall.2 (by linarith [mem_ball.1 hzb])))]
    · filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hu T).2 δ hδ] with n hn w hw
      exact hδb (mem_thickening_iff.2
        ⟨F.symm w, mem_image_of_mem _ hw, by rw [dist_comm]; exact hn w (hT hw)⟩)
  obtain ⟨h, hh, hhe⟩ := exists_differentiableOn_ae_eq hU
    ((hGc.comp F.symm.continuous).locallyIntegrable.locallyIntegrableOn _) hzero
  have heq := Measure.eqOn_open_of_ae_eq hhe hU (hGc.comp F.symm.continuous).continuousOn
    hh.continuousOn
  have hmemU : F z₀ ∈ U := mem_image_of_mem _ (mem_ball_self (half_pos hr0))
  refine ((hh.differentiableAt (hU.mem_nhds hmemU)).congr_of_eventuallyEq
    ?_).differentiableWithinAt
  filter_upwards [hU.mem_nhds hmemU] with w hw
  obtain ⟨z, hz, rfl⟩ := hw
  rw [← heq (mem_image_of_mem F hz)]
  simp [(hone z hz).1]

/-- **Factorisation.**  A continuous local solution of bounded dilatation is a holomorphic
function of a normalised quasiconformal map. -/
theorem exists_differentiableOn_factor (h₀ : 0 ≤ k) (h₁ : k < 1) (hW : IsOpen W)
    (hg : ContinuousOn g W)
    (hmem : ∀ K ⊆ W, IsCompact K → MemLp p 2 (volume.restrict K) ∧ MemLp q 2 (volume.restrict K))
    (hl : ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W →
      ∫ z, g z * wirtinger φ z = -∫ z, p z * φ z)
    (hr : ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W →
      ∫ z, g z * wirtingerBar φ z = -∫ z, q z * φ z)
    (hb : ∀ᵐ z ∂volume.restrict W, ‖q z‖ ≤ k * ‖p z‖) :
    ∃ F : ℂ ≃ₜ ℂ, IsNormalisedQC k F ∧ DifferentiableOn ℂ (fun w => g (F.symm w)) (F '' W) := by
  have hloc : ∀ {r : ℂ → ℂ}, (∀ K ⊆ W, IsCompact K → MemLp r 2 (volume.restrict K)) →
      AEStronglyMeasurable r (volume.restrict W) := fun {r} hr' =>
    ((locallyIntegrableOn_iff hW.isLocallyClosed).2 fun K hK hKc => by
      have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hKc.measure_ne_top
      exact (hr' K hK hKc).integrable one_le_two).aestronglyMeasurable
  set μ : ℂ → ℂ := W.indicator fun z => q z / p z
  have hμm : AEStronglyMeasurable μ volume :=
    (aestronglyMeasurable_indicator_iff hW.measurableSet).2
      ((hloc fun K h h' => (hmem K h h').2).aemeasurable.div
        (hloc fun K h h' => (hmem K h h').1).aemeasurable).aestronglyMeasurable
  have hμb : ∀ᵐ z, ‖μ z‖ ≤ k := by
    filter_upwards [(ae_restrict_iff' hW.measurableSet).1 hb] with z hz
    by_cases hzW : z ∈ W
    · simpa [μ, hzW] using div_le_of_le_mul₀ (norm_nonneg _) h₀ (hz hzW)
    · simpa [μ, hzW] using h₀
  have hqμ : ∀ᵐ z, z ∈ W → q z = μ z * p z := by
    filter_upwards [(ae_restrict_iff' hW.measurableSet).1 hb] with z hz hzW
    by_cases hp : p z = 0
    · simpa [hp] using hz hzW
    · simp [μ, hzW, hp]
  obtain ⟨F, pF, F0, F1, hF⟩ := Kleinian.Teichmueller.exists_solution h₀ h₁ hμm hμb
  exact ⟨F, ⟨F0, F1, μ, pF, hμm, hμb, hF⟩,
    differentiableOn_comp_symm h₀ h₁ hW hg hmem hl hr hμm hμb hqμ F0 F1 hF⟩

end MeasurableRiemann
