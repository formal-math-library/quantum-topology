/-
Bounded weak solutions of linear systems that give the whole derivative.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.BoundedDeriv
import Canon.Lemmas.Analysis.NahmPole.AnnihilatorCompact

/-!
# Weak solutions of linear systems `du = L u`

Let `u` be a bounded function on an open set that is a limit in square mean on compact sets of
functions of class `C^1` whose derivatives converge to `L u` there.  If `L` is of class `C^k`, then
`u` is almost everywhere equal to a function of class `C^(k+1)` with `du = L u` everywhere.

## Main results

* `Manifold.SobolevEmbedding.exists_continuousOn_of_hasWeakDeriv`: a bounded function with a bounded
  weak derivative on an open set.
* `Manifold.SobolevEmbedding.contDiffOn_succ_of_hasWeakDeriv`: weak derivatives of class `C^m`.
* `Manifold.SobolevEmbedding.exists_contDiffOn_of_tendsto`: regularity of bounded solutions.
-/

open MeasureTheory Set Module Filter DiracSystem
open scoped ContDiff Topology NNReal ENNReal RealInnerProductSpace

noncomputable section

namespace Manifold.SobolevEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
/-- A function that is almost everywhere equal to a continuous one near every point of an open set
is so on the whole set. -/
theorem exists_continuousOn_ae_eq {O : Set E} (hO : IsOpen O) {f : E → V}
    (h : ∀ x ∈ O, ∃ W ∈ 𝓝 x, ∃ u : E → V, Continuous u ∧ ∀ᵐ y ∂μ, y ∈ W → u y = f y) :
    ∃ v : E → V, ContinuousOn v O ∧ v =ᵐ[μ.restrict O] f := by
  classical
  have h' (x : O) : ∃ W : Set E, IsOpen W ∧ x.1 ∈ W ∧
      ∃ u : E → V, Continuous u ∧ ∀ᵐ y ∂μ, y ∈ W → u y = f y := by
    obtain ⟨W, hW, u, hu, hf⟩ := h x x.2
    obtain ⟨W', hW', hWo, hx⟩ := mem_nhds_iff.1 hW
    exact ⟨W', hWo, hx, u, hu, hf.mono fun y hy hyW => hy (hW' hyW)⟩
  choose W hW hxW u hu hf using h'
  have huu (x y : O) {z : E} (hx : z ∈ W x) (hy : z ∈ W y) : u x z = u y z := by
    refine Measure.eqOn_open_of_ae_eq (μ := μ) ?_ ((hW x).inter (hW y)) (hu x).continuousOn
      (hu y).continuousOn ⟨hx, hy⟩
    refine (ae_restrict_iff' ((hW x).inter (hW y)).measurableSet).2 ?_
    filter_upwards [hf x, hf y] with t h1 h2 ht
    rw [h1 ht.1, h2 ht.2]
  set v : E → V := fun y => if hy : y ∈ O then u ⟨y, hy⟩ y else 0
  have hv (x : O) : ∀ y ∈ W x ∩ O, v y = u x y := fun y hy => by
    simp only [v, dif_pos hy.2]
    exact huu _ _ (hxW ⟨y, hy.2⟩) hy.1
  refine ⟨v, fun x hx => ?_, (ae_restrict_iff' hO.measurableSet).2
    (ae_iff.2 (measure_null_of_locally_null _ fun x hx => ?_))⟩
  · refine ((hu ⟨x, hx⟩).continuousAt.congr ?_).continuousWithinAt
    filter_upwards [((hW ⟨x, hx⟩).inter hO).mem_nhds ⟨hxW ⟨x, hx⟩, hx⟩] with y hy
    exact (hv ⟨x, hx⟩ y hy).symm
  · simp only [mem_ofPred_eq, Classical.not_imp] at hx
    refine ⟨_, inter_mem_nhdsWithin _ ((hW ⟨x, hx.1⟩).mem_nhds (hxW ⟨x, hx.1⟩)),
      measure_mono_null (fun z hz => ?_) (ae_iff.1 (hf ⟨x, hx.1⟩))⟩
    simp only [mem_inter_iff, mem_ofPred_eq, Classical.not_imp] at hz ⊢
    exact ⟨hz.2, fun he => hz.1.2 ((hv ⟨x, hx.1⟩ z ⟨hz.2, hz.1.1⟩).trans he)⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The integral against a continuous function with compact support passes to a limit in square
mean on the support. -/
theorem tendsto_integral_mul_of_tendsto {K : Set E} (hK : IsCompact K) {a : E → ℝ}
    (ha : Continuous a) (ha0 : ∀ x ∉ K, a x = 0) {w : ℕ → E → ℝ} {f : E → ℝ}
    (hw : ∀ n, MemLp (w n) 2 (μ.restrict K)) (hf : MemLp f 2 (μ.restrict K))
    (h : Tendsto (fun n => eLpNorm (fun x => w n x - f x) 2 (μ.restrict K)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, a x * w n x ∂μ) atTop (𝓝 (∫ x, a x * f x ∂μ)) := by
  have : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have hr (g : E → ℝ) : ∫ x, a x * g x ∂μ = ∫ x in K, a x * g x ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [ha0 x hx]).symm
  have ham : MemLp a 2 (μ.restrict K) :=
    (ha.memLp_of_hasCompactSupport (HasCompactSupport.intro hK ha0)).restrict K
  simp only [hr]
  refine tendsto_integral_of_L1' _ (ham.integrable_mul hf).1
    (Eventually.of_forall fun n => ham.integrable_mul (hw n)) ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.const_mul h (Or.inr ham.2.ne)) (fun _ => zero_le) fun n => ?_
  refine le_of_eq_of_le ?_ (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
    ((hw n).sub hf).1 ham.1)
  exact congrArg (fun g => eLpNorm g 1 (μ.restrict K)) (funext fun x => (mul_sub _ _ _).symm)

/-- A cutoff times a limit of smooth functions has the weak derivative given by the rule of
Leibniz. -/
theorem hasWeakDeriv_mul_of_tendsto {O : Set E} (hO : IsOpen O) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχO : tsupport χ ⊆ O) {w : ℕ → E → ℝ}
    (hw : ∀ n, ContDiffOn ℝ 1 (w n) O) {f g : E → ℝ} {v : E}
    (hf : MemLp f 2 (μ.restrict (tsupport χ))) (hg : MemLp g 2 (μ.restrict (tsupport χ)))
    (h0 : Tendsto (fun n => eLpNorm (fun x => w n x - f x) 2 (μ.restrict (tsupport χ))) atTop
      (𝓝 0))
    (h1 : Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (w n) x v - g x) 2
      (μ.restrict (tsupport χ))) atTop (𝓝 0)) :
    HasWeakDeriv μ (fun x => χ x * f x) v fun x => fderiv ℝ χ x v * f x + χ x * g x := by
  intro ψ hψ hψc
  have hin (x y : ℝ) : ⟪x, y⟫ = x * y := by simp [mul_comm]
  set K := tsupport χ
  have hK : IsCompact K := hχc
  have : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have hd0 : ∀ x ∉ K, fderiv ℝ χ x v = 0 := fun x hx => by simp [fderiv_of_notMem_tsupport ℝ hx]
  have hχ0 : ∀ x ∉ K, χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hψ' : Continuous fun x => fderiv ℝ ψ x v :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hχ' : Continuous fun x => fderiv ℝ χ x v :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hmem {g : E → ℝ} (hg : ContinuousOn g K) : MemLp g 2 (μ.restrict K) := by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hg
    exact MemLp.of_bound (hg.aestronglyMeasurable hK.measurableSet) B
      (ae_restrict_of_forall_mem hK.measurableSet hB)
  have hwm (n : ℕ) : MemLp (w n) 2 (μ.restrict K) := hmem ((hw n).continuousOn.mono hχO)
  have hwm' (n : ℕ) : MemLp (fun x => fderiv ℝ (w n) x v) 2 (μ.restrict K) :=
    hmem ((((hw n).continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const).mono
      hχO)
  have hint {a g : E → ℝ} (ha : Continuous a) (ha0 : ∀ x ∉ K, a x = 0)
      (hg : MemLp g 2 (μ.restrict K)) : Integrable (fun x => a x * g x) μ := by
    simpa [mul_comm] using
      NahmPole.integrable_inner_of_memLp hK ha.continuousOn ha0 hg
  have hψχ : Continuous fun x => fderiv ℝ ψ x v * χ x := hψ'.mul hχ.continuous
  have hψd : Continuous fun x => ψ x * fderiv ℝ χ x v := hψ.continuous.mul hχ'
  have hψm : Continuous fun x => ψ x * χ x := hψ.continuous.mul hχ.continuous
  have z1 : ∀ x ∉ K, fderiv ℝ ψ x v * χ x = 0 := fun x hx => by simp [hχ0 x hx]
  have z2 : ∀ x ∉ K, ψ x * fderiv ℝ χ x v = 0 := fun x hx => by simp [hd0 x hx]
  have z3 : ∀ x ∉ K, ψ x * χ x = 0 := fun x hx => by simp [hχ0 x hx]
  have key (n : ℕ) : ∫ x, fderiv ℝ ψ x v * χ x * w n x ∂μ =
      -(∫ x, ψ x * fderiv ℝ χ x v * w n x ∂μ + ∫ x, ψ x * χ x * fderiv ℝ (w n) x v ∂μ) := by
    have h := NahmPole.hasWeakDeriv_fderiv (μ := μ)
      (contDiff_smul_of_contDiffOn hO (hχ.of_le (by simp)) hχO (hw n)) hχc.smul_right v ψ hψ hψc
    have hd (x : E) : fderiv ℝ (fun x => χ x * w n x) x v =
        fderiv ℝ χ x v * w n x + χ x * fderiv ℝ (w n) x v := by
      by_cases hx : x ∈ O
      · rw [fderiv_fun_mul (hχ.differentiable (by simp) x)
          (((hw n).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp))]
        simp [mul_comm, add_comm]
      · have hxK : x ∉ K := fun h => hx (hχO h)
        rw [hd0 x hxK, hχ0 x hxK, fderiv_of_notMem_tsupport ℝ fun h =>
          hxK (tsupport_mul_subset_left h)]
        simp
    rw [← integral_add (hint hψd z2 (hwm n)) (hint hψm z3 (hwm' n))]
    simp only [smul_eq_mul, hd, hin] at h
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => by ring)) (h.trans (congrArg Neg.neg
      (integral_congr_ae (ae_of_all _ fun x => by ring))))
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) ((tendsto_nhds_unique
    (tendsto_integral_mul_of_tendsto hK hψχ z1 hwm hf h0)
    (((tendsto_integral_mul_of_tendsto hK hψd z2 hwm hf h0).add
      (tendsto_integral_mul_of_tendsto hK hψm z3 hwm' hg h1)).neg.congr fun n =>
        (key n).symm)).trans (congrArg Neg.neg ?_))
  · simp only [hin, mul_assoc]
  · rw [← integral_add (hint hψd z2 hf) (hint hψm z3 hg)]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [hin]; ring)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A bounded function that vanishes off a compact set is square integrable. -/
theorem memLp_of_eq_zero_off {K : Set E} (hK : IsCompact K) {f : E → ℝ}
    (hf : AEStronglyMeasurable f (μ.restrict K)) (h0 : ∀ x ∉ K, f x = 0) {C : ℝ}
    (hC : ∀ x ∈ K, ‖f x‖ ≤ C) : MemLp f 2 μ := by
  have : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  rw [← indicator_eq_self.2 (Function.support_subset_iff'.2 h0),
    memLp_indicator_iff_restrict hK.measurableSet]
  exact MemLp.of_bound hf C (ae_restrict_of_forall_mem hK.measurableSet hC)

section Scalar

variable {O : Set E} {f : E → ℝ} {G : E → E →L[ℝ] ℝ}

/-- A bounded function with a bounded weak derivative on an open set is almost everywhere equal to
a continuous function. -/
theorem exists_continuousOn_of_hasWeakDeriv (hO : IsOpen O)
    (hf : AEStronglyMeasurable f (μ.restrict O)) (hG : AEStronglyMeasurable G (μ.restrict O))
    (hb : ∀ K ⊆ O, IsCompact K → ∃ C, ∀ x ∈ K, ‖f x‖ ≤ C ∧ ‖G x‖ ≤ C)
    (hD : ∀ χ : E → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O → ∀ v,
      HasWeakDeriv μ (fun x => χ x * f x) v fun x => fderiv ℝ χ x v * f x + χ x * G x v) :
    ∃ v : E → ℝ, ContinuousOn v O ∧ v =ᵐ[μ.restrict O] f := by
  refine exists_continuousOn_ae_eq hO fun x hx => ?_
  obtain ⟨χ, hχ, hχc, hχO, -, W, hW, hxW, hχ1⟩ :=
    exists_cutoff isCompact_singleton hO (singleton_subset_iff.2 hx)
  have hK : IsCompact (tsupport χ) := hχc
  obtain ⟨C, hC⟩ := hb _ hχO hK
  have hχ' (v : E) : Continuous fun x => fderiv ℝ χ x v :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hχ0 : ∀ x ∉ tsupport χ, χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hfK := hf.mono_measure (Measure.restrict_mono hχO le_rfl)
  have hGK (v : E) : AEStronglyMeasurable (fun x => G x v) (μ.restrict (tsupport χ)) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_aestronglyMeasurable
      (hG.mono_measure (Measure.restrict_mono hχO le_rfl))
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (hχ.continuous.norm.add (hχ.continuous_fderiv (by simp)).norm).continuousOn
  have hB' : ∀ x ∈ tsupport χ, ‖χ x‖ + ‖fderiv ℝ χ x‖ ≤ B := fun x hx =>
    (le_abs_self _).trans (hB x hx)
  set b := finBasis ℝ E
  have hfb : ∀ x ∈ tsupport χ, ‖χ x * f x‖ ≤ B * C := fun x hx => by
    rw [norm_mul]
    exact mul_le_mul ((le_add_of_nonneg_right (norm_nonneg _)).trans (hB' x hx)) (hC x hx).1
      (norm_nonneg _) ((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hB' x hx))
  have hgb (j) : ∀ x ∈ tsupport χ, ‖fderiv ℝ χ x (b j) * f x + χ x * G x (b j)‖ ≤
      B * C * ‖b j‖ := fun x hx => by
    have h1 : ‖fderiv ℝ χ x (b j) * f x‖ ≤ ‖fderiv ℝ χ x‖ * ‖b j‖ * C := by
      rw [norm_mul]
      exact mul_le_mul (ContinuousLinearMap.le_opNorm _ _) (hC x hx).1 (norm_nonneg _)
        (by positivity)
    have h2 : ‖χ x * G x (b j)‖ ≤ ‖χ x‖ * (C * ‖b j‖) := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((G x).le_of_opNorm_le (hC x hx).2 _) (norm_nonneg _)
    have hC0 : 0 ≤ C * ‖b j‖ :=
      mul_nonneg ((norm_nonneg _).trans (hC x hx).1) (norm_nonneg _)
    calc _ ≤ ‖fderiv ℝ χ x‖ * ‖b j‖ * C + ‖χ x‖ * (C * ‖b j‖) := norm_add_le_of_le h1 h2
      _ = (‖χ x‖ + ‖fderiv ℝ χ x‖) * (C * ‖b j‖) := by ring
      _ ≤ B * (C * ‖b j‖) := mul_le_mul_of_nonneg_right (hB' x hx) hC0
      _ = _ := by ring
  obtain ⟨D, hD'⟩ := Finite.exists_le fun j => B * C * ‖b j‖
  obtain ⟨_, U, hU, hUf⟩ := exists_lipschitzWith_ae_eq b
    (memLp_of_eq_zero_off hK (hχ.continuous.aestronglyMeasurable.mul hfK)
      (fun x hx => by simp [hχ0 x hx]) hfb)
    (fun j => memLp_of_eq_zero_off hK (((hχ' (b j)).aestronglyMeasurable.mul hfK).add
      (hχ.continuous.aestronglyMeasurable.mul (hGK _)))
      (fun x hx => by simp [hχ0 x hx, fderiv_of_notMem_tsupport ℝ hx]) (hgb j))
    (fun j => hD χ hχ hχc hχO (b j)) (C := |D|) fun j => ae_of_all _ fun x => by
      by_cases hx : x ∈ tsupport χ
      · exact ((hgb j x hx).trans (hD' j)).trans (le_abs_self D)
      · simp [hχ0 x hx, fderiv_of_notMem_tsupport ℝ hx]
  exact ⟨W, hW.mem_nhds (hxW rfl), U, hU.continuous, hUf.mono fun y hy hyW => by
    simpa [hχ1 y hyW] using hy.symm⟩

/-- A function of class `C^m` on an open set whose weak derivative there is of class `C^m` is of
class `C^(m+1)`, with this derivative. -/
theorem contDiffOn_succ_of_hasWeakDeriv (hO : IsOpen O) {m : ℕ} (hf : ContDiffOn ℝ m f O)
    (hG : ContDiffOn ℝ m G O)
    (hD : ∀ χ : E → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O → ∀ v,
      HasWeakDeriv μ (fun x => χ x * f x) v fun x => fderiv ℝ χ x v * f x + χ x * G x v) :
    ContDiffOn ℝ (m + 1) f O ∧ ∀ x ∈ O, fderiv ℝ f x = G x := by
  have key : ∀ x ∈ O, ContDiffAt ℝ (m + 1) f x ∧ fderiv ℝ f x = G x := fun x hx => by
    obtain ⟨χ, hχ, hχc, hχO, -, W, hW, hxW, hχ1⟩ :=
      exists_cutoff isCompact_singleton hO (singleton_subset_iff.2 hx)
    set b := finBasis ℝ E
    have hχ' (v : E) : ContDiff ℝ ∞ fun x => fderiv ℝ χ x v := contDiff_fderiv_apply hχ v
    have hdO (v : E) : tsupport (fun x => fderiv ℝ χ x v) ⊆ O :=
      (tsupport_fderiv_apply_subset ℝ v).trans hχO
    have hU : ContDiff ℝ m fun x => χ x * f x :=
      contDiff_smul_of_contDiffOn hO (hχ.of_le (mod_cast le_top)) hχO hf
    have hγ (j) : ContDiff ℝ m fun x => fderiv ℝ χ x (b j) * f x + χ x * G x (b j) :=
      (contDiff_smul_of_contDiffOn hO ((hχ' _).of_le (mod_cast le_top)) (hdO _) hf).add
        (contDiff_smul_of_contDiffOn hO (hχ.of_le (mod_cast le_top)) hχO
          (hG.clm_apply contDiffOn_const))
    have hγc (j) : HasCompactSupport fun x => fderiv ℝ χ x (b j) * f x + χ x * G x (b j) :=
      (hχc.fderiv_apply ℝ _).mul_right.add hχc.mul_right
    have hUm := hU.continuous.memLp_of_hasCompactSupport (p := 2) (μ := μ) hχc.mul_right
    have hγm (j) := (hγ j).continuous.memLp_of_hasCompactSupport (p := 2) (μ := μ) (hγc j)
    have hU1 : ContDiff ℝ (m + 1) fun x => χ x * f x :=
      contDiff_succ_of_hasWeakDeriv b hUm hγm (fun j => hD χ hχ hχc hχO _)
        (hχc.mul_right.uniformContinuous_of_continuous hU.continuous) EventuallyEq.rfl hγ hγc
        fun j => EventuallyEq.rfl
    have he : (fun x => χ x * f x) =ᶠ[𝓝 x] f := by
      filter_upwards [hW.mem_nhds (hxW rfl)] with y hy
      rw [hχ1 y hy, one_mul]
    refine ⟨hU1.contDiffAt.congr_of_eventuallyEq he.symm, ContinuousLinearMap.coe_injective
      (b.ext fun j => ?_)⟩
    have hU2 : ContDiff ℝ 1 fun x => χ x * f x := hU1.of_le (by simp)
    have hd := congrFun ((Continuous.ae_eq_iff_eq μ
      ((hU2.continuous_fderiv one_ne_zero).clm_apply continuous_const) (hγ j).continuous).1
      ((NahmPole.hasWeakDeriv_fderiv hU2 hχc.mul_right (b j)).ae_eq (hD χ hχ hχc hχO _) hUm
        (((hU2.continuous_fderiv one_ne_zero).clm_apply
          continuous_const).memLp_of_hasCompactSupport (hχc.mul_right.fderiv_apply ℝ _)) (hγm j))) x
    have h1 : χ =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [hW.mem_nhds (hxW rfl)] with y hy using hχ1 y hy
    simpa [he.fderiv_eq, h1.fderiv_eq, h1.eq_of_nhds] using hd
  exact ⟨fun x hx => (key x hx).1.contDiffWithinAt, fun x hx => (key x hx).2⟩

end Scalar

/-- **Weak solutions of linear systems `du = L u`** with coefficients of class `C^k` are of class
`C^(k+1)`. -/
theorem exists_contDiffOn_of_tendsto [FiniteDimensional ℝ V] {O : Set E} (hO : IsOpen O)
    {w : ℕ → E → V} (hw : ∀ n, ContDiffOn ℝ 1 (w n) O) {u : E → V}
    (hum : AEStronglyMeasurable u (μ.restrict O)) {C : ℝ} (hu : ∀ x ∈ O, ‖u x‖ ≤ C) {k : ℕ}
    {L : E → V →L[ℝ] E →L[ℝ] V} (hL : ContDiffOn ℝ k L O)
    (h0 : ∀ K ⊆ O, IsCompact K →
      Tendsto (fun n => eLpNorm (fun x => w n x - u x) 2 (μ.restrict K)) atTop (𝓝 0))
    (h1 : ∀ K ⊆ O, IsCompact K → Tendsto (fun n =>
      eLpNorm (fun x => fderiv ℝ (w n) x - L x (u x)) 2 (μ.restrict K)) atTop (𝓝 0)) :
    ∃ v : E → V, ContDiffOn ℝ (k + 1) v O ∧ v =ᵐ[μ.restrict O] u ∧
      ∀ x ∈ O, fderiv ℝ v x = L x (v x) := by
  set β := finBasis ℝ V
  set l : Fin (finrank ℝ V) → V →L[ℝ] ℝ := fun i => LinearMap.toContinuousLinearMap (β.coord i)
  have hl (y : V) : ∑ i, l i y • β i = y := β.sum_repr y
  have hLu : AEStronglyMeasurable (fun x => L x (u x)) (μ.restrict O) :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((hL.continuousOn.aestronglyMeasurable hO.measurableSet).prodMk hum)
  have hlu (i) : AEStronglyMeasurable (fun x => l i (u x)) (μ.restrict O) :=
    (l i).continuous.comp_aestronglyMeasurable hum
  have hlL (i) : AEStronglyMeasurable (fun x => l i ∘L L x (u x)) (μ.restrict O) :=
    (ContinuousLinearMap.compL ℝ E V ℝ (l i)).continuous.comp_aestronglyMeasurable hLu
  have hb (i) : ∀ K ⊆ O, IsCompact K → ∃ D, ∀ x ∈ K, ‖l i (u x)‖ ≤ D ∧ ‖l i ∘L L x (u x)‖ ≤ D := by
    intro K hKO hK
    obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn (E := V →L[ℝ] E →L[ℝ] V)
      (hL.continuousOn.mono hKO)
    refine ⟨max (‖l i‖ * C) (‖l i‖ * (D * C)), fun x hx => ⟨le_max_of_le_left ?_,
      le_max_of_le_right ?_⟩⟩
    · exact (l i).le_opNorm_of_le (hu x (hKO hx))
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
        (((L x).le_opNorm _).trans (mul_le_mul (hD x hx) (hu x (hKO hx)) (norm_nonneg _)
          ((norm_nonneg _).trans (hD x hx)))) (norm_nonneg _))
  have hD (i) (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχO : tsupport χ ⊆ O)
      (v : E) : HasWeakDeriv μ (fun x => χ x * l i (u x)) v fun x =>
        fderiv ℝ χ x v * l i (u x) + χ x * (l i ∘L L x (u x)) v := by
    have hK : IsCompact (tsupport χ) := hχc
    have : IsFiniteMeasure (μ.restrict (tsupport χ)) := ⟨by simpa using hK.measure_lt_top⟩
    obtain ⟨D, hD⟩ := hb i _ hχO hK
    have hr := Measure.restrict_mono (μ := μ) hχO le_rfl
    refine hasWeakDeriv_mul_of_tendsto hO hχ hχc hχO (w := fun n x => l i (w n x))
      (fun n => (l i).contDiff.comp_contDiffOn (hw n))
      (MemLp.of_bound ((hlu i).mono_measure hr) D
        (ae_restrict_of_forall_mem hK.measurableSet fun x hx => (hD x hx).1))
      (MemLp.of_bound ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_aestronglyMeasurable
        ((hlL i).mono_measure hr)) (D * ‖v‖)
        (ae_restrict_of_forall_mem hK.measurableSet fun x hx =>
          ContinuousLinearMap.le_of_opNorm_le _ (hD x hx).2 v)) ?_ ?_
    · have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖l i‖) (h0 _ hχO hK)
        (Or.inr ENNReal.ofReal_ne_top)
      rw [mul_zero] at ht
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
        fun n => eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => ?_) 2
      rw [← map_sub]
      exact (l i).le_opNorm _
    · have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (‖l i‖ * ‖v‖)) (h1 _ hχO hK)
        (Or.inr ENNReal.ofReal_ne_top)
      rw [mul_zero] at ht
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
        fun n => eLpNorm_le_mul_eLpNorm_of_ae_le_mul
          (ae_restrict_of_forall_mem hK.measurableSet fun x hx => ?_) 2
      have hd : fderiv ℝ (fun y => l i (w n y)) x = l i ∘L fderiv ℝ (w n) x := by
        refine (fderiv_comp x (l i).differentiableAt (((hw n).contDiffAt
          (hO.mem_nhds (hχO hx))).differentiableAt one_ne_zero)).trans ?_
        rw [(l i).fderiv]
      rw [hd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_sub,
        ← sub_apply, mul_assoc, mul_comm ‖v‖]
      exact (l i).le_opNorm_of_le (ContinuousLinearMap.le_opNorm _ v)
  choose v hv hvu using fun i =>
    exists_continuousOn_of_hasWeakDeriv hO (hlu i) (hlL i) (hb i) (hD i)
  set z : E → V := fun x => ∑ i, v i x • β i
  have hzu : z =ᵐ[μ.restrict O] u := by
    filter_upwards [ae_all_iff.2 hvu] with x hx
    simp only [z, hx, hl]
  have hD' (i) (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχO : tsupport χ ⊆ O)
      (v : E) : HasWeakDeriv μ (fun x => χ x * l i (z x)) v fun x =>
        fderiv ℝ χ x v * l i (z x) + χ x * (l i ∘L L x (z x)) v := by
    have he : ∀ᵐ x ∂μ, x ∈ tsupport χ → z x = u x :=
      ((ae_restrict_iff' hO.measurableSet).1 hzu).mono fun x hx h => hx (hχO h)
    refine fun ψ hψ hψc => Eq.trans (integral_congr_ae (he.mono fun x hx => ?_))
      ((hD i χ hχ hχc hχO v ψ hψ hψc).trans (congrArg Neg.neg
        (integral_congr_ae (he.mono fun x hx => ?_))))
    · by_cases h : x ∈ tsupport χ
      · simp only [hx h]
      · simp only [image_eq_zero_of_notMem_tsupport h, zero_mul]
    · by_cases h : x ∈ tsupport χ
      · simp only [hx h]
      · simp [image_eq_zero_of_notMem_tsupport h, fderiv_of_notMem_tsupport ℝ h]
  have step {m : ℕ} (hm : m ≤ k) (hz : ContDiffOn ℝ m z O) (i) :=
    contDiffOn_succ_of_hasWeakDeriv hO ((l i).contDiff.comp_contDiffOn hz)
      ((ContinuousLinearMap.compL ℝ E V ℝ (l i)).contDiff.comp_contDiffOn
        ((hL.of_le (mod_cast hm)).clm_apply hz)) (hD' i)
  have hz1 {m : ℕ} (hm : m ≤ k) (hz : ContDiffOn ℝ m z O) : ContDiffOn ℝ (m + 1) z O :=
    (ContDiffOn.sum fun i _ => (step hm hz i).1.smul contDiffOn_const).congr
      fun x _ => (hl (z x)).symm
  have hzc (m : ℕ) (hm : m ≤ k + 1) : ContDiffOn ℝ m z O := by
    induction m with
    | zero =>
      exact contDiffOn_zero.2 (continuousOn_finsetSum _ fun i _ => (hv i).smul continuousOn_const)
    | succ m ih => exact mod_cast hz1 (by lia) (ih (by lia))
  refine ⟨z, mod_cast hzc (k + 1) le_rfl, hzu, fun x hx => ContinuousLinearMap.ext fun y => ?_⟩
  rw [← hl (fderiv ℝ z x y), ← hl (L x (z x) y)]
  refine Finset.sum_congr rfl fun i _ => congrArg (· • β i) ?_
  have h2 := (step le_rfl (hzc k (by lia)) i).2 x hx
  rw [fderiv_comp x (l i).differentiableAt
    (((hzc (k + 1) le_rfl).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp))] at h2
  simpa using congrArg (· y) h2

end Manifold.SobolevEmbedding
