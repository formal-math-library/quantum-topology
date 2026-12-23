/-
A limit in square mean of closed one-forms is closed.
-/
import Canon.Lemmas.Manifold.FrameStokes
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac

/-!
# Limits of closed one-forms

If smooth one-forms, closed on an open set `O`, converge in square mean there to a smooth one,
then this is closed on `O`: tested against a smooth function with compact support in `O` the curl
is linear and continuous in the square mean of the form.

## Main results

* `SeibergWitten.Cylinder.frameCurl_eq_zero_of_tendsto`: the limit is closed.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter MeasureTheory Manifold

noncomputable section

namespace SeibergWitten.Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- A curl tested against a function, as an integral of the form. -/
theorem exists_integral_mul_frameCurl_eq (he : IsLocalFrameOn I E ∞ e univ) {w : M → ℝ}
    (hw : ContMDiff I 𝓘(ℝ) ∞ w) (hwc : HasCompactSupport w) (k : Fin 3) :
    ∃ W : Fin 3 → M → ℝ, (∀ l, Continuous (W l)) ∧ (∀ l, ∀ x ∉ tsupport w, W l x = 0) ∧
      ∀ β : M → Fin 3 → ℝ, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ β →
        Integrable (fun x => ∑ l, W l x * β x l) (frameVolume e) ∧
          ∫ x, w x * frameCurl he (fun l y => β y l) k x ∂frameVolume e =
            ∫ x, ∑ l, W l x * β x l ∂frameVolume e := by
  have hei : ∀ i, ContMDiff I I.tangent ∞ fun x => (⟨x, e i x⟩ : TangentBundle I M) := fun i =>
    contMDiff_totalSpace_of_isLocalFrameOn he i
  have hdw : ∀ i, Continuous (frameDeriv e i w) := fun i =>
    (contMDiff_frameDeriv (hei i) hw).continuous
  set D : Fin 3 → M → ℝ := fun i x => frameDeriv e i w x + frameDivergence he i x * w x
  have hD : ∀ i, Continuous (D i) := fun i =>
    (hdw i).add ((continuous_frameDivergence he i).mul hw.continuous)
  have hD0 : ∀ i, ∀ x ∉ tsupport w, D i x = 0 := fun i x hx => by
    have h1 : frameDeriv e i w x = 0 := by
      unfold frameDeriv
      rw [(notMem_tsupport_iff_eventuallyEq.1 hx).mfderiv_eq]
      exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x)) mfderiv_const
    simp [D, h1, image_eq_zero_of_notMem_tsupport hx]
  set W : Fin 3 → M → ℝ := fun l x =>
    (if l = k + 1 then D (k + 2) x else 0) - (if l = k + 2 then D (k + 1) x else 0)
      - w x * structureFunction he (k + 1) (k + 2) l x
  have hWc : ∀ l, Continuous (W l) := fun l => by
    refine (Continuous.sub ?_ ?_).sub
      (hw.continuous.mul (contMDiff_structureFunction he _ _ _).continuous)
    · split_ifs
      exacts [hD _, continuous_const]
    · split_ifs
      exacts [hD _, continuous_const]
  have hW0 : ∀ l, ∀ x ∉ tsupport w, W l x = 0 := fun l x hx => by
    simp [W, hD0 _ x hx, image_eq_zero_of_notMem_tsupport hx]
  refine ⟨W, hWc, hW0, fun β hβ => ?_⟩
  have := isLocallyFiniteMeasure_frameVolume he
  have hβl : ∀ l, ContMDiff I 𝓘(ℝ) ∞ fun y => β y l := fun l => contMDiff_pi_space.1 hβ l
  have hint : ∀ {f : M → ℝ}, Continuous f → (∀ x ∉ tsupport w, f x = 0) →
      Integrable f (frameVolume e) := fun hf hf0 =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hwc hf0)
  have hsum : Integrable (fun x => ∑ l, W l x * β x l) (frameVolume e) :=
    hint (continuous_finsetSum _ fun l _ => (hWc l).mul (hβl l).continuous)
      fun x hx => Finset.sum_eq_zero fun l _ => by rw [hW0 l x hx, zero_mul]
  refine ⟨hsum, ?_⟩
  have hdiv : ∀ i l, Integrable (fun x => w x * frameDeriv e i (fun y => β y l) x + D i x * β x l)
      (frameVolume e) ∧
      ∫ x, (w x * frameDeriv e i (fun y => β y l) x + D i x * β x l) ∂frameVolume e = 0 := by
    intro i l
    refine ⟨hint ((hw.continuous.mul (contMDiff_frameDeriv (hei i) (hβl l)).continuous).add
      ((hD i).mul (hβl l).continuous)) fun x hx => by
        simp [hD0 i x hx, image_eq_zero_of_notMem_tsupport hx], ?_⟩
    rw [← integral_frameDeriv_add_frameDivergence_smul he i (h := fun y => w y • β y l)
      ((hw.smul (hβl l)).of_le (by simp)) hwc.smul_right]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show _ = frameDeriv e i (fun y => w y • β y l) x + frameDivergence he i x • (w x • β x l)
    rw [frameDeriv_fun_smul e i (hw.mdifferentiableAt (by simp))
      ((hβl l).mdifferentiableAt (by simp))]
    simp only [D, smul_eq_mul]
    ring
  obtain ⟨h1, h1'⟩ := hdiv (k + 1) (k + 2)
  obtain ⟨h2, h2'⟩ := hdiv (k + 2) (k + 1)
  have hpt : ∀ x, w x * frameCurl he (fun l y => β y l) k x =
      ((w x * frameDeriv e (k + 1) (fun y => β y (k + 2)) x + D (k + 1) x * β x (k + 2)) -
        (w x * frameDeriv e (k + 2) (fun y => β y (k + 1)) x + D (k + 2) x * β x (k + 1))) +
        ∑ l, W l x * β x l := fun x => by
    simp only [frameCurl, W, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_sub, Finset.mul_sum, mul_assoc]
    ring
  simp only [hpt]
  refine (integral_add (Integrable.sub h1 h2) hsum).trans ?_
  erw [integral_sub h1 h2, h1', h2', sub_zero, zero_add]

/-- **A limit in square mean of closed forms is closed.** -/
theorem frameCurl_eq_zero_of_tendsto (he : IsLocalFrameOn I E ∞ e univ) {O : Set M}
    (hO : IsOpen O) {β : ℕ → M → Fin 3 → ℝ} {b : M → Fin 3 → ℝ}
    (hβ : ∀ n, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (β n)) (hb : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hcl : ∀ᶠ n in atTop, ∀ x ∈ O, ∀ k, frameCurl he (fun l y => β n y l) k x = 0)
    (hlim : Tendsto (fun n => eLpNorm (fun x => β n x - b x) 2 ((frameVolume e).restrict O))
      atTop (𝓝 0)) {x₀ : M} (hx₀ : x₀ ∈ O) (k : Fin 3) :
    frameCurl he (fun l y => b y l) k x₀ = 0 := by
  classical
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  have hei : ∀ i, ContMDiff I I.tangent ∞ fun x => (⟨x, e i x⟩ : TangentBundle I M) := fun i =>
    contMDiff_totalSpace_of_isLocalFrameOn he i
  have hbl : ∀ l, ContMDiff I 𝓘(ℝ) ∞ fun y => b y l := fun l => contMDiff_pi_space.1 hb l
  have hF : ContMDiff I 𝓘(ℝ) ∞ fun x => frameCurl he (fun l y => b y l) k x := by
    simp only [frameCurl]
    exact ((contMDiff_frameDeriv (hei _) (hbl _)).sub (contMDiff_frameDeriv (hei _) (hbl _))).sub
      (ContMDiff.sum fun l _ => (contMDiff_structureFunction he _ _ _).mul (hbl l))
  set F : M → ℝ := fun x => frameCurl he (fun l y => b y l) k x
  obtain ⟨χ, -, hχO⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.1 (hO.mem_nhds hx₀)
  set w : M → ℝ := fun x => χ x * F x
  have hw : ContMDiff I 𝓘(ℝ) ∞ w := χ.contMDiff.mul hF
  have hwc : HasCompactSupport w := χ.hasCompactSupport.mul_right
  have hwO : tsupport w ⊆ O := (tsupport_mul_subset_left (f := χ) (g := F)).trans hχO
  obtain ⟨W, hWc, hW0, hWi⟩ := exists_integral_mul_frameCurl_eq he hw hwc k
  set L : M → Fin 3 → ℝ := fun x l => W l x
  have hL : MemLp L 2 (frameVolume e) := (continuous_pi hWc).memLp_of_hasCompactSupport
    (HasCompactSupport.intro hwc fun x hx => funext fun l => hW0 l x hx)
  -- the tested curls of the forms tend to that of the limit
  have hsq : ∀ n, eLpNorm (fun x => β n x - b x) 2 ((frameVolume e).restrict O) ≠ ⊤ → |∫ x, (∑ l, W l x * β n x l - ∑ l, W l x * b x l) ∂frameVolume e| ≤
      3 * (eLpNorm L 2 (frameVolume e) *
        eLpNorm (fun x => β n x - b x) 2 ((frameVolume e).restrict O)).toReal := by
    intro n htop
    set d := fun x => β n x - b x
    set d' := O.indicator d
    have hdm : AEStronglyMeasurable d' (frameVolume e) :=
      ((hβ n).continuous.sub hb.continuous).aestronglyMeasurable.indicator hO.measurableSet
    have hpt : ∀ x, ∑ l, W l x * β n x l - ∑ l, W l x * b x l = ∑ l, L x l * d' x l := fun x => by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hx : x ∈ O
      · simp [d', d, L, indicator_of_mem hx, mul_sub]
      · simp [d', L, indicator_of_notMem hx, hW0 l x fun h => hx (hwO h)]
    simp only [hpt]
    have hle : ∀ x, |∑ l, L x l * d' x l| ≤ 3 * ‖‖L x‖ * ‖d' x‖‖ := fun x => by
      rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ‖L x‖ * ‖d' x‖)]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ =>
        ‖L x‖ * ‖d' x‖) fun l _ => ?_).trans_eq (by simp))
      rw [abs_mul]
      exact mul_le_mul (norm_le_pi_norm (L x) l) (norm_le_pi_norm (d' x) l) (abs_nonneg _)
        (norm_nonneg _)
    have h12 : ENNReal.HolderTriple 2 2 1 := ⟨by rw [ENNReal.inv_two_add_inv_two, inv_one]⟩
    have hprod : eLpNorm (fun x => ‖L x‖ * ‖d' x‖) 1 (frameVolume e) ≤
        eLpNorm L 2 (frameVolume e) * eLpNorm d' 2 (frameVolume e) :=
      (eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm (p := 2) (q := 2) hL.1 hdm (fun a b => ‖a‖ * ‖b‖) 1
        (ae_of_all _ fun x => by simp)).trans_eq (by simp)
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hO.measurableSet] at htop ⊢
    replace htop := ENNReal.mul_ne_top hL.eLpNorm_ne_top htop
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hfin : MemLp (fun x => ‖L x‖ * ‖d' x‖) 1 (frameVolume e) :=
      ⟨hL.1.norm.mul hdm.norm, lt_of_le_of_lt hprod (lt_top_iff_ne_top.2 htop)⟩
    calc ∫ x, ‖∑ l, L x l * d' x l‖ ∂frameVolume e
        ≤ ∫ x, 3 * ‖‖L x‖ * ‖d' x‖‖ ∂frameVolume e :=
          integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _)
            ((memLp_one_iff_integrable.1 hfin).norm.const_mul 3)
            (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hle x)
      _ ≤ _ := by
          rw [integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [integral_norm_eq_lintegral_enorm hfin.1, ← eLpNorm_one_eq_lintegral_enorm]
          exact ENNReal.toReal_mono htop hprod
  have hlim' : Tendsto (fun n => 3 * (eLpNorm L 2 (frameVolume e) *
      eLpNorm (fun x => β n x - b x) 2 ((frameVolume e).restrict O)).toReal) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul hlim (Or.inr hL.eLpNorm_ne_top)
    rw [mul_zero] at h1
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1).const_mul 3
  have hzero : ∫ x, w x * F x ∂frameVolume e = 0 := by
    obtain ⟨hbi, hbe⟩ := hWi b hb
    have hev : ∀ᶠ n in atTop, |∫ x, w x * F x ∂frameVolume e| ≤
        3 * (eLpNorm L 2 (frameVolume e) *
          eLpNorm (fun x => β n x - b x) 2 ((frameVolume e).restrict O)).toReal := by
      filter_upwards [hcl, hlim.eventually_ne ENNReal.zero_ne_top] with n hn hfin
      obtain ⟨hni, hne⟩ := hWi (β n) (hβ n)
      have h0 : ∫ x, w x * frameCurl he (fun l y => β n y l) k x ∂frameVolume e = 0 :=
        integral_eq_zero_of_ae (ae_of_all _ fun x => by
          by_cases hx : x ∈ O
          · simp [hn x hx k]
          · simp [image_eq_zero_of_notMem_tsupport fun h => hx (hwO h)])
      have h2 := hsq n hfin
      rw [integral_sub hni hbi, ← hne, ← hbe, h0, zero_sub, abs_neg] at h2
      exact h2
    exact abs_eq_zero.1 (le_antisymm (ge_of_tendsto hlim' hev) (abs_nonneg _))
  have hnn : ∀ x, 0 ≤ w x * F x := fun x => by
    rw [show w x * F x = χ x * (F x * F x) from mul_assoc _ _ _]
    exact mul_nonneg χ.nonneg (mul_self_nonneg _)
  have hae := (integral_eq_zero_iff_of_nonneg hnn
    ((hw.continuous.mul hF.continuous).integrable_of_hasCompactSupport hwc.mul_right)).1 hzero
  have h3 := congrFun ((hw.continuous.mul hF.continuous).ae_eq_iff_eq (frameVolume e)
    continuous_const |>.1 hae) x₀
  have h4 : w x₀ * F x₀ = 0 := h3
  simp [w] at h4
  exact h4

end SeibergWitten.Cylinder
