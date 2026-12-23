/-
The Banach space of exact perturbations with support in one compact set.
-/
import Canon.Lemmas.Manifold.FrameHodge.Harmonic
import Canon.Lemmas.Manifold.SupportedSeries
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Triple
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Exact perturbations supported in a compact set

On a framed three-manifold take a compact set `K`.  The differentials of the smooth one-forms
supported in `K` form a separable subset of `L²`, so countably many of them are dense among all.
With weights, their absolutely summable combinations are differentials of smooth one-forms
supported in `K` and form a separable Banach space which maps linearly and boundedly to `L²`,
uniformly boundedly as differentials.
A square integrable one-form orthogonal to all of them is orthogonal to the differentials of all
smooth one-forms supported in `K`.

## Main results

* `SeibergWitten.Cylinder.exists_exactPerturbations`: the space and the map.
-/

open Set Filter Topology MeasureTheory Module Quaternion Manifold
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}

/-- The curl of a one-form through its value and derivatives. -/
theorem frameCurl_eq_of_mdifferentiableAt {c : M → Fin 3 → ℝ} {x : M}
    (hc : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) c x) (k : Fin 3) :
    frameCurl he (fun i y => c y i) k x =
      frameDeriv e (k + 1) c x (k + 2) - frameDeriv e (k + 2) c x (k + 1)
        - ∑ l, structureFunction he (k + 1) (k + 2) l x * c x l := by
  have h : ∀ i j, frameDeriv e i (fun y => c y j) x = frameDeriv e i c x j := fun i j =>
    frameDeriv_clm_apply e i
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) hc
  simp only [frameCurl, h]

/-- The curl is linear in the one-form. -/
theorem frameCurl_add_smul {c d : M → Fin 3 → ℝ} (hc : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ c)
    (hd : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (r : ℝ) (k : Fin 3) (x : M) :
    frameCurl he (fun i y => (c y + r • d y) i) k x =
      frameCurl he (fun i y => c y i) k x + r * frameCurl he (fun i y => d y i) k x := by
  have hc' := hc.mdifferentiableAt (x := x) (n := ∞) (by simp)
  have hd' := hd.mdifferentiableAt (x := x) (n := ∞) (by simp)
  have hrd : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (fun y => r • d y) x :=
    ((r • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hd).mdifferentiableAt (n := ∞)
      (by simp)
  have h2 : ∀ i, frameDeriv e i (fun y => r • d y) x = r • frameDeriv e i d x := fun i =>
    frameDeriv_clm_apply e i (r • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) hd'
  have hcd : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (fun y => c y + r • d y) x :=
    (hc.add ((r • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hd)).mdifferentiableAt
      (n := ∞) (by simp)
  rw [frameCurl_eq_of_mdifferentiableAt hcd, frameCurl_eq_of_mdifferentiableAt hc',
    frameCurl_eq_of_mdifferentiableAt hd', frameDeriv_fun_add e _ hc' hrd,
    frameDeriv_fun_add e _ hc' hrd, h2, h2]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, mul_left_comm r, mul_sub]
  ring

/-- The zero form is closed. -/
theorem frameCurl_zero_form (k : Fin 3) (x : M) :
    frameCurl he (fun _ _ => (0 : ℝ)) k x = 0 := by
  have h : ∀ i, frameDeriv e i (fun _ : M => (0 : ℝ)) x = 0 := fun i => by
    simp [frameDeriv]
    rfl
  simp [frameCurl, h]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] [T2Space M] [SecondCountableTopology M]

/-- **The space of exact perturbations.**  A bounded linear map from the summable sequences to
`L²` has differentials of smooth one-forms supported in the compact set as values, and what is
orthogonal to its range is orthogonal to all of these. -/
theorem exists_exactPerturbations (he : IsLocalFrameOn I E ∞ e univ) {K : Set M}
    (hK : IsCompact K) :
    ∃ (c : Lp ℝ 1 (Measure.count : Measure ℕ) → M → Fin 3 → ℝ)
      (b : Lp ℝ 1 (Measure.count : Measure ℕ) →L[ℝ] Lp TripleSpace 2 (frameVolume e)),
      (∀ p, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (c p) ∧ ∀ x ∉ K, c p x = 0) ∧
      (∀ p, ⇑(b p) =ᵐ[frameVolume e]
        fun x => tripleEquiv ((0, fun k => -frameCurl he (fun i y => c p y i) k x, 0) : V₈)) ∧
      (∃ B : ℝ, ∀ p x k, |frameCurl he (fun i y => c p y i) k x| ≤ B * ‖p‖) ∧
      ∀ β : M → Fin 3 → ℝ, MemLp β 2 (frameVolume e) →
        (∀ p, ∫ x, ∑ k, β x k * frameCurl he (fun i y => c p y i) k x ∂frameVolume e = 0) →
        ∀ d : M → Fin 3 → ℝ, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ d → (∀ x ∉ K, d x = 0) →
          ∫ x, ∑ k, β x k * frameCurl he (fun i y => d y i) k x ∂frameVolume e = 0 := by
  classical
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  have := isLocallyFiniteMeasure_frameVolume he
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  set ν := frameVolume e
  -- differentials in `L²`
  set Ω : (M → Fin 3 → ℝ) → M → Fin 3 → ℝ := fun d x k => frameCurl he (fun i y => d y i) k x
  have hΩc : ∀ d, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ d → Continuous (Ω d) := fun d hd =>
    (FrameHodge.contMDiff_frameCurl_pi he hd).continuous
  have hΩK : ∀ d, (∀ x ∉ K, d x = 0) → ∀ x ∉ K, Ω d x = 0 := fun d hd x hx => funext fun k => by
    refine (frameCurl_congr he (μ' := fun _ _ => (0 : ℝ)) (fun i => ?_) k).trans
      (frameCurl_zero_form k x)
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
    simp [hd y hy]
  have hmem : ∀ d, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ d → (∀ x ∉ K, d x = 0) → MemLp (Ω d) 2 ν :=
    fun d hd hd0 => (hΩc d hd).memLp_of_hasCompactSupport (.intro hK (hΩK d hd0))
  set S : Set (Lp (Fin 3 → ℝ) 2 ν) := {v | ∃ d, ∃ hd : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ d,
    ∃ hd0 : ∀ x ∉ K, d x = 0, v = (hmem d hd hd0).toLp}
  have : Nonempty S := ⟨⟨_, fun _ => 0, contMDiff_const, fun _ _ => rfl, rfl⟩⟩
  obtain ⟨g, hg⟩ := TopologicalSpace.exists_dense_seq S
  choose f hfs hfK hfv using fun i => (g i).2
  obtain ⟨w, hw, B, hB⟩ := exists_weights_tsum he hK hfs hfK
  -- coefficients
  have hae : ∀ {a a' : ℕ → ℝ}, a =ᵐ[(Measure.count : Measure ℕ)] a' → a = a' := fun h =>
    funext fun j => ae_iff_of_countable.1 h j (by simp)
  have hsum : ∀ p : Lp ℝ 1 (Measure.count : Measure ℕ),
      (Summable fun i => |p i|) ∧ ∑' i, |p i| = ‖p‖ := fun p => by
    have h1 : ∫⁻ i, ‖p i‖ₑ ∂Measure.count = ∑' i, ‖p i‖ₑ := lintegral_count _
    have hn : ‖p‖ = (∑' i, ‖p i‖ₑ).toReal := by
      rw [Lp.norm_def, eLpNorm_one_eq_lintegral_enorm, h1]
    have htop : ∑' i, ‖p i‖ₑ ≠ ⊤ := by
      rw [← h1, ← eLpNorm_one_eq_lintegral_enorm]
      exact (Lp.eLpNorm_lt_top p).ne
    simp only [Real.enorm_eq_ofReal_abs] at hn htop
    have hs : Summable fun i => |p i| := by
      refine (ENNReal.summable_toReal htop).congr fun i => ?_
      exact ENNReal.toReal_ofReal (abs_nonneg _)
    refine ⟨hs, ?_⟩
    rw [hn, ← ENNReal.ofReal_tsum_of_nonneg (fun i => abs_nonneg _) hs,
      ENNReal.toReal_ofReal (tsum_nonneg fun i => abs_nonneg _)]
  set c : Lp ℝ 1 (Measure.count : Measure ℕ) → M → Fin 3 → ℝ :=
    fun p x => ∑' i, (p i * w i) • f i x
  have hc : ∀ p, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (c p) ∧ ∀ x ∉ K, c p x = 0 := fun p =>
    ⟨(hB (fun i => p i) (hsum p).1).1, fun x hx => by simp [c, hfK _ x hx]⟩
  have hlin : ∀ p q (r : ℝ), c (p + r • q) = fun x => c p x + r • c q x := fun p q r => funext fun x => by
    have hpq : (fun i => (p + r • q : Lp ℝ 1 (Measure.count : Measure ℕ)) i) =
        fun i => p i + r * q i := hae ((Lp.coeFn_add p (r • q)).trans (by
      filter_upwards [Lp.coeFn_smul r q] with i hi
      simp [hi]))
    obtain ⟨-, hp, -⟩ := hB (fun i => p i) (hsum p).1
    obtain ⟨-, hq, -⟩ := hB (fun i => q i) (hsum q).1
    refine Eq.trans ?_ (((hp x).tsum_add ((hq x).const_smul r)).trans
      (congrArg _ ((hq x).tsum_const_smul r)))
    refine tsum_congr fun i => ?_
    simp only [congrFun hpq i, smul_smul, ← add_smul]
    ring_nf
  -- the bound of the differential
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (f := fun x k =>
    ∑ l, |structureFunction he (k + 1) (k + 2) l x|) (continuous_pi fun k =>
      continuous_finsetSum _ fun l _ => (contMDiff_structureFunction he (k + 1) (k + 2) l).continuous.abs).continuousOn
  have hbd : ∀ p x, ‖Ω (c p) x‖ ≤ K.indicator (fun _ => (2 + max A 0) * |B| * ‖p‖) x := by
    intro p x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      obtain ⟨-, -, h⟩ := hB (fun i => p i) (hsum p).1
      obtain ⟨h0, h1⟩ := h x
      have hBS : B * ‖p‖ ≤ |B| * ‖p‖ := mul_le_mul_of_nonneg_right (le_abs_self B) (norm_nonneg p)
      rw [(hsum p).2] at h0 h1
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
      simp only [Ω, frameCurl_eq_of_mdifferentiableAt ((hc p).1.mdifferentiableAt (by simp)),
        Real.norm_eq_abs]
      have e1 : ∀ i j, |frameDeriv e i (c p) x j| ≤ |B| * ‖p‖ := fun i j =>
        ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm _ j)).trans ((h1 i).trans hBS)
      have e2 : |∑ l, structureFunction he (k + 1) (k + 2) l x * c p x l| ≤
          max A 0 * (|B| * ‖p‖) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ l, |structureFunction he (k + 1) (k + 2) l x * c p x l|
            ≤ ∑ l, |structureFunction he (k + 1) (k + 2) l x| * (|B| * ‖p‖) :=
              Finset.sum_le_sum fun l _ => by
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (((Real.norm_eq_abs _).symm.le.trans
                  (norm_le_pi_norm _ l)).trans (h0.trans hBS)) (abs_nonneg _)
          _ ≤ _ := by
              rw [← Finset.sum_mul]
              exact mul_le_mul_of_nonneg_right (((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
                (norm_le_pi_norm (fun k => ∑ l, |structureFunction he (k + 1) (k + 2) l x|) k))).trans
                ((hA x hx).trans (le_max_left A 0))) (by positivity)
      refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add (e1 _ _) (e1 _ _)))
        e2).trans (le_of_eq ?_))
      ring
    · rw [indicator_of_notMem hx, hΩK (c p) (hc p).2 x hx, norm_zero]
  set T : (Fin 3 → ℝ) →L[ℝ] TripleSpace := ((tripleEquiv : V₈ →L[ℝ] TripleSpace).comp
    ((ContinuousLinearMap.inr ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)).comp
      (ContinuousLinearMap.inl ℝ (Fin 3 → ℝ) ℝ))).comp (-ContinuousLinearMap.id ℝ (Fin 3 → ℝ))
  have hT : ∀ v, T v = tripleEquiv ((0, fun k => -v k, 0) : V₈) := fun v => rfl
  set L : Lp ℝ 1 (Measure.count : Measure ℕ) →ₗ[ℝ] Lp (Fin 3 → ℝ) 2 ν :=
    LinearMap.mk ⟨fun p => (hmem (c p) (hc p).1 (hc p).2).toLp, fun p q => by
      refine Lp.ext ?_
      filter_upwards [(hmem (c (p + q)) (hc _).1 (hc _).2).coeFn_toLp,
        (hmem (c p) (hc p).1 (hc p).2).coeFn_toLp, (hmem (c q) (hc q).1 (hc q).2).coeFn_toLp,
        Lp.coeFn_add ((hmem (c p) (hc p).1 (hc p).2).toLp _) ((hmem (c q) (hc q).1 (hc q).2).toLp _)]
        with x h1 h2 h3 h4
      rw [h1, h4, Pi.add_apply, h2, h3]
      funext k
      have h := hlin p q 1
      simp only [one_smul] at h
      simp only [Ω, h, Pi.add_apply]
      simpa using frameCurl_add_smul (hc p).1 (hc q).1 1 k x⟩ fun r q => by
      refine Lp.ext ?_
      filter_upwards [(hmem (c (r • q)) (hc _).1 (hc _).2).coeFn_toLp,
        (hmem (c q) (hc q).1 (hc q).2).coeFn_toLp,
        Lp.coeFn_smul r ((hmem (c q) (hc q).1 (hc q).2).toLp _)] with x h1 h2 h3
      simp only [RingHom.id_apply]
      rw [h1, h3, Pi.smul_apply, h2]
      funext k
      have h0 : c 0 = fun _ => 0 := funext fun y => by
        simp [c]
      have h := hlin 0 q r
      simp only [zero_add, h0] at h
      simp only [Ω, h, Pi.smul_apply, smul_eq_mul]
      refine (?_ : _ = frameCurl he (fun i y => ((fun _ => (0 : Fin 3 → ℝ)) y + r • c q y) i) k x).trans ?_
      · simp
      · rw [frameCurl_add_smul contMDiff_const (hc q).1]
        rw [show (fun i (_ : M) => (0 : Fin 3 → ℝ) i) = fun _ _ => (0 : ℝ) from rfl,
          frameCurl_zero_form, zero_add]
  have hfin : ν K ≠ ⊤ := hK.measure_lt_top.ne
  set Lc := L.mkContinuous (((2 + max A 0) * |B|) * (ν K).toReal ^ (1 / (2 : ℝ))) fun p => by
    show ‖(hmem (c p) (hc p).1 (hc p).2).toLp‖ ≤ _
    rw [Lp.norm_toLp]
    have hle := eLpNorm_mono_real (p := 2) (μ := ν) (hbd p)
    rw [eLpNorm_indicator_const hK.isClosed.measurableSet two_ne_zero ENNReal.ofNat_ne_top] at hle
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top enorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by simp) hfin)) hle).trans (le_of_eq ?_)
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_enorm, Real.norm_of_nonneg (by positivity)]
    simp
    ring
  refine ⟨c, T.compLpL 2 ν ∘L Lc, hc, fun p => ?_, ⟨(2 + max A 0) * |B|, fun p x k => ?_⟩,
    fun β hβ horth d hd hd0 => ?_⟩
  · filter_upwards [T.coeFn_compLpL (Lc p), (hmem (c p) (hc p).1 (hc p).2).coeFn_toLp]
      with x h1 h2
    refine h1.trans ?_
    rw [show (Lc p : Lp (Fin 3 → ℝ) 2 ν) x = _ from h2, hT]
  · exact ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm (Ω (c p) x) k)).trans
      ((hbd p x).trans (indicator_le_self' (fun _ _ => by positivity) x))
  -- orthogonality passes to the closure
  set F : Lp (Fin 3 → ℝ) 2 ν → ℝ := fun v => ∫ x, ∑ k, β x k * v x k ∂ν
  have hF : Continuous F := by
    set φ : ∀ k, (Fin 3 → ℝ) →L[ℝ] ℝ := fun k =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k
    have heq : F = fun v => ∑ k, ⟪((φ k).comp_memLp' hβ).toLp, (φ k).compLpL 2 ν v⟫ := funext fun v => by
      simp only [F, L2.inner_def]
      rw [integral_finsetSum _ fun k _ => ?_]
      · refine Finset.sum_congr rfl fun k _ => integral_congr_ae ?_
        filter_upwards [((φ k).comp_memLp' hβ).coeFn_toLp, (φ k).coeFn_compLpL v] with x h1 h2
        rw [h1]
        simp only [RCLike.inner_apply, conj_trivial, Function.comp_apply]
        rw [show ((φ k).compLpL 2 ν v) x = v x k from h2]
        exact mul_comm _ _
      · exact ((φ k).comp_memLp' hβ).integrable_mul ((φ k).comp_memLp' (Lp.memLp v))
    rw [heq]
    exact continuous_finsetSum _ fun k _ => continuous_const.inner ((φ k).compLpL 2 ν).continuous
  have hzero : ∀ v : S, F v = 0 := fun v => by
    refine congrFun (Continuous.ext_on (f := fun v : S => F v) (g := fun _ => 0) hg
      (hF.comp continuous_subtype_val) continuous_const ?_) v
    rintro _ ⟨i, rfl⟩
    set δ : Lp ℝ 1 (Measure.count : Measure ℕ) :=
      indicatorConstLp 1 (measurableSet_singleton i) (by simp) (1 : ℝ)
    have hδ : c δ = fun x => w i • f i x := funext fun x => by
      have hco : ∀ j, δ j = ({i} : Set ℕ).indicator (fun _ => (1 : ℝ)) j :=
        congrFun (hae indicatorConstLp_coeFn)
      simp only [c, hco]
      rw [tsum_eq_single i fun j hj => by simp [hj]]
      simp
    have h := horth δ
    rw [hδ] at h
    have hw' : ∀ x k, frameCurl he (fun j y => (w i • f i y) j) k x =
        w i * frameCurl he (fun j y => f i y j) k x := fun x k => by
      have := frameCurl_add_smul (he := he) (c := fun _ => (0 : Fin 3 → ℝ)) contMDiff_const
        (hfs i) (w i) k x
      simp only [zero_add] at this
      rw [this, show (fun i (_ : M) => (0 : Fin 3 → ℝ) i) = fun _ _ => (0 : ℝ) from rfl,
        frameCurl_zero_form, zero_add]
    simp only [hw', mul_left_comm _ (w i), ← Finset.mul_sum, integral_const_mul, mul_eq_zero,
      (hw i).ne', false_or] at h
    refine Eq.trans ?_ h
    refine integral_congr_ae ?_
    rw [hfv i]
    filter_upwards [(hmem (f i) (hfs i) (hfK i)).coeFn_toLp] with x hx
    simp [Ω, hx]
  refine Eq.trans ?_ (hzero ⟨(hmem d hd hd0).toLp, d, hd, hd0, rfl⟩)
  refine integral_congr_ae ?_
  filter_upwards [(hmem d hd hd0).coeFn_toLp] with x hx
  simp [Ω, hx]

end SeibergWitten.Cylinder
