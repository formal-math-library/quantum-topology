/-
Forms that are constant far out on flat four-space and the weighted Sobolev spaces.
-/
import Canon.Lemmas.TopologicalTheories.Excision.LineForms
import Canon.Lemmas.TopologicalTheories.Excision.SobolevEnds

/-!
# Weights on flat four-space

On flat space times the line a form that is constant far out on one end and vanishes elsewhere lies
in the weighted Sobolev spaces for the weights of one sign only: for positive weights if it is
constant on the first end, and for negative ones if it is constant on the second.

## Main results

* `FarTopology.Excision.LineModel.timeForm_mem_iff_early`, `timeValue_mem_iff_early`,
  `timeForm_mem_iff_late`, `timeValue_mem_iff_late`: the weights.
-/

noncomputable section

namespace FarTopology.Excision.LineModel

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory InstantonWeb
open InstantonWeb.FlatModel InstantonWeb.CylinderModel
open InstantonFloer.Admissible (timeCut timeCut_eq_one timeCut_eq_zero contDiff_timeCut
  norm_iteratedFDeriv_comp_fst_le)

/-! ### Sections that are constant far out do not decay -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The square mean with the weight is part of the norm. -/
theorem lintegral_le_normSq (ε : ℝ) (k : ℕ) (C : Set (Coord 4)) (v : Coord 4 → F) :
    ∫⁻ z in C, ‖Real.exp (ε * z 0) • v z‖ₑ ^ 2 ≤ normSq ε k C v := by
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun j => ∫⁻ z in C,
    ‖iteratedFDeriv ℝ j (fun y : Coord 4 => Real.exp (ε * y 0) • v y) z‖ₑ ^ 2)
      (fun _ _ => zero_le) (Finset.mem_range.2 k.succ_pos))
  simp only [← ofReal_norm, norm_iteratedFDeriv_zero]

/-- A section that is bounded below far out on a half cylinder is no limit of sections with compact
support. -/
theorem false_of_tendsto_normSq {T T' : Set ℝ} (hT' : T' ⊆ T)
    (hm : MeasurableSet T') (hv : ∀ R : ℝ, volume (T' ∩ {t | R < |t|}) = ⊤) {Ω : Set (Coord 4)}
    (hTΩ : ∀ z : Coord 4, z 0 ∈ T → z ∈ Ω) {φ : ℕ → Coord 4 → F} {u : Coord 4 → F}
    (hφ : ∀ n, ContDiffOn ℝ ∞ (φ n) Ω) (hs : ∀ n, ∃ K : Set (Coord 4), IsCompact K ∧
      ∀ z ∈ Ω, z ∉ K → φ n z = 0) (hu : ∀ z, Tendsto (fun n => φ n z) atTop (𝓝 (u z))) {ε : ℝ}
    {k : ℕ} (h : Tendsto (fun n : ℕ × ℕ =>
      normSq ε k {z | z 0 ∈ T ∧ spacePart z ∈ Metric.closedBall 0 1} (φ n.1 - φ n.2)) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) (hb : ∀ z : Coord 4, z 0 ∈ T' → c ≤ ‖Real.exp (ε * z 0) • u z‖) :
    False := by
  refine false_of_tendsto_lintegral hT' hm hv hTΩ (fun n => (hφ n).continuousOn) hs hu
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun n => lintegral_le_normSq ε k _ _) hc hb

/-- A limit of sections with compact support that is constant on the first end, and not zero,
belongs to a positive weight. -/
theorem pos_of_tendsToIn {φ : ℕ → lineAtlas.Index → Coord 4 → F}
    (hφ : ∀ n i, ContDiffOn ℝ ∞ (φ n i) (lineAtlas.domain i))
    (hs : ∀ n, IsCompactlySupported (φ n)) {u : lineAtlas.Index → Coord 4 → F} {ε : ℝ} {k : ℕ}
    (h : TendsToIn earlyEnd lateEnd ε k φ u) {w : F} (hw : w ≠ 0)
    (hu : ∀ z : Coord 4, z 0 ≤ -3 → u (1 : Fin 3) z = w) : 0 < ε := by
  by_contra hε
  refine false_of_tendsto_normSq (T := Iic (-2)) (T' := Iic (-3)) (φ := fun n => φ n (1 : Fin 3))
    (Ω := lineAtlas.domain (1 : Fin 3))
    (Iic_subset_Iic.2 (by norm_num)) measurableSet_Iic (fun R => ?_)
    (fun z (hz : z 0 ≤ -2) => show z 0 < -1 by linarith) (fun n => hφ n _) (fun n => ?_) (h.1 _)
    (h.2.2.1 () _ (subset_univ _) (isCompact_closedBall 0 1))
    (norm_pos_iff.2 hw) fun z (hz : z 0 ≤ -3) => ?_
  · refine measure_mono_top (s₁ := Iio (min (-3) (-R))) (fun t ht => ?_) Real.volume_Iio
    obtain ⟨h1, h2⟩ := lt_min_iff.1 (mem_Iio.1 ht)
    exact ⟨h1.le, lt_abs.2 (.inr (lt_neg.1 h2))⟩
  · obtain ⟨C, hC, h1⟩ := hs n
    exact ⟨C, hC, h1 (1 : Fin 3)⟩
  · rw [hu z hz, norm_smul, Real.norm_eq_abs, Real.abs_exp]
    exact le_mul_of_one_le_left (norm_nonneg _)
      (Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hε) (by linarith)))

/-- If it is constant on the second end, the weight is negative. -/
theorem neg_of_tendsToIn {φ : ℕ → lineAtlas.Index → Coord 4 → F}
    (hφ : ∀ n i, ContDiffOn ℝ ∞ (φ n i) (lineAtlas.domain i))
    (hs : ∀ n, IsCompactlySupported (φ n)) {u : lineAtlas.Index → Coord 4 → F} {ε : ℝ} {k : ℕ}
    (h : TendsToIn earlyEnd lateEnd ε k φ u) {w : F} (hw : w ≠ 0)
    (hu : ∀ z : Coord 4, 3 ≤ z 0 → u (2 : Fin 3) z = w) : ε < 0 := by
  by_contra hε
  refine false_of_tendsto_normSq (T := Ici 2) (T' := Ici 3) (φ := fun n => φ n (2 : Fin 3))
    (Ω := lineAtlas.domain (2 : Fin 3))
    (Ici_subset_Ici.2 (by norm_num)) measurableSet_Ici (fun R => ?_)
    (fun z (hz : 2 ≤ z 0) => show 1 < z 0 by linarith) (fun n => hφ n _) (fun n => ?_) (h.1 _)
    (h.2.2.2 () _ (subset_univ _) (isCompact_closedBall 0 1))
    (norm_pos_iff.2 hw) fun z (hz : 3 ≤ z 0) => ?_
  · refine measure_mono_top (s₁ := Ioi (max 3 R)) (fun t ht => ?_) Real.volume_Ioi
    obtain ⟨h1, h2⟩ := max_lt_iff.1 (mem_Ioi.1 ht)
    exact ⟨h1.le, lt_abs.2 (.inl h2)⟩
  · obtain ⟨C, hC, h1⟩ := hs n
    exact ⟨C, hC, h1 (2 : Fin 3)⟩
  · rw [hu z hz, norm_smul, Real.norm_eq_abs, Real.abs_exp]
    exact le_mul_of_one_le_left (norm_nonneg _)
      (Real.one_le_exp (mul_nonneg (not_lt.1 hε) (by linarith)))

/-! ### Sections that decay are limits of their cuts -/

/-- The functions that cut flat 4-space off far out. -/
def lineCut (n : ℕ) (z : Coord 4) : ℝ :=
  timeCut (z 0 / (n + 2)) * timeCut (‖spacePart z‖ ^ 2 / (n + 2))

theorem contDiff_lineCut (n : ℕ) : ContDiff ℝ ∞ (lineCut n) := by
  have h : ContDiff ℝ ∞ fun z : Coord 4 => spacePart z :=
    ((ContinuousLinearMap.snd ℝ ℝ (Coord 3)).comp timeSpaceCLM).contDiff
  have h0 : ContDiff ℝ ∞ fun z : Coord 4 => z 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
  exact (contDiff_timeCut.comp (h0.div_const _)).mul
    (contDiff_timeCut.comp ((h.norm_sq ℝ).div_const _))

/-- Over a compact set they are cuts in the time from some place on. -/
theorem eventually_lineCut_eq {C : Set (Coord 3)} (hC : IsCompact C) : ∀ᶠ n : ℕ in atTop,
    ∀ z, spacePart z ∈ C → lineCut n z = timeCut (z 0 / (n + 2)) := by
  obtain ⟨r, hr⟩ := hC.exists_bound_of_continuousOn (f := fun x => ‖x‖ ^ 2) (by fun_prop)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop r] with n hn z hz
  rw [lineCut, timeCut_eq_one (t := ‖spacePart z‖ ^ 2 / (n + 2)), mul_one]
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 2), div_le_one (by positivity)]
  exact (hr _ hz).trans (by linarith)

/-- On a compact set they are one from some place on. -/
theorem eventually_lineCut_eq_one {K : Set (Coord 4)} (hK : IsCompact K) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ K, lineCut n z = 1 := by
  obtain ⟨r, hr⟩ := hK.exists_bound_of_continuousOn (f := fun z : Coord 4 => z 0)
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.continuousOn
  have hs : Continuous (spacePart : Coord 4 → Coord 3) :=
    ((ContinuousLinearMap.snd ℝ ℝ (Coord 3)).comp timeSpaceCLM).continuous
  filter_upwards [eventually_lineCut_eq (hK.image hs),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop r] with n hn hn' z hz
  rw [hn z (mem_image_of_mem _ hz), timeCut_eq_one]
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 2), div_le_one (by positivity)]
  exact (hr _ hz).trans (by linarith)

/-- They have compact support. -/
theorem isCompactlySupported_lineCut (n : ℕ) (v : lineAtlas.Index → Coord 4 → F) :
    IsCompactlySupported fun i z => lineCut n z • v i z := by
  refine ⟨Metric.closedBall 0 (4 * (n + 2)), isCompact_closedBall _ _, fun i z _ hz => ?_⟩
  have hn : (0 : ℝ) < n + 2 := by positivity
  suffices lineCut n z = 0 by
    show lineCut n z • v i z = 0
    rw [this, zero_smul]
  rcases le_or_gt (2 * (n + 2 : ℝ)) |z 0| with h1 | h1
  · rw [lineCut, timeCut_eq_zero, zero_mul]
    rwa [abs_div, abs_of_pos hn, le_div_iff₀ hn]
  · rw [lineCut, timeCut_eq_zero (t := ‖spacePart z‖ ^ 2 / (n + 2)), mul_zero]
    rw [abs_div, abs_of_pos hn, le_div_iff₀ hn, abs_of_nonneg (sq_nonneg _)]
    have h2 : ‖z‖ ^ 2 = z 0 ^ 2 + ‖spacePart z‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      exact Fin.sum_univ_succ _
    have h3 : 4 * (n + 2) < ‖z‖ := not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)
    have h4 : z 0 ^ 2 ≤ (2 * (n + 2 : ℝ)) ^ 2 := sq_le_sq' (abs_lt.1 h1).1.le (abs_lt.1 h1).2.le
    nlinarith [mul_self_le_mul_self (by positivity) h3.le, n.cast_nonneg (α := ℝ)]

/-- The norm depends only on the function near the set. -/
theorem normSq_congr_nhds {C : Set (Coord 4)} (hC : MeasurableSet C) {v w : Coord 4 → F}
    (h : ∀ z ∈ C, v =ᶠ[𝓝 z] w) (ε : ℝ) (k : ℕ) : normSq ε k C v = normSq ε k C w :=
  Finset.sum_congr rfl fun j _ => setLIntegral_congr_fun hC fun z hz => by
    have h1 : (fun y : Coord 4 => Real.exp (ε * y 0) • v y) =ᶠ[𝓝 z]
        fun y => Real.exp (ε * y 0) • w y := (h z hz).mono fun y hy => by simp only [hy]
    simp only [(h1.iteratedFDeriv ℝ j).eq_of_nhds]

/-- A smooth section that decays exponentially in the weight at both ends is the limit of its
cuts. -/
theorem tendsToIn_lineCut {v : lineAtlas.Index → Coord 4 → F}
    (hv : ∀ i, ContDiffOn ℝ ∞ (v i) (lineAtlas.domain i)) {ε : ℝ}
    (hl : earlyEnd.Decays (Iic (-2)) ε v) (hr : lateEnd.Decays (Ici 2) ε v) (k : ℕ) :
    TendsToIn earlyEnd lateEnd ε k (fun n i z => lineCut n z • v i z) v := by
  have h1 {p : ℕ → Prop} (h : ∀ᶠ n in atTop, p n) : ∀ᶠ n : ℕ × ℕ in atTop, p n.1 ∧ p n.2 := by
    have h2 := (tendsto_fst (f := (atTop : Filter ℕ)) (g := (atTop : Filter ℕ))).eventually h
    have h3 := (tendsto_snd (f := (atTop : Filter ℕ)) (g := (atTop : Filter ℕ))).eventually h
    rw [prod_atTop_atTop_eq] at h2 h3
    exact h2.and h3
  have key {T T' : Set ℝ} (hT : IsOpen T) (hT' : T' ⊆ T) (hc : IsClosed T')
      (e : CylindricalEnd lineMetric flatMetric lineCollar T) (hd : e.Decays T' ε v)
      (C : Set (Coord 3)) (hC : IsCompact C) : Tendsto (fun n : ℕ × ℕ =>
        normSq ε k {z | z 0 ∈ T' ∧ spacePart z ∈ C} ((fun z => lineCut n.1 z • v (e.index ()) z) -
          fun z => lineCut n.2 z • v (e.index ()) z)) atTop (𝓝 0) := by
    obtain ⟨C', hC', hCC'⟩ := exists_compact_superset hC
    obtain ⟨μ, hμ, hd⟩ := hd () C (subset_univ _) hC
    have hs : Continuous (spacePart : Coord 4 → Coord 3) :=
      ((ContinuousLinearMap.snd ℝ ℝ (Coord 3)).comp timeSpaceCLM).continuous
    have h2 := tendsto_normSq_end hT hT' isOpen_interior hC hCC' (v := v (e.index ()))
      ((hv _).mono fun z hz => (Set.ext_iff.1 (e.domain_index ()) z).2 ⟨hz.1, trivial⟩) hμ hd
      (w := fun n z => (timeCut (z 0 / (n.1 + 2)) - timeCut (z 0 / (n.2 + 2))) • v (e.index ()) z)
      (fun _ _ _ _ => rfl) k
    refine h2.congr' ?_
    filter_upwards [h1 (eventually_lineCut_eq hC')] with n hn
    refine normSq_congr_nhds (measurableSet_halfCylinder hc hC) (fun z hz => ?_) ε k
    filter_upwards [(isOpen_interior.preimage hs).mem_nhds (hCC' hz.2)] with y hy
    have hy' := interior_subset hy
    simp only [Pi.sub_apply, hn.1 y hy', hn.2 y hy', sub_smul]
  refine ⟨fun i z => ?_, fun i C hCA hC => ?_, fun i C _ hC => ?_, fun i C _ hC => ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lineCut_eq_one (isCompact_singleton (x := z))] with n hn
    rw [hn _ (mem_singleton _), one_smul]
  · obtain ⟨C', hC', hCC'⟩ := exists_compact_superset hC
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h1 (eventually_lineCut_eq_one hC')] with n hn
    refine (normSq_of_zero 0 k C).symm.trans
      (normSq_congr_nhds hC.measurableSet (fun z hz => ?_) 0 k)
    filter_upwards [mem_interior_iff_mem_nhds.1 (hCC' hz)] with y hy
    simp [hn.1 y hy, hn.2 y hy]
  · exact key isOpen_Iio (Iic_subset_Iio.2 (by norm_num)) isClosed_Iic earlyEnd hl C hC
  · exact key isOpen_Ioi (Ici_subset_Ioi.2 (by norm_num)) isClosed_Ici lateEnd hr C hC

/-! ### Functions of the time -/

variable {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {ε : ℝ}
include hf

/-- A function of the time that is constant far out decays in a weight that does. -/
theorem exists_norm_iteratedFDeriv_weight_le {T : Set ℝ} {μ : ℝ}
    (hμ : ∀ t ∈ T, ε * t = -μ * |t|) {a : ℝ} (h : ∀ t ∈ T, 3 < |t| → f =ᶠ[𝓝 t] fun _ => a) (j : ℕ) :
    ∃ c : ℝ, ∀ t ∈ T, ‖iteratedFDeriv ℝ j (fun s => Real.exp (ε * s) * f s) t‖ ≤
      c * Real.exp (-μ * |t|) := by
  have hs : ContDiff ℝ ∞ fun s => Real.exp (ε * s) * f s :=
    (contDiff_const.mul contDiff_id).exp.mul hf
  obtain ⟨c, hc⟩ := (isCompact_Icc (a := (-3 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    (f := fun t => Real.exp (μ * |t|) • iteratedFDeriv ℝ j (fun s => Real.exp (ε * s) * f s) t)
    (Continuous.continuousOn ((by fun_prop : Continuous fun t : ℝ => Real.exp (μ * |t|)).smul
      (hs.continuous_iteratedFDeriv (m := j) (by exact_mod_cast le_top))))
  refine ⟨max c (|ε| ^ j * |a|), fun t ht => ?_⟩
  have he : Real.exp (-μ * |t|) * Real.exp (μ * |t|) = 1 := by rw [← Real.exp_add]; simp
  rcases le_or_gt |t| 3 with h3 | h3
  · have h1 := hc t (abs_le.1 h3)
    rw [norm_smul, Real.norm_eq_abs, Real.abs_exp] at h1
    calc _ = Real.exp (-μ * |t|) * (Real.exp (μ * |t|) *
          ‖iteratedFDeriv ℝ j (fun s => Real.exp (ε * s) * f s) t‖) := by
            rw [← mul_assoc, he, one_mul]
      _ ≤ Real.exp (-μ * |t|) * c := by gcongr
      _ ≤ _ := by
        rw [mul_comm]
        gcongr
        exact le_max_left _ _
  · have h1 : (fun s => Real.exp (ε * s) * f s) =ᶠ[𝓝 t] fun s => a * Real.exp (ε * s) :=
      (h t ht h3).mono fun s hs => by simp only [hs, mul_comm]
    rw [(h1.iteratedFDeriv ℝ j).eq_of_nhds, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul, norm_mul, norm_mul, norm_pow,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, hμ t ht, ← mul_assoc,
      mul_comm |a|]
    gcongr
    exact le_max_right _ _

/-- A section that is a function of the time on an end decays there if the function does. -/
theorem decays_of_time {T T' : Set ℝ} (hT : IsOpen T) (hT' : T' ⊆ T)
    (e : CylindricalEnd lineMetric flatMetric lineCollar T) {v : lineAtlas.Index → Coord 4 → F}
    {w : F} (hv : ∀ z ∈ lineAtlas.domain (e.index ()), v (e.index ()) z = f (z 0) • w) {μ : ℝ}
    (hμ : 0 < μ) (hb : ∀ j : ℕ, ∃ c : ℝ, ∀ t ∈ T',
      ‖iteratedFDeriv ℝ j (fun s => Real.exp (ε * s) * f s) t‖ ≤ c * Real.exp (-μ * |t|)) :
    e.Decays T' ε v := by
  have hs : ContDiff ℝ ∞ fun s => Real.exp (ε * s) * f s :=
    (contDiff_const.mul contDiff_id).exp.mul hf
  refine fun i C _ _ => ⟨μ, hμ, fun j => ?_⟩
  obtain ⟨c, hc⟩ := hb j
  refine ⟨‖w‖ * c, fun p hp => ?_⟩
  have h1 : (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • v (e.index i) (timeCons q.1 q.2)) =ᶠ[𝓝 p]
      ContinuousLinearMap.toSpanSingleton ℝ w ∘
        fun q : ℝ × Coord 3 => Real.exp (ε * q.1) * f q.1 := by
    filter_upwards [(hT.preimage continuous_fst).mem_nhds (hT' hp.1)] with q hq
    have h2 := hv (timeCons q.1 q.2) ((Set.ext_iff.1 (e.domain_index ()) _).2 ⟨hq, trivial⟩)
    rw [Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, mul_smul]
    exact congrArg _ h2
  rw [(h1.iteratedFDeriv ℝ j).eq_of_nhds, mul_assoc]
  refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left _ (hs.comp contDiff_fst).contDiffAt
    (by exact_mod_cast le_top)).trans ?_
  rw [ContinuousLinearMap.norm_toSpanSingleton]
  exact mul_le_mul_of_nonneg_left ((norm_iteratedFDeriv_comp_fst_le hs j p).trans (hc _ hp.1))
    (norm_nonneg w)

/-! ### The weights of the two forms -/

/-- A function of the time that is one far out on the first end and zero elsewhere decays in
positive weights. -/
theorem decays_early (h0 : ∀ t ≥ -2, f t = 0) (h1 : ∀ t ≤ -3, f t = 1) (hε : 0 < ε)
    {v : lineAtlas.Index → Coord 4 → F} {w : F}
    (hv : ∀ i, ∀ z ∈ lineAtlas.domain i, v i z = f (z 0) • w) :
    earlyEnd.Decays (Iic (-2)) ε v ∧ lateEnd.Decays (Ici 2) ε v := by
  refine ⟨decays_of_time hf isOpen_Iio (Iic_subset_Iio.2 (by norm_num)) _ (hv _) hε
    (exists_norm_iteratedFDeriv_weight_le hf (fun t ht => ?_) (a := 1) fun t ht h3 => ?_),
    decays_of_time hf isOpen_Ioi (Ici_subset_Ioi.2 (by norm_num)) _ (hv _) one_pos
      fun j => ⟨0, fun t ht => ?_⟩⟩
  · rw [abs_of_nonpos (by linarith [mem_Iic.1 ht])]
    ring
  · have h4 : t < -3 := by
      rw [abs_of_nonpos (by linarith [mem_Iic.1 ht])] at h3
      linarith
    filter_upwards [Iio_mem_nhds h4] with s hs using h1 s (le_of_lt hs)
  · have h2 : (fun s => Real.exp (ε * s) * f s) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds (show -2 < t by linarith [mem_Ici.1 ht])] with s hs
      rw [h0 s (le_of_lt hs), mul_zero]
    rw [(h2.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_zero]
    simp

/-- One that is one far out on the second end and zero elsewhere decays in negative weights. -/
theorem decays_late (h0 : ∀ t ≤ 2, f t = 0) (h1 : ∀ t ≥ 3, f t = 1) (hε : ε < 0)
    {v : lineAtlas.Index → Coord 4 → F} {w : F}
    (hv : ∀ i, ∀ z ∈ lineAtlas.domain i, v i z = f (z 0) • w) :
    earlyEnd.Decays (Iic (-2)) ε v ∧ lateEnd.Decays (Ici 2) ε v := by
  refine ⟨decays_of_time hf isOpen_Iio (Iic_subset_Iio.2 (by norm_num)) _ (hv _) one_pos
      fun j => ⟨0, fun t ht => ?_⟩,
    decays_of_time hf isOpen_Ioi (Ici_subset_Ioi.2 (by norm_num)) _ (hv _) (neg_pos.2 hε)
      (exists_norm_iteratedFDeriv_weight_le hf (fun t ht => ?_) (a := 1) fun t ht h3 => ?_)⟩
  · have h2 : (fun s => Real.exp (ε * s) * f s) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (show t < 2 by linarith [mem_Iic.1 ht])] with s hs
      rw [h0 s (le_of_lt hs), mul_zero]
    rw [(h2.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_zero]
    simp
  · rw [abs_of_nonneg (by linarith [mem_Ici.1 ht])]
    ring
  · have h4 : 3 < t := by
      rwa [abs_of_nonneg (by linarith [mem_Ici.1 ht])] at h3
    filter_upwards [Ioi_mem_nhds h4] with s hs using h1 s (le_of_lt hs)

/-- The form lies in the space if it decays. -/
theorem timeForm_mem (hl : earlyEnd.Decays (Iic (-2)) ε (timeForm f))
    (hr : lateEnd.Decays (Ici 2) ε (timeForm f)) :
    timeForm f ∈ weightedForms earlyEnd lateEnd lineBundle ε := by
  have h1 := isOneForm_timeForm hf
  have h2 (n : ℕ) : lineBundle.IsOneForm fun i z =>
      lineCut n (lineAtlas.chart i z) • timeForm f i z :=
    isOneForm_smul (fun _ => (contDiff_lineCut n).contDiffOn) h1
  exact ⟨fun n i z => lineCut n z • timeForm f i z, fun n =>
    ⟨h2 n, isCompactlySupported_lineCut n (timeForm f)⟩,
    tendsToIn_lineCut (contDiffOn_of_isOneForm h1) hl hr 5⟩

/-- The pair lies in the space if it decays. -/
theorem timeValue_mem (hl : earlyEnd.Decays (Iic (-2)) ε (valueAt (timeValue f)))
    (hr : lateEnd.Decays (Ici 2) ε (valueAt (timeValue f))) :
    timeValue f ∈ weightedValues earlyEnd lateEnd lineBundle ε := by
  have h1 := isZeroForm_timeValue hf
  have h2 := isTwoForm_timeValue (f := f)
  have h3 (n : ℕ) : lineBundle.IsZeroForm fun i z =>
      lineCut n (lineAtlas.chart i z) • (timeValue f).1 i z :=
    isZeroForm_smul (fun _ => (contDiff_lineCut n).contDiffOn) h1
  have h4 (n : ℕ) : lineBundle.IsTwoForm fun i z =>
      lineCut n (lineAtlas.chart i z) • (timeValue f).2 i z :=
    isTwoForm_smul (fun _ => (contDiff_lineCut n).contDiffOn) h2.1
  refine ⟨fun n => (fun i z => lineCut n z • (timeValue f).1 i z,
    fun i z => lineCut n z • (timeValue f).2 i z), fun n => ⟨h3 n, h4 n, fun i z hz μ ν => ?_,
      isCompactlySupported_lineCut n (valueAt (timeValue f))⟩,
    tendsToIn_lineCut (contDiffOn_valueAt h1 h2.1) hl hr 4⟩
  rw [selfDual_smul (β := (timeValue f).2) _ rfl, h2.2 i z hz]
  rfl

omit hf in
/-- The pair is a function of the time. -/
theorem valueAt_timeValue (i : lineAtlas.Index) {z : Coord 4} (hz : z ∈ lineAtlas.domain i) :
    valueAt (timeValue f) i z = f (z 0) • (generator, 0) :=
  Prod.ext (if_pos hz) (funext fun _ => funext fun _ => (smul_zero_end _).symm)

/-- **A form that is constant far out on the first end** and zero elsewhere lies in the weighted
spaces exactly for positive weights. -/
theorem timeForm_mem_iff_early (h0 : ∀ t ≥ -2, f t = 0) (h1 : ∀ t ≤ -3, f t = 1) :
    timeForm f ∈ weightedForms earlyEnd lateEnd lineBundle ε ↔ 0 < ε := by
  refine ⟨fun ⟨φ, hφ, h⟩ => ?_, fun hε => ?_⟩
  · refine pos_of_tendsToIn (F := Fin 4 → End3) (fun n => contDiffOn_of_isOneForm (hφ n).1)
      (fun n => (hφ n).2) h timeFactor_ne_zero fun z hz => ?_
    have h2 := timeForm_eq (f := f) (1 : Fin 3) (z := z) (show z 0 < -1 by linarith)
    rw [h1 _ hz] at h2
    exact h2.trans (one_smul ℝ _)
  · have h2 := decays_early (F := Fin 4 → End3) hf h0 h1 hε (v := timeForm f) (w := timeFactor)
      fun i z hz => timeForm_eq i hz
    exact timeForm_mem hf h2.1 h2.2

/-- A pair that is constant far out on the first end. -/
theorem timeValue_mem_iff_early (h0 : ∀ t ≥ -2, f t = 0) (h1 : ∀ t ≤ -3, f t = 1) :
    timeValue f ∈ weightedValues earlyEnd lateEnd lineBundle ε ↔ 0 < ε := by
  refine ⟨fun ⟨φ, hφ, h⟩ => ?_, fun hε => ?_⟩
  · refine pos_of_tendsToIn (F := End3 × (Fin 4 → Fin 4 → End3)) (w := (generator, 0))
      (fun n => contDiffOn_valueAt (hφ n).1 (hφ n).2.1) (fun n => (hφ n).2.2.2) h
      (fun hw => generator_ne_zero (congrArg Prod.fst hw)) fun z hz => ?_
    have h2 := valueAt_timeValue (f := f) (1 : Fin 3) (z := z) (show z 0 < -1 by linarith)
    rw [h1 _ hz] at h2
    exact h2.trans (one_smul ℝ _)
  · have h2 := decays_early (F := End3 × (Fin 4 → Fin 4 → End3)) hf h0 h1 hε
      (v := valueAt (timeValue f)) (w := (generator, 0)) fun i z hz => valueAt_timeValue i hz
    exact timeValue_mem hf h2.1 h2.2

/-- **A form that is constant far out on the second end** and zero elsewhere lies in the weighted
spaces exactly for negative weights. -/
theorem timeForm_mem_iff_late (h0 : ∀ t ≤ 2, f t = 0) (h1 : ∀ t ≥ 3, f t = 1) :
    timeForm f ∈ weightedForms earlyEnd lateEnd lineBundle ε ↔ ε < 0 := by
  refine ⟨fun ⟨φ, hφ, h⟩ => ?_, fun hε => ?_⟩
  · refine neg_of_tendsToIn (F := Fin 4 → End3) (fun n => contDiffOn_of_isOneForm (hφ n).1)
      (fun n => (hφ n).2) h timeFactor_ne_zero fun z hz => ?_
    have h2 := timeForm_eq (f := f) (2 : Fin 3) (z := z) (show 1 < z 0 by linarith)
    rw [h1 _ hz] at h2
    exact h2.trans (one_smul ℝ _)
  · have h2 := decays_late (F := Fin 4 → End3) hf h0 h1 hε (v := timeForm f) (w := timeFactor)
      fun i z hz => timeForm_eq i hz
    exact timeForm_mem hf h2.1 h2.2

/-- A pair that is constant far out on the second end. -/
theorem timeValue_mem_iff_late (h0 : ∀ t ≤ 2, f t = 0) (h1 : ∀ t ≥ 3, f t = 1) :
    timeValue f ∈ weightedValues earlyEnd lateEnd lineBundle ε ↔ ε < 0 := by
  refine ⟨fun ⟨φ, hφ, h⟩ => ?_, fun hε => ?_⟩
  · refine neg_of_tendsToIn (F := End3 × (Fin 4 → Fin 4 → End3)) (w := (generator, 0))
      (fun n => contDiffOn_valueAt (hφ n).1 (hφ n).2.1) (fun n => (hφ n).2.2.2) h
      (fun hw => generator_ne_zero (congrArg Prod.fst hw)) fun z hz => ?_
    have h2 := valueAt_timeValue (f := f) (2 : Fin 3) (z := z) (show 1 < z 0 by linarith)
    rw [h1 _ hz] at h2
    exact h2.trans (one_smul ℝ _)
  · have h2 := decays_late (F := End3 × (Fin 4 → Fin 4 → End3)) hf h0 h1 hε
      (v := valueAt (timeValue f)) (w := (generator, 0)) fun i z hz => valueAt_timeValue i hz
    exact timeValue_mem hf h2.1 h2.2

end FarTopology.Excision.LineModel

end
