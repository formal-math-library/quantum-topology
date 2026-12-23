/-
Readings on the moduli space along curves and half-lines of solutions.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedPhase
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ModuliSpace
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ReadingDifferential

/-!
# Readings on the moduli space

Along a curve of solutions in temporal gauge the products with forms orthogonal to the orbit have
as derivative the products with the conjugated tangent, and so has the phase with a field
orthogonal to the orbits.  So if at each point a form orthogonal to the orbit is positive on the
positive tangents, the products with it are readings which increase along the curves.  A half-line
along which some function grows reads there with the sign of the derivative of that function
along the curves, whatever the readings are.

* `FarTopology.InstantonClosed.hasDerivAt_pathReading`,
  `FarTopology.InstantonClosed.hasDerivAt_neckPhase`: the derivatives along a curve.
* `FarTopology.InstantonClosed.exists_moduliReading`: the readings of the moduli space, increasing
  along rescaled curves, with the direction of every half-line.
* `FarTopology.InstantonClosed.eventually_phase_lt`: the phase grows along a half-line.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

section Curves

variable {X : Type*} {g : X → X → ℝ} {G : X → ℝ → X}

/-- A function with positive derivative at a zero has the sign of the distance to it nearby. -/
theorem eventually_sign_of_hasDerivAt {φ : ℝ → ℝ} {q r : ℝ} (h : HasDerivAt φ q r) (hq : 0 < q)
    (h0 : φ r = 0) : ∀ᶠ s in 𝓝 r, (0 < φ s ↔ r < s) ∧ (φ s < 0 ↔ s < r) := by
  have hev := (h.isLittleO).bound (half_pos hq)
  filter_upwards [hev] with s hs
  rw [h0, sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hs
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  rcases lt_trichotomy s r with h' | rfl | h'
  · rw [abs_of_neg (sub_neg.2 h')] at h1 h2
    have : φ s < 0 := by nlinarith [mul_pos hq (sub_pos.2 h')]
    exact ⟨iff_of_false this.not_gt h'.not_gt, iff_of_true this h'⟩
  · simp [h0]
  · rw [abs_of_pos (sub_pos.2 h')] at h1 h2
    have : 0 < φ s := by nlinarith [mul_pos hq (sub_pos.2 h')]
    exact ⟨iff_of_true this h', iff_of_false this.not_gt h'.not_gt⟩

/-- **Readings increase along rescaled curves**, when they have positive derivatives along them
near their origins. -/
theorem exists_readingCurves [TopologicalSpace X] (hg : ∀ x, g x x = 0)
    (hc : ∀ x, ContinuousOn (G x) (Icc (-1) 1)) (hi : ∀ x, InjOn (G x) (Icc (-1) 1))
    (h0 : ∀ x, G x 0 = x) (hn : ∀ x ε, 0 < ε → ε ≤ 1 → G x '' Ioo (-ε) ε ∈ 𝓝 x)
    (hd : ∀ x, ∀ᶠ r in 𝓝 (0 : ℝ), ∃ q > 0, HasDerivAt (fun s => g (G x r) (G x s)) q r) :
    ∃ G' : X → ℝ → X, (∀ x, ContinuousOn (G' x) (Icc (-1) 1)) ∧
      (∀ x, InjOn (G' x) (Icc (-1) 1)) ∧ (∀ x, G' x 0 = x) ∧
      (∀ x ε, 0 < ε → ε ≤ 1 → G' x '' Ioo (-ε) ε ∈ 𝓝 x) ∧
      (∀ x, ∀ u ∈ Icc (-1 : ℝ) 1, (0 < g x (G' x u) ↔ 0 < u) ∧ (g x (G' x u) < 0 ↔ u < 0)) ∧
      ∀ x, ∀ᶠ r in 𝓝 (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < g (G' x r) (G' x (r + h)) := by
  have hη : ∀ x, ∃ η ∈ Ioc (0 : ℝ) 1, ∀ s, |s| ≤ η →
      (0 < g x (G x s) ↔ 0 < s) ∧ (g x (G x s) < 0 ↔ s < 0) := fun x => by
    obtain ⟨q, hq, hq'⟩ := (hd x).self_of_nhds
    rw [h0] at hq'
    obtain ⟨η, hη, hs⟩ := Metric.eventually_nhds_iff.1
      (eventually_sign_of_hasDerivAt hq' hq (by rw [h0, hg]))
    refine ⟨min 1 (η / 2), ⟨lt_min one_pos (half_pos hη), min_le_left _ _⟩, fun s hs' => hs ?_⟩
    rw [Real.dist_eq, sub_zero]
    linarith [hs'.trans (min_le_right _ _)]
  choose η hη hsign using hη
  have hmem : ∀ x, ∀ u ∈ Icc (-1 : ℝ) 1, η x * u ∈ Icc (-1 : ℝ) 1 := fun x u hu => by
    rw [mem_Icc, ← abs_le, abs_mul, abs_of_pos (hη x).1]
    exact mul_le_one₀ (hη x).2 (abs_nonneg _) (abs_le.2 hu)
  refine ⟨fun x u => G x (η x * u), fun x => ?_, fun x u hu v hv h => ?_, fun x => ?_,
    fun x ε hε hε1 => ?_, fun x u hu => ?_, fun x => ?_⟩
  · exact (hc x).comp (continuous_const.mul continuous_id).continuousOn (hmem x)
  · exact mul_left_cancel₀ (hη x).1.ne' (hi x (hmem x u hu) (hmem x v hv) h)
  · simp [h0]
  · refine mem_of_superset (hn x (η x * ε) (mul_pos (hη x).1 hε)
      (mul_le_one₀ (hη x).2 hε.le hε1)) ?_
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨s / η x, ⟨?_, ?_⟩, ?_⟩
    · rw [lt_div_iff₀ (hη x).1]
      linarith [hs.1]
    · rw [div_lt_iff₀ (hη x).1]
      linarith [hs.2]
    · simp only [mul_div_cancel₀ _ (hη x).1.ne']
  · have h := hsign x (η x * u) (by
      rw [abs_mul, abs_of_pos (hη x).1]
      exact mul_le_of_le_one_right (hη x).1.le (abs_le.2 hu))
    refine ⟨h.1.trans (mul_pos_iff_of_pos_left (hη x).1), h.2.trans ⟨fun h' => ?_, fun h' => ?_⟩⟩
    · exact lt_of_not_ge fun h'' => h'.not_ge (mul_nonneg (hη x).1.le h'')
    · exact mul_neg_of_pos_of_neg (hη x).1 h'
  · have htend : Tendsto (fun r => η x * r) (𝓝 0) (𝓝 0) :=
      (continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero _)
    filter_upwards [htend.eventually (hd x)] with r hr
    obtain ⟨q, hq, hq'⟩ := hr
    have hadd : Tendsto (fun h => η x * (r + h)) (𝓝[>] (0 : ℝ)) (𝓝 (η x * r)) :=
      ((continuous_const.mul (continuous_const.add continuous_id)).tendsto' 0 _
        (by simp)).mono_left nhdsWithin_le_nhds
    filter_upwards [hadd.eventually (eventually_sign_of_hasDerivAt hq' hq (hg _)),
      self_mem_nhdsWithin] with h hh hpos
    exact hh.1.2 (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hpos) (hη x).1)

/-- **The direction of a half-line.**  If along a half-line the functions `ℓ T` grow, readings
with positive derivatives along the curves move along it with the sign of the derivatives of the
functions along the curves. -/
theorem eventually_reading_of_curve [TopologicalSpace X] (hg : ∀ x, g x x = 0)
    (h0 : ∀ x, G x 0 = x) (hn : ∀ x ε, 0 < ε → ε ≤ 1 → G x '' Ioo (-ε) ε ∈ 𝓝 x)
    (hd : ∀ x, ∃ q > 0, HasDerivAt (fun s => g x (G x s)) q 0) {E : ℝ → X} {T₀ : ℝ}
    (hE : ContinuousOn E (Ici T₀)) (ℓ : ℝ → X → ℝ) (σ : ℤ)
    (hdir : ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T, ℓ T (E T) < ℓ T (E T'))
    (hℓ : ∀ᶠ T in atTop, ∃ q, HasDerivAt (fun s => ℓ T (G (E T) s)) q 0 ∧
      (σ = 1 ∧ 0 < q ∨ σ = -1 ∧ q < 0)) :
    ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T,
      σ = 1 ∧ 0 < g (E T) (E T') ∨ σ = -1 ∧ g (E T) (E T') < 0 := by
  filter_upwards [hdir, hℓ, eventually_ge_atTop T₀] with T hT ⟨q, hq, hσ⟩ hT0
  obtain ⟨p, hp, hp'⟩ := hd (E T)
  have h1 := eventually_sign_of_hasDerivAt hp' hp (by rw [h0, hg])
  have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), ℓ T (E T) < ℓ T (G (E T) s) →
      σ = 1 ∧ 0 < s ∨ σ = -1 ∧ s < 0 := by
    rcases hσ with ⟨hσ, hq0⟩ | ⟨hσ, hq0⟩
    · refine (eventually_sign_of_hasDerivAt (hq.sub_const (ℓ T (E T))) hq0
        (by simp [h0])).mono fun s hs h => .inl ⟨hσ, hs.1.1 (sub_pos.2 h)⟩
    · refine (eventually_sign_of_hasDerivAt ((hq.sub_const (ℓ T (E T))).neg) (neg_pos.2 hq0)
        (by simp [h0])).mono fun s hs h => .inr ⟨hσ, hs.2.1 ?_⟩
      simpa using h
  obtain ⟨η, hη, hs⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  have hcont : Tendsto E (𝓝[>] T) (𝓝 (E T)) :=
    (hE T hT0).tendsto.mono_left (nhdsWithin_mono T fun t ht => hT0.trans (le_of_lt ht))
  filter_upwards [hT, hcont.eventually (hn (E T) (min η 1) (lt_min hη one_pos) (min_le_right _ _))]
    with T' hlt hmem
  obtain ⟨s, hs', hGs⟩ := hmem
  have hdist : dist s 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hs'.1, hs'.2, min_le_left η 1]
  obtain ⟨k1, k2⟩ := hs hdist
  rw [← hGs] at hlt ⊢
  exact (k2 hlt).imp (And.imp_right k1.1.2) (And.imp_right k1.2.2)

end Curves

/-- **The phase grows along the half-line** when it grows along the spliced paths and the
corrections move it slowly. -/
theorem eventually_phase_lt {Z V : Type*} [TopologicalSpace Z] [NormedAddCommGroup V]
    {X : Set C(Z, V)} {E : ℝ → X} {P : ℝ → C(Z, V)} {ℓ : ℝ → C(Z, V) → ℝ} {η₀ k : ℝ}
    (hk : 0 < k) (hη₀ : 0 < η₀)
    (hmove : ∀ᶠ T in atTop, ∀ Δ ∈ Icc (-η₀) η₀, k * Δ ^ 2 ≤ Δ * (ℓ T (P (T + Δ)) - ℓ T (P T)))
    (hcorr : ∀ᶠ T in atTop, ∀ Δ ∈ Icc 0 η₀,
      |ℓ T (E (T + Δ)).1 - ℓ T (P (T + Δ)) - (ℓ T (E T).1 - ℓ T (P T))| ≤ k / 2 * Δ) :
    ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T, ℓ T (E T).1 < ℓ T (E T').1 := by
  filter_upwards [hmove, hcorr] with T hm hc
  filter_upwards [Ioo_mem_nhdsGT (show T < T + η₀ by linarith)] with T' hT'
  have hΔ : T' - T ∈ Icc 0 η₀ := ⟨by linarith [hT'.1], by linarith [hT'.2]⟩
  have hc' := (abs_le.1 (hc _ hΔ)).1
  have hm' := hm (T' - T) ⟨by linarith [hΔ.1], hΔ.2⟩
  rw [add_sub_cancel] at hc' hm'
  have h : k * (T' - T) ≤ ℓ T (P T') - ℓ T (P T) :=
    le_of_mul_le_mul_left (by linarith) (sub_pos.2 hT'.1)
  nlinarith [mul_pos hk (sub_pos.2 hT'.1)]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M}

section Derivative

variable {f : OrientedFrame o} {F : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])} {fr : ℝ → OrientedFrame o}
  {B : ℝ → ℝ → Form M} {γ u : ℝ → ℝ → M → ℍ[ℝ]} {β : ℝ → Form M} {r₀ δ Λ K L : ℝ}

/-- **The increment of the readings along a curve in temporal gauge**, uniform in the time and in
bounded forms orthogonal to the orbit. -/
theorem eventually_abs_reading_increment_le (hδ : 0 < δ) (hΛ : 0 ≤ Λ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hT : ∀ t a c x, |f.transition (fr t) x a c| ≤ Λ)
    (hF : ∀ᶠ r in 𝓝 r₀, ∀ t x i, F r (t, x) i = gaugeTransform (fr t) (u r t) (B r t) i x)
    (hu : ∀ᶠ r in 𝓝 r₀, (∀ t, IsConnection (B r t)) ∧ IsSmoothFamily (γ r) ∧
      (∀ t x, (γ r t x).re = 0) ∧ IsSmoothFamily (u r) ∧ (∀ t, u r t ∈ gaugeGroup M) ∧
      (∀ t x, HasDerivAt (fun s => u r s x) (-γ r t x * u r t x) t) ∧
      (∀ x, Tendsto (fun t => u r t x) atBot (𝓝 1)) ∧
      ∀ a x, Tendsto (fun t => f.deriv a (u r t) x) atBot (𝓝 0))
    (hγ : ∀ t x, ‖γ r₀ t x‖ ≤ K * Real.exp (-δ * |t|) ∧
      ∀ a, ‖f.deriv a (γ r₀ t) x‖ ≤ K * Real.exp (-δ * |t|))
    (hlip : ∀ᶠ r in 𝓝 r₀, ∀ t x,
      ‖γ r t x - γ r₀ t x‖ ≤ L * |r - r₀| * Real.exp (-δ * |t|) ∧
      ∀ a, ‖f.deriv a (γ r t) x - f.deriv a (γ r₀ t) x‖ ≤ L * |r - r₀| * Real.exp (-δ * |t|) ∧
        ‖B r t a x - B r₀ t a x‖ ≤ L * |r - r₀|)
    (hβc : ∀ t a, Continuous (β t a))
    (hβ : ∀ ε > 0, ∀ᶠ r in 𝓝 r₀, ∀ t a x,
      ‖B r t a x - B r₀ t a x - (r - r₀) • β t a x‖ ≤ ε * |r - r₀|) {Ha ε : ℝ} (hHa : 0 ≤ Ha)
    (hε : 0 < ε) :
    ∀ᶠ r in 𝓝 r₀, ∀ t (h : Form M), IsConnection h →
      (∀ a x, ‖pathForm (F r₀) t a x‖ ≤ Ha ∧ ‖h a x‖ ≤ Ha) →
      (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
        l2Inner f (fun a x => covDeriv (fr t) (pathForm (F r₀) t) ψ a x) h = 0) →
      |l2Inner f (pathForm (F r) t) h - l2Inner f (pathForm (F r₀) t) h -
        (r - r₀) * l2Inner f (fun a x => star (u r₀ t x) * β t a x * u r₀ t x) h| ≤
          ε * |r - r₀| := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume f.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume f.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  obtain ⟨C, ρ₀, hρ₀, hread⟩ :=
    exists_abs_reading_transform_sub_le (M := M) (o := o) (e := f) hδ hΛ hHa hK
  set m := (Manifold.frameVolume f.toFun).real univ
  set ε₁ := ε / (2 * (3 * Ha * m + 1)) with hε₁
  have hm : 0 ≤ m := measureReal_nonneg
  have h0 : Tendsto (fun r => |r - r₀|) (𝓝 r₀) (𝓝 0) :=
    (continuous_id.sub continuous_const).abs.tendsto' r₀ 0 (by simp)
  have hsmall : ∀ᶠ r in 𝓝 r₀, L * |r - r₀| ≤ ρ₀ ∧ |C| * L ^ 2 * |r - r₀| ≤ ε / 2 :=
    ((h0.const_mul L).eventually (eventually_le_nhds (by simpa using hρ₀))).and
      ((h0.const_mul (|C| * L ^ 2)).eventually (eventually_le_nhds (by simpa using half_pos hε)))
  obtain ⟨hB₀, hγ₀, hre₀, hu₀, hg₀, hud₀, h1₀, hd₀⟩ := hu.self_of_nhds
  have hF₀ := hF.self_of_nhds
  filter_upwards [hF, hu, hlip, hβ ε₁ (by positivity), hsmall]
    with r hFr ⟨hBr, hγr, hrer, hur, hgr, hudr, h1r, hdr⟩ hl hb ⟨hs₁, hs₂⟩ t h hh hbd horth
  have hp : ∀ {r'}, (∀ t x i, F r' (t, x) i = gaugeTransform (fr t) (u r' t) (B r' t) i x) →
      pathForm (F r') t = gaugeTransform (fr t) (u r' t) (B r' t) := fun h =>
    funext fun i => funext fun x => h t x i
  rw [hp hF₀] at hbd horth
  set z : Form M := B r t - B r₀ t
  have hz : IsConnection z := fun a => ⟨(hBr t a).1.sub (hB₀ t a).1, fun x => by
    simp [z, (hBr t a).2 x, (hB₀ t a).2 x]⟩
  have key := hread (fr t) (B r₀ t) z h (γ r₀) (γ r) (u r₀) (u r) t (L * |r - r₀|) (hB₀ t) hz hh
    hbd (fun a c x => hT t a c x) horth hγ₀ hγr hu₀ hur hre₀ hrer hg₀ hgr hud₀ hudr h1₀ h1r hd₀
    hdr (fun s x => (hγ s x).1) (fun a s x => (hγ s x).2 a) (by positivity) hs₁
    (fun a x => ((hl t x).2 a).2) (fun s x => (hl s x).1) fun a s x => ((hl s x).2 a).1
  rw [show B r₀ t + z = B r t by simp [z], ← hp hF₀, ← hp hFr] at key
  have hint : ∀ {v : Form M}, (∀ a, Continuous (v a)) →
      Integrable (fun x => ∑ a, inner ℝ (v a x) (h a x)) (Manifold.frameVolume f.toFun) :=
    fun {v} hv => (continuous_finsetSum _ fun a _ => (hv a).inner (hh a).1.continuous
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hus : Continuous (u r₀ t) := (hg₀ t).1.continuous
  have hconj : ∀ {v : Form M}, (∀ a, Continuous (v a)) → ∀ a,
      Continuous fun x => star (u r₀ t x) * v a x * u r₀ t x := fun hv a =>
    ((continuous_star.comp hus).mul (hv a)).mul hus
  have hlin : l2Inner f (fun a x => star (u r₀ t x) * z a x * u r₀ t x) h -
      (r - r₀) * l2Inner f (fun a x => star (u r₀ t x) * β t a x * u r₀ t x) h =
      l2Inner f (fun a x => star (u r₀ t x) * (z a x - (r - r₀) • β t a x) * u r₀ t x) h := by
    simp only [l2Inner]
    rw [← integral_const_mul, ← integral_sub (hint (hconj fun a => (hz a).1.continuous))
      ((hint (hconj fun a => hβc t a)).const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, mul_sub, sub_mul, mul_smul_comm,
      smul_mul_assoc, inner_sub_left, inner_smul_left, conj_trivial]
  have hn : ∀ x, ‖u r₀ t x‖ = 1 := (hg₀ t).2
  have herr := abs_l2Inner_le (e := f) (f := fun a x => star (u r₀ t x) *
      (z a x - (r - r₀) • β t a x) * u r₀ t x) (g := h) (mul_nonneg
    (show 0 ≤ ε₁ by positivity) (abs_nonneg (r - r₀)))
    (fun a x => by simpa [hn, z] using hb t a x) fun a x => (hbd a x).2
  rw [← hlin] at herr
  rw [l2Inner_pathForm_sub _ _ _ fun i => (hh i).1.continuous]
  have hε' : ε₁ * (3 * Ha * m) ≤ ε / 2 := by
    rw [hε₁, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [mul_nonneg hε.le (mul_nonneg hHa hm)]
  have h1 : |C| * L ^ 2 * |r - r₀| * |r - r₀| ≤ ε / 2 * |r - r₀| :=
    mul_le_mul_of_nonneg_right hs₂ (abs_nonneg _)
  have h2 : 3 * (ε₁ * |r - r₀|) * Ha * m ≤ ε / 2 * |r - r₀| := by
    rw [show 3 * (ε₁ * |r - r₀|) * Ha * m = ε₁ * (3 * Ha * m) * |r - r₀| by ring]
    exact mul_le_mul_of_nonneg_right hε' (abs_nonneg _)
  have h3 : C * (L * |r - r₀|) ^ 2 ≤ |C| * L ^ 2 * |r - r₀| * |r - r₀| := by
    rw [mul_pow, sq |r - r₀|, ← mul_assoc, ← mul_assoc]
    gcongr
    exact le_abs_self C
  refine (abs_sub_le _ (l2Inner f (fun a x => star (u r₀ t x) * z a x * u r₀ t x) h) _).trans ?_
  refine (add_le_add (key.trans (h3.trans h1)) (herr.trans h2)).trans_eq ?_
  ring

/-- **The derivative of a reading along a curve in temporal gauge.** -/
theorem hasDerivAt_pathReading (hδ : 0 < δ) (hΛ : 0 ≤ Λ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hT : ∀ t a c x, |f.transition (fr t) x a c| ≤ Λ)
    (hF : ∀ᶠ r in 𝓝 r₀, ∀ t x i, F r (t, x) i = gaugeTransform (fr t) (u r t) (B r t) i x)
    (hu : ∀ᶠ r in 𝓝 r₀, (∀ t, IsConnection (B r t)) ∧ IsSmoothFamily (γ r) ∧
      (∀ t x, (γ r t x).re = 0) ∧ IsSmoothFamily (u r) ∧ (∀ t, u r t ∈ gaugeGroup M) ∧
      (∀ t x, HasDerivAt (fun s => u r s x) (-γ r t x * u r t x) t) ∧
      (∀ x, Tendsto (fun t => u r t x) atBot (𝓝 1)) ∧
      ∀ a x, Tendsto (fun t => f.deriv a (u r t) x) atBot (𝓝 0))
    (hγ : ∀ t x, ‖γ r₀ t x‖ ≤ K * Real.exp (-δ * |t|) ∧
      ∀ a, ‖f.deriv a (γ r₀ t) x‖ ≤ K * Real.exp (-δ * |t|))
    (hlip : ∀ᶠ r in 𝓝 r₀, ∀ t x,
      ‖γ r t x - γ r₀ t x‖ ≤ L * |r - r₀| * Real.exp (-δ * |t|) ∧
      ∀ a, ‖f.deriv a (γ r t) x - f.deriv a (γ r₀ t) x‖ ≤ L * |r - r₀| * Real.exp (-δ * |t|) ∧
        ‖B r t a x - B r₀ t a x‖ ≤ L * |r - r₀|)
    (hβc : ∀ t a, Continuous (β t a))
    (hβ : ∀ ε > 0, ∀ᶠ r in 𝓝 r₀, ∀ t a x,
      ‖B r t a x - B r₀ t a x - (r - r₀) • β t a x‖ ≤ ε * |r - r₀|)
    (t : ℝ) {h : Form M} (hh : IsConnection h)
    (horth : ∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
      l2Inner f (fun a x => covDeriv (fr t) (pathForm (F r₀) t) ψ a x) h = 0) :
    HasDerivAt (fun r => l2Inner f (pathForm (F r) t) h)
      (l2Inner f (fun a x => star (u r₀ t x) * β t a x * u r₀ t x) h) r₀ := by
  choose C hC using fun a : Fin 3 => (isCompact_univ (X := M)).exists_bound_of_continuousOn
    ((continuous_apply a).comp ((F r₀).continuous.comp (Continuous.prodMk_right t))).continuousOn
  choose C' hC' using fun a : Fin 3 =>
    (isCompact_univ (X := M)).exists_bound_of_continuousOn (hh a).1.continuous.continuousOn
  set Ha := ∑ a, (|C a| + |C' a|)
  have hb : ∀ a x, ‖pathForm (F r₀) t a x‖ ≤ Ha ∧ ‖h a x‖ ≤ Ha := fun a x => by
    have hle : |C a| + |C' a| ≤ Ha := Finset.single_le_sum (f := fun a => |C a| + |C' a|)
      (fun a _ => by positivity) (Finset.mem_univ a)
    exact ⟨((hC a x (mem_univ x)).trans (le_abs_self _)).trans (by linarith [abs_nonneg (C' a)]),
      ((hC' a x (mem_univ x)).trans (le_abs_self _)).trans (by linarith [abs_nonneg (C a)])⟩
  refine hasDerivAt_iff_isLittleO.2 (Asymptotics.isLittleO_iff.2 fun ε hε => ?_)
  filter_upwards [eventually_abs_reading_increment_le hδ hΛ hK hL hT hF hu hγ hlip hβc hβ
    (show 0 ≤ Ha by positivity) hε] with r hr
  simpa [Real.norm_eq_abs] using hr t h hh hb horth

/-- **The derivative of the phase along a curve in temporal gauge**, for a field orthogonal to
the orbit. -/
theorem hasDerivAt_neckPhase (hδ : 0 < δ) (hΛ : 0 ≤ Λ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hT : ∀ t a c x, |f.transition (fr t) x a c| ≤ Λ)
    (hF : ∀ᶠ r in 𝓝 r₀, ∀ t x i, F r (t, x) i = gaugeTransform (fr t) (u r t) (B r t) i x)
    (hu : ∀ᶠ r in 𝓝 r₀, (∀ t, IsConnection (B r t)) ∧ IsSmoothFamily (γ r) ∧
      (∀ t x, (γ r t x).re = 0) ∧ IsSmoothFamily (u r) ∧ (∀ t, u r t ∈ gaugeGroup M) ∧
      (∀ t x, HasDerivAt (fun s => u r s x) (-γ r t x * u r t x) t) ∧
      (∀ x, Tendsto (fun t => u r t x) atBot (𝓝 1)) ∧
      ∀ a x, Tendsto (fun t => f.deriv a (u r t) x) atBot (𝓝 0))
    (hγ : ∀ t x, ‖γ r₀ t x‖ ≤ K * Real.exp (-δ * |t|) ∧
      ∀ a, ‖f.deriv a (γ r₀ t) x‖ ≤ K * Real.exp (-δ * |t|))
    (hlip : ∀ᶠ r in 𝓝 r₀, ∀ t x,
      ‖γ r t x - γ r₀ t x‖ ≤ L * |r - r₀| * Real.exp (-δ * |t|) ∧
      ∀ a, ‖f.deriv a (γ r t) x - f.deriv a (γ r₀ t) x‖ ≤ L * |r - r₀| * Real.exp (-δ * |t|) ∧
        ‖B r t a x - B r₀ t a x‖ ≤ L * |r - r₀|)
    (hβc : ∀ t a, Continuous (β t a)) (hβs : ∀ a, Continuous fun p : ℝ × M => β p.1 a p.2)
    (hβ : ∀ ε > 0, ∀ᶠ r in 𝓝 r₀, ∀ t a x,
      ‖B r t a x - B r₀ t a x - (r - r₀) • β t a x‖ ≤ ε * |r - r₀|)
    {ρ : ℝ → ℝ} {κ R : ℝ} {V : ℝ → ℝ → Form M} (T : ℝ) (hρ : Continuous ρ)
    (hρs : ∀ s, R < |s| → ρ s = 0) (hV : ∀ a, Continuous fun p : ℝ × M => V T p.1 a p.2)
    (horth : ∀ s, |s| ≤ R → IsConnection (V T (κ * T + s)) ∧
      ∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ → l2Inner f (fun a x =>
        covDeriv (fr (κ * T + s)) (pathForm (F r₀) (κ * T + s)) ψ a x) (V T (κ * T + s)) = 0) :
    HasDerivAt (fun r => neckPhase f ρ κ V T (F r))
      (-κ * ∫ s, ρ s * l2Inner f (fun a x => star (u r₀ (κ * T + s) x) * β (κ * T + s) a x *
        u r₀ (κ * T + s) x) (V T (κ * T + s))) r₀ := by
  have hc := (isCompact_Icc (a := κ * T - R) (b := κ * T + R)).prod (isCompact_univ (X := M))
  choose C hC using fun a : Fin 3 =>
    hc.exists_bound_of_continuousOn (continuous_pathForm_apply (F r₀) a).continuousOn
  choose C' hC' using fun a : Fin 3 => hc.exists_bound_of_continuousOn (hV a).continuousOn
  set Ha := ∑ a, (|C a| + |C' a|)
  have hb : ∀ s, |s| ≤ R → ∀ a x, ‖pathForm (F r₀) (κ * T + s) a x‖ ≤ Ha ∧
      ‖V T (κ * T + s) a x‖ ≤ Ha := fun s hs a x => by
    have hle : |C a| + |C' a| ≤ Ha := Finset.single_le_sum (f := fun a => |C a| + |C' a|)
      (fun a _ => by positivity) (Finset.mem_univ a)
    have hmem : ((κ * T + s, x) : ℝ × M) ∈ Icc (κ * T - R) (κ * T + R) ×ˢ univ :=
      ⟨⟨by linarith [(abs_le.1 hs).1], by linarith [(abs_le.1 hs).2]⟩, mem_univ x⟩
    exact ⟨((hC a _ hmem).trans (le_abs_self _)).trans (by linarith [abs_nonneg (C' a)]),
      ((hC' a _ hmem).trans (le_abs_self _)).trans (by linarith [abs_nonneg (C a)])⟩
  obtain ⟨-, -, -, hu₀, -⟩ := hu.self_of_nhds
  have hu₀' : Continuous fun p : ℝ × M => u r₀ p.1 p.2 := hu₀.continuous
  have hDc : ∀ a, Continuous fun p : ℝ × M =>
      star (u r₀ p.1 p.2) * β p.1 a p.2 * u r₀ p.1 p.2 := fun a =>
    ((continuous_star.comp hu₀').mul (hβs a)).mul hu₀'
  set D := fun s => l2Inner f (fun a x => star (u r₀ (κ * T + s) x) * β (κ * T + s) a x *
    u r₀ (κ * T + s) x) (V T (κ * T + s))
  have hDi : Integrable fun s => ρ s * D s :=
    (hρ.mul ((continuous_l2Inner_family (u := fun t a x => star (u r₀ t x) * β t a x * u r₀ t x)
      hDc hV).comp (continuous_const.add continuous_id))).integrable_of_hasCompactSupport
        (HasCompactSupport.intro isCompact_Icc (K := Icc (-R) R) fun s hs => by
          simp [hρs s (lt_of_not_ge fun h => hs (abs_le.1 h))])
  have hint : Integrable fun s => |ρ s| :=
    (hρ.integrable_of_hasCompactSupport (HasCompactSupport.intro isCompact_Icc (K := Icc (-R) R)
      fun s hs => hρs s (lt_of_not_ge fun h => hs (abs_le.1 h)))).abs
  set I := ∫ s, |ρ s|
  have hI : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  refine hasDerivAt_iff_isLittleO.2 (Asymptotics.isLittleO_iff.2 fun ε hε => ?_)
  filter_upwards [eventually_abs_reading_increment_le hδ hΛ hK hL hT hF hu hγ hlip hβc hβ
    (show 0 ≤ Ha by positivity) (show 0 < ε / (|κ| * I + 1) by positivity)] with r hr
  have hi := fun r' => integrable_neckPhase (f := f) (κ := κ) hρ hρs hV (F r')
  have e1 : neckPhase f ρ κ V T (F r) - neckPhase f ρ κ V T (F r₀) -
      (r - r₀) • (-κ * ∫ s, ρ s * D s) = -κ * ∫ s, ρ s *
        (l2Inner f (pathForm (F r) (κ * T + s)) (V T (κ * T + s)) -
          l2Inner f (pathForm (F r₀) (κ * T + s)) (V T (κ * T + s)) - (r - r₀) * D s) := by
    simp only [neckPhase, mul_sub, smul_eq_mul, mul_left_comm (ρ _) (r - r₀)]
    rw [integral_sub (f := fun s => ρ s * l2Inner f (pathForm (F r) (κ * T + s)) (V T (κ * T + s)) -
        ρ s * l2Inner f (pathForm (F r₀) (κ * T + s)) (V T (κ * T + s)))
      ((hi r).sub (hi r₀)) (hDi.const_mul _), integral_sub (hi r) (hi r₀),
      integral_const_mul]
    ring
  rw [e1, Real.norm_eq_abs, abs_mul, abs_neg, Real.norm_eq_abs]
  have hint' := norm_integral_le_of_norm_le
    (hint.mul_const (ε / (|κ| * I + 1) * |r - r₀|)) (f := fun s => ρ s *
      (l2Inner f (pathForm (F r) (κ * T + s)) (V T (κ * T + s)) -
        l2Inner f (pathForm (F r₀) (κ * T + s)) (V T (κ * T + s)) - (r - r₀) * D s))
    (ae_of_all _ fun s => ?_)
  · rw [integral_mul_const, Real.norm_eq_abs] at hint'
    refine (mul_le_mul_of_nonneg_left hint' (abs_nonneg κ)).trans ?_
    rw [← mul_assoc, ← mul_assoc, mul_div_assoc']
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_or_gt |s| R with hs | hs
    · exact mul_le_mul_of_nonneg_left (hr _ _ (horth s hs).1 (hb s hs) (horth s hs).2)
        (abs_nonneg _)
    · simp [hρs s hs]

end Derivative

variable {e e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element}

omit [CompactSpace M] in
/-- **The readings of the moduli space.**  For curves in it whose tangents are positive, with the
products with forms orthogonal to the orbits as derivatives, and for forms orthogonal to the orbits
that are positive on the positive vectors of each point, rescaled curves and readings satisfy the
curve clauses of `continuationMap_comm_of_curves`, and every half-line along which a function
grows reads with the sign of the derivative of that function along the curves. -/
theorem exists_moduliReading {H : Homotopy P π P' π'} {d : OrientationData P π}
    {d' : OrientationData P' π'} {a : IrreducibleCriticalClass P π}
    {c : IrreducibleCriticalClass P' π'} (pos : moduliSpace H d d' a c → PairPath M → Prop)
    (G : moduliSpace H d d' a c → ℝ → moduliSpace H d d' a c)
    (hc : ∀ x, ContinuousOn (G x) (Icc (-1) 1)) (hi : ∀ x, InjOn (G x) (Icc (-1) 1))
    (h0 : ∀ x, G x 0 = x) (hn : ∀ x ε, 0 < ε → ε ≤ 1 → G x '' Ioo (-ε) ε ∈ 𝓝 x)
    (hform : ∀ x : moduliSpace H d d' a c, ∃ (t : ℝ) (h : Form M), IsConnection h ∧
      (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
        l2Inner e (fun i y => covDeriv (H.frame t) (pathForm x.1 t) ψ i y) h = 0) ∧
      ∀ k, pos x k → 0 < l2Inner e (k t).2 h)
    (hcurve : ∀ x, ∀ᶠ r in 𝓝 (0 : ℝ), ∃ k, pos (G x r) k ∧ ∀ (t : ℝ) (h : Form M),
      IsConnection h → (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
        l2Inner e (fun i y => covDeriv (H.frame t) (pathForm (G x r).1 t) ψ i y) h = 0) →
      HasDerivAt (fun s => l2Inner e (pathForm (G x s).1 t) h) (l2Inner e (k t).2 h) r) :
    ∃ (G' : moduliSpace H d d' a c → ℝ → moduliSpace H d d' a c)
      (g : moduliSpace H d d' a c → moduliSpace H d d' a c → ℝ),
      (∀ x, ContinuousOn (G' x) (Icc (-1) 1)) ∧ (∀ x, InjOn (G' x) (Icc (-1) 1)) ∧
      (∀ x, G' x 0 = x) ∧ (∀ x ε, 0 < ε → ε ≤ 1 → G' x '' Ioo (-ε) ε ∈ 𝓝 x) ∧
      (∀ x, ∀ u ∈ Icc (-1 : ℝ) 1, (0 < g x (G' x u) ↔ 0 < u) ∧ (g x (G' x u) < 0 ↔ u < 0)) ∧
      (∀ x, ∀ᶠ r in 𝓝 (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < g (G' x r) (G' x (r + h))) ∧
      ∀ (E : ℝ → moduliSpace H d d' a c) (T₀ : ℝ) (ℓ : ℝ → moduliSpace H d d' a c → ℝ) (σ : ℤ),
        ContinuousOn E (Ici T₀) → (∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T, ℓ T (E T) < ℓ T (E T')) →
        (∀ᶠ T in atTop, ∃ q, HasDerivAt (fun s => ℓ T (G (E T) s)) q 0 ∧
          (σ = 1 ∧ 0 < q ∨ σ = -1 ∧ q < 0)) →
        ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T,
          σ = 1 ∧ 0 < g (E T) (E T') ∨ σ = -1 ∧ g (E T) (E T') < 0 := by
  choose τ h hh horth hpos using hform
  set g : moduliSpace H d d' a c → moduliSpace H d d' a c → ℝ := fun x y =>
    l2Inner e (pathForm y.1 (τ x)) (h x) - l2Inner e (pathForm x.1 (τ x)) (h x)
  have hg : ∀ x, g x x = 0 := fun x => sub_self _
  have hd : ∀ x, ∀ᶠ r in 𝓝 (0 : ℝ), ∃ q > 0, HasDerivAt (fun s => g (G x r) (G x s)) q r :=
    fun x => (hcurve x).mono fun r ⟨k, hk, hkd⟩ =>
      ⟨_, hpos (G x r) k hk, (hkd (τ (G x r)) _ (hh _) (horth _)).sub_const _⟩
  obtain ⟨G', h1, h2, h3, h4, h5, h6⟩ := exists_readingCurves hg hc hi h0 hn hd
  refine ⟨G', g, h1, h2, h3, h4, h5, h6, fun E T₀ ℓ σ hE hdir hℓ =>
    eventually_reading_of_curve hg h0 hn (fun x => ?_) hE ℓ σ hdir hℓ⟩
  obtain ⟨q, hq, hq'⟩ := (hd x).self_of_nhds
  rw [h0] at hq'
  exact ⟨q, hq, hq'⟩

end FarTopology.InstantonClosed

end
