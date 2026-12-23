/-
The flux of the curvature of one solution at all times, compared with vacua.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.CurvatureTails
import Canon.Lemmas.SeibergWitten.MovingPath.VacuumBound
import Canon.Lemmas.SeibergWitten.MovingPath.VacuumCurrent

/-!
# The flux of one solution at all times

Let solutions for large perturbations have a limit current. We compare the fluxes of their
curvatures through one-forms that decay exponentially in the time with those of the vacua at the
single times. At bounded times the difference is given by the current and by the motion of the
field, and for large times it is small.

At bounded times the fields and the one-forms depend on the solution through one parameter only,
which has a limit.

## Main result

* `SeibergWitten.MovingPath.IsLargeSequence.eventually_abs_integral_vacuum_le`
-/

open Filter Manifold MeasureTheory FurtherProofs.MonopoleKnot Set SeibergWitten.LargeField
open scoped ContDiff ENNReal Manifold Matrix Quaternion Real Topology

noncomputable section

namespace SeibergWitten.MovingPath

/-- A function that vanishes off a closed set is continuous if it is so at the points of the set. -/
private theorem continuous_of_eq_zero {α V : Type*} [TopologicalSpace α] [TopologicalSpace V]
    [Zero V] {K : Set α} (hK : IsClosed K) {f : α → V} (h0 : ∀ p ∉ K, f p = 0)
    (hf : ∀ p ∈ K, ContinuousAt f p) : Continuous f := by
  have h1 : Function.support f ⊆ K := fun p hp => by_contra fun h => hp (h0 p h)
  exact continuous_of_tsupport fun p hp => hf p (closure_minimal h1 hK hp)

/-- A function of a parameter and a point changes little on a compact set. -/
private theorem eventually_forall_norm_sub_le {α V : Type*} [TopologicalSpace α]
    [NormedAddCommGroup V] {K : Set α} (hK : IsCompact K) {g : ℝ × α → V} {m : ℝ}
    (hg : ∀ a ∈ K, ContinuousAt g (m, a)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 m, ∀ a ∈ K, ‖g (x, a) - g (m, a)‖ ≤ ε := by
  refine hK.eventually_forall_of_forall_eventually fun a ha => ?_
  have h1 : ContinuousAt (fun q : ℝ × α => g (m, q.2)) (m, a) :=
    (hg a ha).comp (f := fun q : ℝ × α => (m, q.2)) (by fun_prop)
  have h2 := ((hg a ha).sub h1).norm
  exact (h2.eventually_lt_const (by simpa using hε)).mono fun q hq => hq.le

/-- Integrals over intervals of time, if those over unit intervals are bounded. -/
private theorem setLIntegral_Icc_le {α : Type*} [MeasurableSpace α] {μ : Measure (ℝ × α)}
    {K : Set α} {f : ℝ × α → ℝ≥0∞} {C : ℝ≥0∞} (h : ∀ s, ∫⁻ p in Icc s (s + 1) ×ˢ K, f p ∂μ ≤ C)
    (s : ℝ) (N : ℕ) : ∫⁻ p in Icc s (s + N) ×ˢ K, f p ∂μ ≤ (N + 1) * C := by
  induction N with
  | zero =>
    refine (lintegral_mono_set (prod_mono_left (Icc_subset_Icc_right ?_))).trans
      ((h s).trans_eq (by simp))
    simp
  | succ N ih =>
    have h1 : Icc s (s + (N + 1 : ℕ)) ×ˢ K ⊆ Icc s (s + N) ×ˢ K ∪ Icc (s + N) (s + N + 1) ×ˢ K := by
      rintro ⟨t, y⟩ ⟨⟨h1, h2⟩, hy⟩
      push_cast at h2
      rcases le_total t (s + N) with h3 | h3
      · exact .inl ⟨⟨h1, h3⟩, hy⟩
      · exact .inr ⟨⟨h3, by linarith⟩, hy⟩
    refine (lintegral_mono_set h1).trans ((lintegral_union_le _ _ _).trans ((add_le_add ih
      (h _)).trans_eq ?_))
    push_cast
    ring

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- **The flux of one solution** at all times, compared with that of the vacua. -/
theorem IsLargeSequence.eventually_abs_integral_vacuum_le
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    {F : ℕ → ℝ → Y → Fin 3 → ℝ} {F₀ : ℝ → Y → Fin 3 → ℝ} {r : ℕ → ℝ}
    {z : ℕ → ℝ → MonopoleFloer.Field Y} (h : IsLargeSequence he u F F₀ r z)
    {τ : ℕ → ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
    (hτ : ∀ n, IsZeroForm he u (fun t => r n • F n t) (z n) (τ n)) {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) {T : PathForm Y →ₗ[ℝ] ℝ} (hT : TendsToCurrent e F₀ U τ T)
    (hdiv : ∀ n t y, FrameHodge.codifferential he (fun k y => F n t y k) y = 0)
    {K K' : Set Y} {D E κ c : ℝ} (hK : IsCompact K)
    (hK' : IsCompact K') (hKK' : K ⊆ interior K') (hκ : 0 < κ) (hc : 0 < c)
    (hF : ∀ n t y, derivSize e 3 (F n) t y ≤ D ∧ (y ∈ K' → c ≤ F n t y ⬝ᵥ F n t y))
    {Φ X : ℝ × ℝ → Y → Fin 3 → ℝ} (hΦ : IsSmoothFunctionFamily Φ)
    (hΦ0 : ∀ p y, FrameHodge.codifferential he (fun k y => Φ p y k) y = 0)
    (hX : IsSmoothFunctionFamily X) {m : ℕ → ℝ} {m₀ : ℝ} (hm : Tendsto m U (𝓝 m₀))
    (hFΦ : ∀ R, ∀ᶠ n in U, ∀ t ∈ Icc (-R) R, F n t = Φ (m n, t))
    (hE : ∀ᶠ n in U, ∀ s, ∫ p in Icc (s - 1) (s + 2) ×ˢ K',
      |r n * √(F n p.1 p.2 ⬝ᵥ F n p.1 p.2) - ‖(z n p.1).2 p.2‖ ^ 2|
        ∂(volume.prod (frameVolume e)) ≤ E)
    (hV : ∀ᶠ n in U, ∀ R, ∫ p in Icc (-R) R ×ˢ univ,
      (∑ k, deriv (fun s => (z n s).1 p.2 k) p.1 ^ 2 + ‖deriv (fun s => (z n s).2 p.2) p.1‖ ^ 2)
        ∂(volume.prod (frameVolume e)) ≤ E * r n)
    {A : ℕ → ℝ → Y → Fin 3 → ℝ} {σ : ℕ → ℝ → Y → Fin 3 → Fin 3 → ℝ}
    (hA : ∀ n t, IsVacuumData he u (F n t) (A n t) (σ n t))
    {W : ℕ → ℝ → Y → Fin 3 → ℝ} (hW : ∀ n, IsSmoothFunctionFamily (W n))
    (hWX : ∀ R, ∀ᶠ n in U, ∀ t ∈ Icc (-R) R, W n t = X (m n, t))
    (hWK : ∀ n t, ∀ y ∉ K, W n t y = 0) (hWD : ∀ n t y, ‖W n t y‖ ≤ D * Real.exp (-κ * |t|))
    {δ S δ' : ℝ} (hδ : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → (∀ t, χ t ∈ Icc 0 1) →
      |T (fun t y => χ t • X (m₀, t) y, 0)| ≤ δ)
    (hS : ∀ R, ∫ p in Icc (-R) R ×ˢ univ,
      ‖fun k => frameCurl he (fun k y => X (m₀, p.1) y k) k p.2‖ *
        (‖deriv (fun t => Φ (m₀, t) p.2) p.1‖ / √(Φ (m₀, p.1) p.2 ⬝ᵥ Φ (m₀, p.1) p.2))
          ∂(volume.prod (frameVolume e)) ≤ S)
    (hδ' : 4 * π * δ + 6 * S < δ') : ∀ᶠ n in U,
      |∫ t, ∫ y, W n t y ⬝ᵥ (MonopoleFloer.starCurvature he u (z n t).1 y - A n t y)
        ∂frameVolume e| ≤ δ' := by
  have := isFiniteMeasure_frameVolume he
  have hKK := hKK'.trans interior_subset
  have hF0 (n : ℕ) (t : ℝ) (y : Y) (hy : y ∈ K) : F n t y ≠ 0 := fun h0 => by
    have h1 := (hF n t y).2 (hKK hy)
    rw [h0, zero_dotProduct] at h1
    exact hc.not_ge h1
  -- the limits
  have hlim {Z : ℝ × ℝ → Y → Fin 3 → ℝ} (hZ : IsSmoothFunctionFamily Z) (t : ℝ) (y : Y) :
      Tendsto (fun n => Z (m n, t) y) U (𝓝 (Z (m₀, t) y)) :=
    ((hZ.continuous.comp (f := fun m : ℝ => ((m, t), y)) (by fun_prop)).tendsto m₀).comp hm
  obtain rfl : F₀ = fun t => Φ (m₀, t) := funext₂ fun t y => by
    refine tendsto_nhds_unique ((h.tendsto_field t y).mono_left hU) ((hlim hΦ t y).congr' ?_)
    filter_upwards [hFΦ |t|] with n hn
    rw [hn t (abs_le.1 le_rfl)]
  have hX0 (t : ℝ) (y : Y) (hy : y ∉ K) : X (m₀, t) y = 0 := by
    refine tendsto_nhds_unique (hlim hX t y) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hWX |t|] with n hn
    rw [← hn t (abs_le.1 le_rfl), hWK n t y hy]
  have hXD (t : ℝ) (y : Y) : ‖X (m₀, t) y‖ ≤ |D| := by
    refine le_of_tendsto (hlim hX t y).norm ?_
    filter_upwards [hWX |t|] with n hn
    rw [← hn t (abs_le.1 le_rfl)]
    refine (hWD n t y).trans ((mul_le_mul_of_nonneg_right (le_abs_self D)
      (Real.exp_pos _).le).trans (mul_le_of_le_one_right (abs_nonneg D) ?_))
    exact Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])
  have hΦK (t : ℝ) (y : Y) (hy : y ∈ K) : c ≤ Φ (m₀, t) y ⬝ᵥ Φ (m₀, t) y := by
    have h1 := h.tendsto_field t y
    exact ge_of_tendsto' ((continuous_fst.dotProduct continuous_snd).continuousAt.tendsto.comp
      (h1.prodMk_nhds h1)) fun n => (hF n t y).2 (hKK hy)
  obtain ⟨A₀, σ₀, hA₀, hA₀'⟩ := exists_isVacuumData (W := ℝ × ℝ) (isFrameFamily_const he)
    (LargeField.isSmoothFunctionFamily_const hdir) (fun _ => hn) hΦ hΦ0
  have hΦK' (t : ℝ) (y : Y) (hy : y ∈ K) : Φ (m₀, t) y ≠ 0 := fun h0 => by
    have h1 := hΦK t y hy
    rw [h0, zero_dotProduct] at h1
    exact hc.not_ge h1
  -- the masses
  have hB (n : ℕ) : Continuous fun p : ℝ × Y => MonopoleFloer.starCurvature he u (z n p.1).1 p.2 :=
    continuous_pi fun k => (isSmoothFunctionFamily_starCurvature (he := he)
      (a := fun t => (z n t).1) hdir (h.isFlowOn n).1.1 k).continuous
  obtain ⟨C₁, hC₁, h1⟩ := h.exists_setLIntegral_enorm_starCurvature_le hdir hn hU hK hK' hKK' hc hF
    hE hV
  obtain ⟨C₂, h2⟩ := exists_norm_le_of_isVacuumData (he := he) hdir hn hc D
  set V : ℕ → ℝ × Y → Fin 3 → ℝ := fun n p =>
    MonopoleFloer.starCurvature he u (z n p.1).1 p.2 - A n p.1 p.2
  have hVc (n : ℕ) (p : ℝ × Y) (hp : p.2 ∈ K) : ContinuousAt (V n) p :=
    (hB n).continuousAt.sub
      (continuousAt_of_isVacuumData hdir hn (h.smooth n) (hdiv n) (hA n) (hF0 n p.1 p.2 hp))
  set C := C₁ + (|C₂| + |D|) * (frameVolume e).real univ
  have hC : 0 ≤ C := by positivity
  have hmass : ∀ᶠ n in (U : Filter ℕ), ∀ s, ∫⁻ p in Icc s (s + 1) ×ˢ K, (‖V n p‖ₑ + .ofReal |D|)
      ∂(volume.prod (frameVolume e)) ≤ .ofReal C := by
    filter_upwards [h1] with n h3 s
    refine (setLIntegral_mono' (measurableSet_Icc.prod hK.measurableSet) (g := fun p =>
      ‖MonopoleFloer.starCurvature he u (z n p.1).1 p.2‖ₑ + .ofReal (|C₂| + |D|)) fun p hp =>
        ?_).trans ?_
    · have h4 := h2 _ (h.smooth n) (hdiv n) p.1 _ _ (hA n p.1) p.2 ((derivSize_mono (by norm_num) _
        _ _).trans (hF n _ _).1) ((hF n _ _).2 (hKK hp.2))
      rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ← add_assoc]
      refine add_le_add_left (enorm_sub_le.trans (add_le_add_right ?_ _)) _
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (h4.trans (le_abs_self C₂))
    · rw [lintegral_add_right _ measurable_const, setLIntegral_const, ENNReal.ofReal_add hC₁
        (by positivity), ENNReal.ofReal_mul (by positivity)]
      refine add_le_add (h3 s) (mul_le_mul_right ?_ _)
      rw [Measure.prod_prod, Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one, one_mul,
        ofReal_measureReal]
      exact measure_mono (subset_univ K)
  have hdot {Z G : ℝ × Y → Fin 3 → ℝ} (hZ : Continuous Z) (hZ0 : ∀ p, p.2 ∉ K → Z p = 0)
      (hG : ∀ p, p.2 ∈ K → ContinuousAt G p) : Continuous fun p => Z p ⬝ᵥ G p :=
    continuous_of_eq_zero (hK.isClosed.preimage continuous_snd)
      (fun p hp => by rw [hZ0 p hp, zero_dotProduct]) fun p hp =>
        ContinuousAt.comp (g := fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) => x.1 ⬝ᵥ x.2)
          (continuous_fst.dotProduct continuous_snd).continuousAt
            (hZ.continuousAt.prodMk (hG p hp))
  refine eventually_abs_integral_dotProduct_le (W := fun n p => W n p.1 p.2) (V := V) hκ hC
    hK.measurableSet hWK (fun n p => hWD n p.1 p.2)
    (fun n => (hdot (hW n).continuous (fun p => hWK n p.1 p.2) (hVc n)).aestronglyMeasurable)
    (hmass.mono fun n hn s => (lintegral_mono fun p => le_self_add).trans (hn s))
    (fun χ hχ hχc hχ1 ε hε => ?_) hδ'
  obtain ⟨R, hR⟩ := hχc.isCompact.isBounded.exists_norm_le
  have hχ0 (t : ℝ) (ht : R < |t|) : χ t = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => (hR t h).not_gt ht
  have hi {Z G : ℝ × Y → Fin 3 → ℝ} (hZ : Continuous Z) (hZ0 : ∀ p, p.2 ∉ K → Z p = 0)
      (hG : ∀ p, p.2 ∈ K → ContinuousAt G p) :
      Integrable (fun p => (χ p.1 • Z p) ⬝ᵥ G p) (volume.prod (frameVolume e)) := by
    refine (hdot (Z := fun p => χ p.1 • Z p) ((hχ.continuous.comp continuous_fst).smul hZ)
      (fun p hp => by rw [hZ0 p hp, smul_zero]) hG).integrable_of_hasCompactSupport
        (.intro ((isCompact_Icc (a := -R) (b := R)).prod hK) fun p hp => ?_)
    by_cases hy : p.2 ∈ K
    · rw [hχ0 p.1 (not_le.1 fun h => hp ⟨abs_le.1 h, hy⟩), zero_smul, zero_dotProduct]
    · rw [hZ0 p hy, smul_zero, zero_dotProduct]
  -- the limit
  have hX₀ : IsSmoothFunctionFamily fun t => X (m₀, t) :=
    hX.comp_left (contDiff_const.prodMk contDiff_id)
  have h3 := h.eventually_abs_integral_sub_vacuum_le hdir hn hτ hU hT (fun t => hΦ0 (m₀, t))
    (fun t => hA₀ (m₀, t)) (X := fun t y => χ t • X (m₀, t) y)
    ⟨(hχ.contMDiff.comp contMDiff_fst).smul hX₀, contMDiff_const, R + 1, fun t ht =>
      ⟨funext fun y => by simp [hχ0 t (by linarith)], rfl⟩⟩
    ⟨c, hc, fun t y hy => by
      rw [hX0 t y fun hK => hy.not_ge (hΦK t y hK), smul_zero]⟩ (half_pos hε)
  have h4 : ∫ p : ℝ × Y, ‖fun k => frameCurl he (fun k y => (χ p.1 • X (m₀, p.1) y) k) k p.2‖ *
      (‖deriv (fun t => Φ (m₀, t) p.2) p.1‖ / √(Φ (m₀, p.1) p.2 ⬝ᵥ Φ (m₀, p.1) p.2))
        ∂(volume.prod (frameVolume e)) ≤ S := by
    have e1 (p : ℝ × Y) : (fun k => frameCurl he (fun k y => (χ p.1 • X (m₀, p.1) y) k) k p.2) =
        χ p.1 • fun k => frameCurl he (fun k y => X (m₀, p.1) y k) k p.2 := funext fun k => by
      have e2 := frameCurl_add_mul (he := he) (hX₀.contMDiff p.1) (hX₀.contMDiff p.1) (χ p.1 - 1) k
        p.2
      have e3 (a : ℝ) : a + (χ p.1 - 1) * a = χ p.1 * a := by ring
      simpa only [e3, Pi.smul_apply, smul_eq_mul] using e2
    have e2 : Continuous fun p : ℝ × Y =>
        ‖fun k => frameCurl he (fun k y => X (m₀, p.1) y k) k p.2‖ *
          (‖deriv (fun t => Φ (m₀, t) p.2) p.1‖ / √(Φ (m₀, p.1) p.2 ⬝ᵥ Φ (m₀, p.1) p.2)) := by
      refine continuous_of_eq_zero (hK.isClosed.preimage continuous_snd) (fun p hp => ?_)
        fun p hp => ?_
      · have e3 : (fun k => frameCurl he (fun k y => X (m₀, p.1) y k) k p.2) = 0 := funext fun k =>
          frameCurl_path_eq_zero (he := he) (a := fun t => X (m₀, t))
            (hK.isClosed.preimage continuous_snd) (fun p hp => hX0 p.1 p.2 hp) hp k
        rw [e3, norm_zero, zero_mul]
      · have e3 := h.smooth_limit.continuous.dotProduct h.smooth_limit.continuous
        exact ((isFrameFamily_const he).frameCurl (he := fun _ => he)
          hX₀).continuous.norm.continuousAt.mul
            (h.smooth_limit.deriv.continuous.norm.continuousAt.div e3.sqrt.continuousAt
              (Real.sqrt_pos.2 (hc.trans_le (hΦK p.1 p.2 hp))).ne')
    refine le_trans ?_ (hS R)
    simp only [e1, norm_smul]
    rw [← integral_indicator (measurableSet_Icc.prod .univ)]
    have e3 := e2.continuousOn.integrableOn_compact (μ := volume.prod (frameVolume e))
      ((isCompact_Icc (a := -R) (b := R)).prod isCompact_univ)
    refine integral_mono_of_nonneg (.of_forall fun p => by positivity)
      (e3.integrable_indicator (measurableSet_Icc.prod .univ)) (.of_forall fun p => ?_)
    by_cases hp : |p.1| ≤ R
    · rw [indicator_of_mem (show p ∈ Icc (-R) R ×ˢ univ from ⟨abs_le.1 hp, trivial⟩)]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _)
        ((Real.norm_of_nonneg (hχ1 _).1).trans_le (hχ1 _).2)) (by positivity)
    · simp only [hχ0 p.1 (not_le.1 hp), norm_zero, zero_mul]
      exact indicator_nonneg (fun p _ => by positivity) p
  -- the difference from the limit
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * R)
  obtain ⟨η, hη⟩ : ∃ η, η = ε / (6 * ((N + 1) * C + 1)) := ⟨_, rfl⟩
  have hη0 : 0 < η := hη ▸ by positivity
  have h5 := hm.eventually (eventually_forall_norm_sub_le
    ((isCompact_Icc (a := -R) (b := R)).prod hK) (g := fun q : ℝ × ℝ × Y =>
      (X (q.1, q.2.1) q.2.2, A₀ (q.1, q.2.1) q.2.2)) (fun a ha => ?_) hη0)
  swap
  · have e1 : ContinuousAt (fun q : ℝ × ℝ × Y => ((q.1, q.2.1), q.2.2)) (m₀, a) := by fun_prop
    exact (hX.continuous.continuousAt.comp e1).prodMk
      (ContinuousAt.comp (f := fun q : ℝ × ℝ × Y => ((q.1, q.2.1), q.2.2)) (x := (m₀, a))
        (hA₀' (m₀, a.1) a.2 (hΦK' a.1 a.2 ha.2)).2.1.continuousAt e1)
  filter_upwards [h3, hmass, h5, hFΦ R, hWX R] with n h6 h7 h8 h9 h10
  have h11 := hi (hW n).continuous (fun p => hWK n p.1 p.2) (hVc n)
  have h12 := hi (G := fun p => MonopoleFloer.starCurvature he u (z n p.1).1 p.2 - A₀ (m₀, p.1) p.2)
    hX₀.continuous (fun p => hX0 p.1 p.2) fun p hp => (hB n).continuousAt.sub
      (continuousAt_of_isVacuumData hdir hn h.smooth_limit (fun t => hΦ0 (m₀, t))
        (fun t => hA₀ (m₀, t)) (hΦK' p.1 p.2 hp))
  have h13 : |∫ p : ℝ × Y, ((χ p.1 • W n p.1 p.2) ⬝ᵥ V n p - (χ p.1 • X (m₀, p.1) p.2) ⬝ᵥ
      (MonopoleFloer.starCurvature he u (z n p.1).1 p.2 - A₀ (m₀, p.1) p.2))
        ∂(volume.prod (frameVolume e))| ≤ ε / 2 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← Real.norm_eq_abs, ofReal_norm]
    refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono (g := indicator
      (Icc (-R) (-R + N) ×ˢ K) fun p => .ofReal (3 * η) * (‖V n p‖ₑ + .ofReal |D|))
        fun p => ?_).trans ?_)
    · by_cases hp : |p.1| ≤ R ∧ p.2 ∈ K
      · have e1 : p ∈ Icc (-R) (-R + N) ×ˢ K :=
          ⟨⟨(abs_le.1 hp.1).1, by linarith [(abs_le.1 hp.1).2]⟩, hp.2⟩
        have e2 := h9 p.1 (abs_le.1 hp.1)
        have e3 : Φ (m n, p.1) p.2 ≠ 0 := e2 ▸ hF0 n p.1 p.2 hp.2
        obtain ⟨x, hx⟩ := (hA₀' (m n, p.1) p.2 e3).1
        have e4 : A n p.1 p.2 = A₀ (m n, p.1) p.2 :=
          ((hA n p.1).starCurvature_eq (hF0 n p.1 p.2 hp.2) (e2 ▸ hx)).symm.trans
            ((hA₀ (m n, p.1)).starCurvature_eq e3 hx)
        obtain ⟨e5, e6⟩ := norm_prod_le_iff.1 (h8 p ⟨abs_le.1 hp.1, hp.2⟩)
        rw [Prod.fst_sub] at e5
        rw [Prod.snd_sub] at e6
        have e7 : (χ p.1 • W n p.1 p.2) ⬝ᵥ V n p - (χ p.1 • X (m₀, p.1) p.2) ⬝ᵥ
            (MonopoleFloer.starCurvature he u (z n p.1).1 p.2 - A₀ (m₀, p.1) p.2) =
              χ p.1 * ((X (m n, p.1) p.2 - X (m₀, p.1) p.2) ⬝ᵥ V n p -
                X (m₀, p.1) p.2 ⬝ᵥ (A₀ (m n, p.1) p.2 - A₀ (m₀, p.1) p.2)) := by
          simp only [V, e4, h10 p.1 (abs_le.1 hp.1), smul_dotProduct, sub_dotProduct,
            dotProduct_sub, smul_eq_mul]
          ring
        rw [indicator_of_mem e1, e7, ← ofReal_norm (V n p), ← ENNReal.ofReal_add (norm_nonneg _)
          (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) ((Real.norm_of_nonneg (hχ1 _).1).trans_le
          (hχ1 _).2)).trans ((norm_sub_le _ _).trans ((add_le_add (abs_dotProduct_le _ _)
            (abs_dotProduct_le _ _)).trans ?_))
        have e8 := mul_le_mul_of_nonneg_right e5 (norm_nonneg (V n p))
        have e9 := mul_le_mul (hXD p.1 p.2) e6 (norm_nonneg _) (abs_nonneg D)
        linarith
      · have e1 : (χ p.1 • W n p.1 p.2) ⬝ᵥ V n p - (χ p.1 • X (m₀, p.1) p.2) ⬝ᵥ
            (MonopoleFloer.starCurvature he u (z n p.1).1 p.2 - A₀ (m₀, p.1) p.2) = 0 := by
          rcases not_and_or.1 hp with h | h
          · simp [hχ0 p.1 (not_le.1 h)]
          · simp [hWK n p.1 p.2 h, hX0 p.1 p.2 h]
        rw [e1, enorm_zero]
        exact zero_le
    · rw [lintegral_indicator (measurableSet_Icc.prod hK.measurableSet),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_right (setLIntegral_Icc_le h7 (-R) N) _).trans ?_
      have e1 : (N + 1 : ℝ≥0∞) = .ofReal (N + 1) := by
        rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one]
      rw [e1, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hη, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
  rw [integral_sub h11 h12] at h13
  have h14 := mul_le_mul_of_nonneg_left (hδ χ hχ hχc hχ1) (by positivity : 0 ≤ 4 * π)
  have h15 := (abs_sub_abs_le_abs_sub _ _).trans h13
  linarith

end SeibergWitten.MovingPath
