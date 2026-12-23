/-
An estimate for decoupled equations along a trajectory in the boundary.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.ScalarRange
import Canon.Lemmas.MonopoleFloer.Decoupling.Variations
import Canon.Lemmas.MonopoleFloer.Signs.RadialPart

/-!
# Estimates for the decoupled equations

Let `L` be the linearised equation along a trajectory in the boundary of the blow-up between
boundary stable points, and `P` the terms which decouple it.  We consider the variations which `L`
carries to paths of the kind of the values of `P`.  On these variations `P` is bounded by `L + z P`
for `z` in `[0, 1]`, and `L` reaches all such paths up to small errors.

## Main results

* `MonopoleFloer.exists_planeVariation_le`: the estimate.
* `MonopoleFloer.exists_integral_sub_planeVariation_le`: the image of the equation.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter Manifold MeasureTheory
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open FurtherProofs.MonopoleKnot
open FurtherProofs.PropertyP (frameDeriv_cylinderFrame_zero norm_sq_eq_integral)
open SeibergWitten (direction spinorSMul)

noncomputable section

namespace MonopoleFloer

/-- The sum of the estimates for the functions. -/
private theorem add_le_mul_add {K K' w X S R I N A₁ A₂ A₃ : ℝ} (hK : 0 ≤ K') (hw : 0 ≤ w)
    (hS : 0 ≤ S) (h1 : 0 ≤ A₁) (h2 : 0 ≤ A₂) (h3 : 0 ≤ A₃) (h4 : X + S ≤ K * (A₁ + A₂))
    (h5 : R ≤ K' * I) (h6 : I ≤ 2 * A₃ + 8 * w * N) (h7 : N ≤ X) :
    X + S + R ≤ ((1 + K' * (8 * w)) * |K| + 2 * K') * (A₁ + (A₂ + A₃)) := by
  have h8 : X + S ≤ |K| * (A₁ + (A₂ + A₃)) := h4.trans
    (mul_le_mul (le_abs_self K) (by linarith) (by positivity) (abs_nonneg K))
  have h9 := mul_le_mul_of_nonneg_left (h7.trans (by linarith : X ≤ |K| * (A₁ + (A₂ + A₃))))
    (by positivity : 0 ≤ 8 * w)
  have h10 := h5.trans (mul_le_mul_of_nonneg_left
    (by linarith : I ≤ 2 * (A₁ + (A₂ + A₃)) + 8 * w * (|K| * (A₁ + (A₂ + A₃)))) hK)
  linarith

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ)
  (hr0 : ∀ t, (γ t).radius = 0) {c c' : BlownUp Y} (hc : IsNondegenerate he u q c)
  (hc' : IsNondegenerate he u q c') (h₀ : TendsToPoint e atBot γ c) (h₁ : TendsToPoint e atTop γ c')

include hu hu0 hq hγ hr0 hc hc' h₀ h₁

/-- The coefficients of the terms are bounded. -/
private theorem exists_abs_phaseSpeed_le : ∃ C, ∀ x, (0 ≤ density γ x ∧ density γ x ≤ C ∧
    |frameDeriv (cylinderFrame e) 0 (density γ) x| ≤ C) ∧ |phaseSpeed he u γ x| ≤ C := by
  obtain ⟨C, hC⟩ := hγ.exists_norm_spinor_le
  obtain ⟨B, hB⟩ := exists_norm_velocity_le hu hu0 hq hγ hc hc' h₀ h₁
  have hv (t : ℝ) (y : Y) : ‖(tangentTimeDeriv (coordinates γ) t).2.2 y‖ ≤ B := by
    have h1 : (tangentTimeDeriv (coordinates γ) t).2.1 = 0 := by
      simp [tangentTimeDeriv, coordinates, hr0]
    have h2 := hB t y
    simp only [velocity, h1, zero_smul, add_zero] at h2
    exact (le_add_of_nonneg_left (by positivity)).trans h2
  have hC0 (t : ℝ) (y : Y) : 0 ≤ C := (norm_nonneg _).trans (hC t y)
  have hB0 (t : ℝ) (y : Y) : 0 ≤ B := (norm_nonneg _).trans (hv t y)
  have hCB (t : ℝ) (y : Y) : 0 ≤ C * B := mul_nonneg (hC0 t y) (hB0 t y)
  refine ⟨C ^ 2 + 2 * (C * B), fun ⟨t, y⟩ => ⟨⟨sq_nonneg _, ?_, ?_⟩, ?_⟩⟩
  · exact (pow_le_pow_left₀ (norm_nonneg _) (hC t y) 2).trans (by linarith [hCB t y])
  · have h1 : HasDerivAt (fun t => (γ t).spinor y) ((tangentTimeDeriv (coordinates γ) t).2.2 y) t :=
      ((contDiff_of_isSmoothFamily hγ.1.1 y).2.differentiable (by simp) t).hasDerivAt
    rw [frameDeriv_cylinderFrame_zero ((contMDiff_density hγ.1).mdifferentiable (by simp) (t, y))]
    have h2 := (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hC t y) (hv t y) (norm_nonneg _) (hC0 t y))
    refine (congrArg abs h1.norm_sq.deriv).trans_le ?_
    rw [abs_mul, abs_two]
    linarith [sq_nonneg C]
  · have h1 := (abs_real_inner_le_norm _ _).trans (mul_le_mul (hv t y)
      ((SeibergWitten.norm_spinorSMul (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y))
        Complex.norm_I _).trans_le (hC t y)) (norm_nonneg _) (hB0 t y))
    exact h1.trans (by linarith [sq_nonneg C, hCB t y])

/-- The rates are bounded, and positive at the ends. -/
private theorem exists_le_rate (hx : 0 < rate he u q c) (hy : 0 < rate he u q c') :
    ∃ m > 0, ∃ M T, ∀ t, |rate he u q (γ t)| ≤ M ∧ (T ≤ |t| → m ≤ rate he u q (γ t)) := by
  have hr (l : Filter ℝ) [l.NeBot] [l.IsCountablyGenerated] {c : BlownUp Y}
      (hc : IsNondegenerate he u q c) (h : TendsToPoint e l γ c) :
      Tendsto (fun t => rate he u q (γ t)) l (𝓝 (rate he u q c)) :=
    tendsto_rate hu hu0 hq (fun t => (hγ.2.1 t).1) (fun t => (hr0 t).ge) hc.1.1.1
      (tendsto_nhds_unique h.2.1 (by simp [hr0])) h
  obtain ⟨T₀, h2⟩ := eventually_atBot.1 ((hr atBot hc h₀).eventually
    (Ioo_mem_nhds (half_lt_self hx) (lt_two_mul_self hx)))
  obtain ⟨T₁, h3⟩ := eventually_atTop.1 ((hr atTop hc' h₁).eventually
    (Ioo_mem_nhds (half_lt_self hy) (lt_two_mul_self hy)))
  set T := max |T₀| |T₁|
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
    (contDiff_rate hu hu0 hq hγ.1).continuous.continuousOn
  refine ⟨min (rate he u q c / 2) (rate he u q c' / 2), by positivity,
    max |M| (max (2 * rate he u q c) (2 * rate he u q c')), T, fun t => ?_⟩
  have h4 (h : T ≤ |t|) : rate he u q (γ t) ∈ Ioo (rate he u q c / 2) (2 * rate he u q c) ∨
      rate he u q (γ t) ∈ Ioo (rate he u q c' / 2) (2 * rate he u q c') := by
    rcases le_abs'.1 h with h | h
    · exact .inl (h2 t (h.trans (by linarith [neg_abs_le T₀, le_max_left |T₀| |T₁|])))
    · exact .inr (h3 t (le_trans (by linarith [le_abs_self T₁, le_max_right |T₀| |T₁|]) h))
  refine ⟨?_, fun h => ?_⟩
  · rcases le_total T |t| with h | h
    · rcases h4 h with h | h
      · rw [abs_of_pos ((half_pos hx).trans h.1)]
        exact h.2.le.trans ((le_max_left _ _).trans (le_max_right _ _))
      · rw [abs_of_pos ((half_pos hy).trans h.1)]
        exact h.2.le.trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact (hM t (abs_le.1 h)).trans ((le_abs_self M).trans (le_max_left _ _))
  · rcases h4 h with h | h
    · exact (min_le_left _ _).trans h.1.le
    · exact (min_le_right _ _).trans h.1.le

omit [T2Space Y] [ConnectedSpace Y] hu hu0 hq hγ hr0 hc hc' h₀ h₁ in
variable (he) in
include he in
/-- The means of a function over the slices. -/
private theorem sliceMean_sq_le {p F : ℝ × Y → ℝ} (hp : Continuous p) (hF : Continuous F) {C : ℝ}
    (hC : ∀ x, |p x| ≤ C) (t : ℝ) :
    sliceMean e p F t ^ 2 ≤ (frameVolume e).real univ * C ^ 2 * sliceMean e F F t := by
  have : IsFiniteMeasure (frameVolume e) := SeibergWitten.isFiniteMeasure_frameVolume he
  have k1 : Continuous fun y => p (t, y) * F (t, y) :=
    (hp.mul hF).comp (Continuous.prodMk_right t)
  have k2 : Continuous fun y => F (t, y) * F (t, y) :=
    (hF.mul hF).comp (Continuous.prodMk_right t)
  have i1 := integrable_frameVolume he k1
  have i2 : Integrable (fun y => (p (t, y) * F (t, y)) ^ 2) (frameVolume e) :=
    integrable_frameVolume he (k1.pow 2)
  have h1 := DiracSystem.sq_integral_mul_le (ν := frameVolume e) (h := fun _ => 1)
    (f := fun y => p (t, y) * F (t, y)) (fun _ => zero_le_one) (integrable_const 1)
    (by simpa using i1) (by simpa using i2)
  simp only [one_mul, integral_const, smul_eq_mul, mul_one] at h1
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  rw [sliceMean, ← integral_const_mul]
  refine integral_mono i2 ((integrable_frameVolume he k2).const_mul _) fun y => ?_
  dsimp only
  rw [mul_pow, ← sq (F (t, y)), ← sq_abs (p (t, y))]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hC _) 2) (sq_nonneg _)

omit [T2Space Y] [ConnectedSpace Y] hu hu0 hq hγ hr0 hc hc' h₀ h₁ in
variable (he) in
include he in
/-- Test functions in square mean. -/
private theorem integral_sq_eq {F : ℝ × Y → ℝ} (hF : F ∈ testFunctions Y) :
    Integrable (fun x => F x ^ 2) (frameVolume (cylinderFrame e)) ∧
      ∫ x, F x ^ 2 ∂frameVolume (cylinderFrame e) = ∫ t, sliceMean e F F t := by
  have := isLocallyFiniteMeasure_frameVolume (isLocalFrameOn_cylinderFrame he)
  have i1 : Integrable (fun x => F x ^ 2) (frameVolume (cylinderFrame e)) := by
    simp only [sq]
    exact (hF.1.continuous.mul hF.1.continuous).integrable_of_hasCompactSupport hF.2.mul_right
  refine ⟨i1, (integral_cylinderFrame he i1).2.symm.trans ?_⟩
  simp only [sq, sliceMean]

omit [ConnectedSpace Y] hu hu0 hq hγ hr0 hc hc' h₀ h₁ in
variable (he) in
include he in
/-- The terms are bounded by the functions. -/
private theorem exists_integral_terms_le {p κ : ℝ × Y → ℝ} {Λ : ℝ → ℝ} {C M : ℝ}
    (hp : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ p) (hκ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ κ)
    (hΛ : ContDiff ℝ ∞ Λ) (hpC : ∀ x, |p x| ≤ C) (hκC : ∀ x, |κ x| ≤ C) (hΛM : ∀ t, |Λ t| ≤ M)
    (ε : ℝ) : ∃ K, 0 ≤ K ∧ ∀ F ∈ testFunctions Y, ∀ s ∈ timeFunctions, ∀ r ∈ timeFunctions,
      ∫ x, (p x * sliceMean e p F x.1 - (frameDeriv (cylinderFrame e) 0 F x + s x.1)) ^ 2
        ∂frameVolume (cylinderFrame e) + ((∫ t, (-(ε * sliceMean e p F t)) ^ 2) +
          ∫ t, ((ε - Λ t) * r t + 2 * sliceMean e κ F t) ^ 2) ≤
      K * (∫ x, F x ^ 2 + frameDeriv (cylinderFrame e) 0 F x ^ 2 ∂frameVolume (cylinderFrame e) +
        (∫ t, s t ^ 2) + ∫ t, r t ^ 2) := by
  set v := (frameVolume e).real univ
  have hv : 0 ≤ v := measureReal_nonneg
  set c := 3 * v ^ 2 * C ^ 4 + 3 + 3 * v + ε ^ 2 * v * C ^ 2 + 8 * v * C ^ 2 + 2 * (|ε| + M) ^ 2
  refine ⟨3 * c, by positivity, fun F hF s hs r hr => ?_⟩
  have hD := frameDeriv_mem_testFunctions he hF
  have hV := sliceMean_mem_timeFunctions he hp hF
  have hm := sliceMean_mem_timeFunctions he hκ hF
  have k1 : (fun x => p x * sliceMean e p F x.1 - (frameDeriv (cylinderFrame e) 0 F x + s x.1)) ∈
      testFunctions Y := sub_mem (mul_mem_testFunctions hp (comp_fst_mem_testFunctions hV))
    (add_mem hD (comp_fst_mem_testFunctions hs))
  obtain ⟨i1, h1⟩ := integral_sq_eq he hF
  obtain ⟨i2, h2⟩ := integral_sq_eq he hD
  obtain ⟨i3, h3⟩ := integral_sq_eq he k1
  have iT {f : ℝ → ℝ} (hf : f ∈ timeFunctions) : Integrable f :=
    hf.1.continuous.integrable_of_hasCompactSupport hf.2
  have hsq {f : ℝ → ℝ} (hf : f ∈ timeFunctions) : (fun t => f t ^ 2) ∈ timeFunctions := by
    simp only [sq]
    exact mul_mem_timeFunctions hf.1 hf
  set D := frameDeriv (cylinderFrame e) 0 F
  set η := fun x : ℝ × Y => p x * sliceMean e p F x.1 - (D x + s x.1)
  have hN := sliceMean_mem_timeFunctions he hF.1 hF
  have hN' := sliceMean_mem_timeFunctions he hD.1 hD
  have h0 (G : ℝ × Y → ℝ) (t : ℝ) : 0 ≤ sliceMean e G G t :=
    integral_nonneg fun y => mul_self_nonneg _
  set E := fun t => sliceMean e F F t + sliceMean e D D t + s t ^ 2 + r t ^ 2
  have hE : E ∈ timeFunctions := add_mem (add_mem (add_mem hN hN') (hsq hs)) (hsq hr)
  have h4 : ∫ t, E t = (∫ t, sliceMean e F F t) + (∫ t, sliceMean e D D t) + (∫ t, s t ^ 2) +
      ∫ t, r t ^ 2 :=
    (integral_add (iT (add_mem (add_mem hN hN') (hsq hs))) (iT (hsq hr))).trans
      (congrArg (· + _) ((integral_add (iT (add_mem hN hN')) (iT (hsq hs))).trans
        (congrArg (· + _) (integral_add (iT hN) (iT hN')))))
  have key {f : ℝ → ℝ} (hf : f ∈ timeFunctions) (h : ∀ t, f t ≤ c * E t) :
      ∫ t, f t ≤ c * ∫ t, E t := by
    rw [← integral_const_mul]
    exact integral_mono (iT hf) ((iT hE).const_mul c) h
  have hVN (t : ℝ) := sliceMean_sq_le he hp.continuous hF.1.continuous hpC t
  have hmN (t : ℝ) := sliceMean_sq_le he hκ.continuous hF.1.continuous hκC t
  have hM (t : ℝ) : 0 ≤ M := (abs_nonneg _).trans (hΛM t)
  have hcE (t : ℝ) : 3 * v ^ 2 * C ^ 4 * sliceMean e F F t + 3 * sliceMean e D D t +
      3 * v * s t ^ 2 + ε ^ 2 * v * C ^ 2 * sliceMean e F F t +
        8 * v * C ^ 2 * sliceMean e F F t + 2 * (|ε| + M) ^ 2 * r t ^ 2 ≤ c * E t := by
    have h5 := h0 F t
    have h6 := h0 D t
    have h7 : sliceMean e F F t ≤ E t ∧ sliceMean e D D t ≤ E t ∧ s t ^ 2 ≤ E t ∧ r t ^ 2 ≤ E t :=
      ⟨by simp only [E]; linarith [sq_nonneg (s t), sq_nonneg (r t)],
        by simp only [E]; linarith [sq_nonneg (s t), sq_nonneg (r t)],
        by simp only [E]; linarith [sq_nonneg (r t)], by simp only [E]; linarith [sq_nonneg (s t)]⟩
    calc _ ≤ 3 * v ^ 2 * C ^ 4 * E t + 3 * E t + 3 * v * E t + ε ^ 2 * v * C ^ 2 * E t +
          8 * v * C ^ 2 * E t + 2 * (|ε| + M) ^ 2 * E t := by
          obtain ⟨h7, h8, h9, h10⟩ := h7
          gcongr
      _ = c * E t := by ring
  have hn (t : ℝ) : 0 ≤ 3 * v ^ 2 * C ^ 4 * sliceMean e F F t ∧ 0 ≤ 3 * sliceMean e D D t ∧
      0 ≤ 3 * v * s t ^ 2 ∧ 0 ≤ ε ^ 2 * v * C ^ 2 * sliceMean e F F t ∧
        0 ≤ 8 * v * C ^ 2 * sliceMean e F F t ∧ 0 ≤ 2 * (|ε| + M) ^ 2 * r t ^ 2 := by
    have h5 := h0 F t
    have h6 := h0 D t
    exact ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by positivity⟩
  have e1 : ∫ t, sliceMean e η η t ≤ c * ∫ t, E t :=
    key (sliceMean_mem_timeFunctions he k1.1 k1) fun t => by
      have : IsFiniteMeasure (frameVolume e) := SeibergWitten.isFiniteMeasure_frameVolume he
      have i4 : Integrable (fun y => D (t, y) * D (t, y)) (frameVolume e) :=
        integrable_frameVolume he
          ((hD.1.continuous.mul hD.1.continuous).comp (Continuous.prodMk_right t))
      have i5 : Integrable (fun y => η (t, y) * η (t, y)) (frameVolume e) :=
        integrable_frameVolume he
          ((k1.1.continuous.mul k1.1.continuous).comp (Continuous.prodMk_right t))
      have h5 : sliceMean e η η t ≤ v * (3 * (C ^ 2 * sliceMean e p F t ^ 2 + s t ^ 2)) +
          3 * sliceMean e D D t := by
        change _ ≤ _ + 3 * ∫ y, D (t, y) * D (t, y) ∂frameVolume e
        rw [← smul_eq_mul v, ← integral_const, ← integral_const_mul,
          ← integral_add (integrable_const _) (i4.const_mul 3)]
        refine integral_mono i5 ((integrable_const _).add (i4.const_mul 3)) fun y => ?_
        have h6 : (p (t, y) * sliceMean e p F t) ^ 2 ≤ C ^ 2 * sliceMean e p F t ^ 2 := by
          rw [mul_pow, ← sq_abs (p (t, y))]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hpC _) 2) (sq_nonneg _)
        simp only [η]
        linarith [sq_nonneg (p (t, y) * sliceMean e p F t + D (t, y)),
          sq_nonneg (p (t, y) * sliceMean e p F t + s t), sq_nonneg (D (t, y) - s t)]
      have h6 := mul_le_mul_of_nonneg_left (hVN t) (by positivity : 0 ≤ 3 * v * C ^ 2)
      exact h5.trans (le_trans (by linarith [hn t]) (hcE t))
  have e2 : ∫ t, (-(ε * sliceMean e p F t)) ^ 2 ≤ c * ∫ t, E t :=
    key (hsq (neg_mem (timeFunctions.smul_mem ε hV))) fun t => by
      have h5 := mul_le_mul_of_nonneg_left (hVN t) (sq_nonneg ε)
      exact le_trans (by linarith [hn t]) (hcE t)
  have e3 : ∫ t, ((ε - Λ t) * r t + 2 * sliceMean e κ F t) ^ 2 ≤ c * ∫ t, E t :=
    key (hsq (add_mem (mul_mem_timeFunctions (contDiff_const.sub hΛ) hr)
      (timeFunctions.smul_mem 2 hm))) fun t => by
        have h5 : ((ε - Λ t) * r t) ^ 2 ≤ (|ε| + M) ^ 2 * r t ^ 2 := by
          rw [mul_pow, ← sq_abs (ε - Λ t)]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
            ((abs_sub ε (Λ t)).trans (add_le_add_right (hΛM t) _)) 2) (sq_nonneg _)
        refine le_trans ?_ (hcE t)
        linarith [hn t, hmN t, sq_nonneg ((ε - Λ t) * r t - 2 * sliceMean e κ F t)]
  rw [h3, integral_add i1 i2, h1, h2, ← h4]
  linarith

/-- **The image of the equation** contains the paths `(η, 0, α i φ + β φ)` up to small errors. -/
theorem exists_integral_sub_planeVariation_le (hy : 0 < rate he u q c') {η : ℝ × Y → ℝ}
    {α β : ℝ → ℝ} (hη : η ∈ testFunctions Y) (hα : α ∈ timeFunctions) (hβ : β ∈ timeFunctions)
    {δ : ℝ} (hδ : 0 < δ) : ∃ F ∈ testFunctions Y, ∃ r ∈ timeFunctions,
      ∫ t, ∫ y, ‖extendedSection ((planePath he u γ η α β - pathOperator he u q γ (fun _ => 0)
        (planeVariation he u γ F α r)) t) y‖ ^ 2 ∂frameVolume e ≤ δ := by
  have := isLocallyFiniteMeasure_frameVolume (isLocalFrameOn_cylinderFrame he)
  obtain ⟨C, hC⟩ := exists_abs_phaseSpeed_le hu hu0 hq hγ hr0 hc hc' h₀ h₁
  have hp := contMDiff_density hγ.1
  -- the function
  obtain ⟨τ, hτ⟩ := exists_weightedGauge he (m := 0) contMDiff_const hp (ρ := fun _ => 1)
    continuous_const
  have hd : DenseRange τ := denseRange_weightedGauge he contMDiff_const hp (C := C)
    (fun x => ⟨le_rfl, (hC x).1.1.trans (hC x).1.2.1⟩) (fun x => ⟨(hC x).1.1, (hC x).1.2.1⟩)
    (fun t => (hγ.2.1 t).2.2) continuous_const (fun _ => one_pos) (fun _ => le_rfl) hτ
  have hg := sub_mem (comp_fst_mem_testFunctions (Y := Y) (deriv_mem_timeFunctions hα)) hη
  have hg' := hg.1.continuous.memLp_of_hasCompactSupport (p := 2)
    (μ := frameVolume (cylinderFrame e)) hg.2
  obtain ⟨F, hF⟩ := hd.exists_dist_lt hg'.toLp (Real.sqrt_pos.2 (half_pos hδ))
  have hF' : ∫ x, (η x - (cylinderLaplacian he F.1 x - density γ x * sliceMean e (density γ) F.1 x.1
      + deriv α x.1)) ^ 2 ∂frameVolume (cylinderFrame e) ≤ δ / 2 := by
    have h1 := pow_le_pow_left₀ dist_nonneg hF.le 2
    rw [Real.sq_sqrt (half_pos hδ).le, dist_eq_norm,
      norm_sq_eq_integral ((Lp.coeFn_sub _ _).trans (hg'.coeFn_toLp.sub (hτ F)))] at h1
    refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun x => ?_)) h1
    simp only [Pi.sub_apply, Pi.zero_apply, gaugeOperator, sliceMean, Real.norm_eq_abs, sq_abs]
    ring
  -- the multiple of the spinors
  have hr := tendsto_rate hu hu0 hq (fun t => (hγ.2.1 t).1) (fun t => (hr0 t).ge) hc'.1.1.1
    (tendsto_nhds_unique h₁.2.1 (by simp [hr0])) h₁
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hr.eventually_const_le (half_lt_self hy))
  obtain ⟨r, hr, hrc, hr'⟩ := SemilinearFlow.exists_integral_sub_sq_le
    (contDiff_rate hu hu0 hq hγ.1) (half_pos hy) hT hβ.1 hβ.2 (half_pos hδ)
  refine ⟨F, F.2, r, ⟨hr, hrc⟩, ?_⟩
  rw [pathOperator_planeVariation hu hu0 hq hγ hr0 hc hc' h₀ h₁ F.2 hα ⟨hr, hrc⟩]
  have h1 (η η' : ℝ × Y → ℝ) (β β' : ℝ → ℝ) : planePath he u γ η α β - planePath he u γ η' α β' =
      planePath he u γ (η - η') 0 (β - β') := by
    rw [sub_eq_iff_eq_add, ← planePath_add, sub_add_cancel, sub_add_cancel, zero_add]
  rw [h1, integral_norm_sq_planePath hu0 hγ.2.1
    (sub_mem hη (gaugeTerm_mem_testFunctions (he := he) hγ.1 F.2 hα)) (zero_mem _)
      (sub_mem hβ (rateTerm_mem_timeFunctions hu hu0 hq hγ ⟨hr, hrc⟩))]
  have h2 : ∫ t, (β - fun t => deriv r t + rate he u q (γ t) * r t) t ^ 2 ≤ δ / 2 :=
    le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun t => sub_sq_comm _ _)) hr'
  have h3 : ∫ t, (0 : ℝ → ℝ) t ^ 2 = 0 := by simp
  rw [h3, zero_add]
  exact (add_le_add hF' h2).trans_eq (add_halves δ)

/-- **The terms which decouple the equation** are bounded by the equation with a part of them, on
the variations which the equation keeps. -/
theorem exists_planeVariation_le (hx : 0 < rate he u q c) (hy : 0 < rate he u q c') :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∃ K : ℝ, ∀ z ∈ Icc (0 : ℝ) 1, ∀ F ∈ testFunctions Y,
      ∀ s ∈ timeFunctions, ∀ r ∈ timeFunctions, ∀ g : ExtendedPath Y,
        (∀ t, decoupledHessian he u q ε (γ t) (planeVariation he u γ F s r t) =
          extendedHessian he u q (γ t) (planeVariation he u γ F s r t) + g t) →
        ∫ t, ∫ y, ‖extendedSection (g t) y‖ ^ 2 ∂frameVolume e ≤
          K * ∫ t, ∫ y, ‖extendedSection ((pathOperator he u q γ (fun _ => 0)
            (planeVariation he u γ F s r) + z • g) t) y‖ ^ 2 ∂frameVolume e := by
  obtain ⟨C, hC⟩ := exists_abs_phaseSpeed_le hu hu0 hq hγ hr0 hc hc' h₀ h₁
  obtain ⟨m, hm, M, T, hΛ⟩ := exists_le_rate hu hu0 hq hγ hr0 hc hc' h₀ h₁ hx hy
  obtain ⟨ε₀, hε₀, hB⟩ := exists_integral_sq_le_decoupled he C
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  obtain ⟨K, hK⟩ := hB ε hε
  obtain ⟨K', hK'0, hK'⟩ := SemilinearFlow.exists_integral_sq_le_of_pos (lt_min hm hε.1) M T
  have hp := contMDiff_density hγ.1
  have hκ := contMDiff_phaseSpeed he hu hu0 hγ.1
  have hΛ' := contDiff_rate hu hu0 hq hγ.1
  have hpC (x : ℝ × Y) : |density γ x| ≤ C := (abs_of_nonneg (hC x).1.1).trans_le (hC x).1.2.1
  obtain ⟨K₁, hK₁0, hK₁⟩ := exists_integral_terms_le he hp hκ hΛ' hpC (fun x => (hC x).2)
    (fun t => (hΛ t).1) ε
  set v := (frameVolume e).real univ
  refine ⟨K₁ * ((1 + K' * (8 * (v * C ^ 2))) * |K| + 2 * K'), fun z hz F hF s hs r hr g hg => ?_⟩
  obtain rfl := funext fun t => add_left_cancel
    ((hg t).symm.trans (decoupledHessian_planeVariation hu hu0 hγ ε hF.1 s r t))
  clear hg
  -- the functions
  have hV := sliceMean_mem_timeFunctions he hp hF
  have hm' := sliceMean_mem_timeFunctions he hκ hF
  have k2 : (fun x => density γ x * sliceMean e (density γ) F x.1 -
      (frameDeriv (cylinderFrame e) 0 F x + s x.1)) ∈ testFunctions Y :=
    sub_mem (mul_mem_testFunctions hp (comp_fst_mem_testFunctions hV))
      (add_mem (frameDeriv_mem_testFunctions he hF) (comp_fst_mem_testFunctions hs))
  have k4 : (fun t => -(ε * sliceMean e (density γ) F t)) ∈ timeFunctions :=
    neg_mem (timeFunctions.smul_mem ε hV)
  have k5 : (fun t => (ε - rate he u q (γ t)) * r t + 2 * sliceMean e (phaseSpeed he u γ) F t) ∈
      timeFunctions :=
    add_mem (mul_mem_timeFunctions (contDiff_const.sub hΛ') hr) (timeFunctions.smul_mem 2 hm')
  have k7 := add_mem (gaugeTerm_mem_testFunctions (he := he) hγ.1 hF hs) (Submodule.smul_mem _ z k2)
  have k8 := add_mem hs (Submodule.smul_mem _ z k4)
  have k9 := add_mem (rateTerm_mem_timeFunctions hu hu0 hq hγ hr) (Submodule.smul_mem _ z k5)
  rw [pathOperator_planeVariation hu hu0 hq hγ hr0 hc hc' h₀ h₁ hF hs hr, ← planePath_smul,
    ← planePath_add, integral_norm_sq_planePath hu0 hγ.2.1 k2 k4 k5,
    integral_norm_sq_planePath hu0 hγ.2.1 k7 k8 k9]
  -- the estimates
  have h1 := hK₁ F hF s hs r hr
  have h2 := hK (density γ) hp (fun x => (hC x).1) (fun t => (hγ.2.1 t).2.2) z hz F hF s hs.1 hs.2
  have hz' := sub_nonneg.2 hz.2
  have h3 := hK' (l := fun t => (1 - z) * rate he u q (γ t) + z * ε) (ν := r)
    ((continuous_const.mul hΛ'.continuous).add continuous_const) (fun t => by
      have h4 := abs_le.1 (hΛ t).1
      have h5 := mul_nonneg hz.1 ((abs_nonneg _).trans (hΛ t).1)
      linarith [mul_le_mul_of_nonneg_left h4.1 hz', mul_nonneg hz.1 hε.1.le]) (fun t ht => by
      have h4 := mul_le_mul_of_nonneg_left ((min_le_left m ε).trans ((hΛ t).2 ht)) hz'
      linarith [mul_le_mul_of_nonneg_left (min_le_right m ε) hz.1]) (hr.1.of_le (by simp)) hr.2
  have hN := sliceMean_mem_timeFunctions he hF.1 hF
  have iT {f : ℝ → ℝ} (hf : f ∈ timeFunctions) : Integrable f :=
    hf.1.continuous.integrable_of_hasCompactSupport hf.2
  set β := (fun t => deriv r t + rate he u q (γ t) * r t) + z • fun t =>
    (ε - rate he u q (γ t)) * r t + 2 * sliceMean e (phaseSpeed he u γ) F t
  have hβ : Integrable fun t => β t ^ 2 := by
    simp only [sq]
    exact iT (mul_mem_timeFunctions k9.1 k9)
  have h4 : ∫ t, (deriv r t + ((1 - z) * rate he u q (γ t) + z * ε) * r t) ^ 2 ≤
      2 * (∫ t, β t ^ 2) + 8 * (v * C ^ 2) * ∫ t, sliceMean e F F t := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hβ.const_mul 2)
      ((iT hN).const_mul _)]
    refine integral_mono_of_nonneg (ae_of_all _ fun t => sq_nonneg _)
      ((hβ.const_mul 2).add ((iT hN).const_mul _)) (ae_of_all _ fun t => ?_)
    have h5 := sliceMean_sq_le he hκ.continuous hF.1.continuous (fun x => (hC x).2) t
    have h6 : β t = deriv r t + ((1 - z) * rate he u q (γ t) + z * ε) * r t +
        2 * z * sliceMean e (phaseSpeed he u γ) F t := by
      simp only [β, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h7 : z ^ 2 * sliceMean e (phaseSpeed he u γ) F t ^ 2 ≤
        sliceMean e (phaseSpeed he u γ) F t ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hz.1 hz.2)
    simp only [h6]
    linarith [sq_nonneg (deriv r t + ((1 - z) * rate he u q (γ t) + z * ε) * r t +
      2 * (2 * z * sliceMean e (phaseSpeed he u γ) F t))]
  obtain ⟨i1, h5⟩ := integral_sq_eq he hF
  have i2 := (integral_sq_eq he (frameDeriv_mem_testFunctions he hF)).1
  have h6 : ∫ t, sliceMean e F F t ≤
      ∫ x, F x ^ 2 + frameDeriv (cylinderFrame e) 0 F x ^ 2 ∂frameVolume (cylinderFrame e) := by
    rw [← h5]
    exact integral_mono i1 (i1.add i2) fun x => le_add_of_nonneg_right (sq_nonneg _)
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hK₁0
  have e1 : ∀ x, cylinderLaplacian he F x - (1 - z) * density γ x * sliceMean e (density γ) F x.1 +
      deriv s x.1 - z * (frameDeriv (cylinderFrame e) 0 F x + s x.1) =
        ((fun x => cylinderLaplacian he F x - density γ x * sliceMean e (density γ) F x.1 +
          deriv s x.1) + z • fun x => density γ x * sliceMean e (density γ) F x.1 -
            (frameDeriv (cylinderFrame e) 0 F x + s x.1)) x := fun x => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have e2 : ∀ t, s t - z * ε * sliceMean e (density γ) F t =
      (s + z • fun t => -(ε * sliceMean e (density γ) F t)) t := fun t => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [e1, e2] at h2
  exact add_le_mul_add hK'0 (mul_nonneg measureReal_nonneg (sq_nonneg C))
    (integral_nonneg fun t => sq_nonneg _) (integral_nonneg fun x => sq_nonneg _)
    (integral_nonneg fun t => sq_nonneg _) (integral_nonneg fun t => sq_nonneg _) h2 h3 h4 h6

end MonopoleFloer
