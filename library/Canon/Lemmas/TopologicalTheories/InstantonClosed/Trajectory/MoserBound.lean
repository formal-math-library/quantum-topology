/-
The bound of a limit of velocities on a slab.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.MoserLimit

/-!
# A limit of velocities is bounded

The weighted estimate of a limit, applied on shrinking slabs to the powers `2 ^ (j + 1)`, is the
recursion of Moser iteration: the limit is bounded almost everywhere on every smaller slab, and
at each of its points of continuity there.

## Main results

* `FarTopology.InstantonClosed.IsFrameBochnerFamily.exists_isCutoffSubsolution`: the inequalities of
  a velocity give those of `IsVelocityLimit`.
* `FarTopology.InstantonClosed.IsVelocityLimit.exists_ae_le`: the bound almost everywhere.
* `FarTopology.InstantonClosed.IsVelocityLimit.exists_forall_le`: the bound at points of
  continuity.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory Manifold Real

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

/-- A cut-off in time, one on an interval, zero outside a larger one, with derivative at most a
multiple of the inverse of the distance of their ends. -/
theorem exists_intervalCutoff : ∃ K : ℝ, ∀ α β d : ℝ, 0 < d →
    ∃ ζ : ℝ → ℝ, ContDiff ℝ ∞ ζ ∧ (∀ t, ζ t ∈ Icc (0 : ℝ) 1) ∧ (∀ t ∉ Icc α β, ζ t = 0) ∧
      (∀ t ∈ Icc (α + d) (β - d), ζ t = 1) ∧ ∀ t, |deriv ζ t| ≤ K / d := by
  obtain ⟨K, hK⟩ := exists_abs_deriv_shellProfile_le
  refine ⟨6 * K, fun α β d hd => ?_⟩
  have hs : ContDiff ℝ ∞ shellProfile := contDiff_shellProfile
  have hr : ∀ s, shellProfile s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  refine ⟨fun t => shellProfile (1 + 3 * (t - α) / d) * shellProfile (1 + 3 * (β - t) / d),
    (hs.comp (by fun_prop)).mul (hs.comp (by fun_prop)),
    fun t => ⟨mul_nonneg (hr _).1 (hr _).1, mul_le_one₀ (hr _).2 (hr _).1 (hr _).2⟩,
    fun t ht => ?_, fun t ht => ?_, fun t => ?_⟩
  · dsimp only
    rcases not_and_or.1 ht with h | h
    · rw [shellProfile_eq_zero, zero_mul]
      linarith [div_nonpos_of_nonpos_of_nonneg
        (by linarith [not_le.1 h] : 3 * (t - α) ≤ 0) hd.le]
    · rw [shellProfile_eq_zero (s := 1 + 3 * (β - t) / d), mul_zero]
      linarith [div_nonpos_of_nonpos_of_nonneg
        (by linarith [not_le.1 h] : 3 * (β - t) ≤ 0) hd.le]
  · have h1 : (4 : ℝ) ≤ 1 + 3 * (t - α) / d := by
      linarith [(le_div_iff₀ hd).2 (by linarith [ht.1] : 3 * d ≤ 3 * (t - α))]
    have h2 : (4 : ℝ) ≤ 1 + 3 * (β - t) / d := by
      linarith [(le_div_iff₀ hd).2 (by linarith [ht.2] : 3 * d ≤ 3 * (β - t))]
    dsimp only
    rw [shellProfile_eq_one h1, shellProfile_eq_one h2, one_mul]
  · have e1 : HasDerivAt (fun t => shellProfile (1 + 3 * (t - α) / d))
        (deriv shellProfile (1 + 3 * (t - α) / d) * (3 / d)) t :=
      ((hs.differentiable (by simp)) _).hasDerivAt.comp t
        (((((hasDerivAt_id t).sub_const α).const_mul 3).div_const d).const_add 1 |>.congr_deriv
          (by simp))
    have e2 : HasDerivAt (fun t => shellProfile (1 + 3 * (β - t) / d))
        (deriv shellProfile (1 + 3 * (β - t) / d) * (-3 / d)) t :=
      ((hs.differentiable (by simp)) _).hasDerivAt.comp t
        (((((hasDerivAt_id t).const_sub β).const_mul 3).div_const d).const_add 1 |>.congr_deriv
          (by simp))
    rw [(e1.fun_mul e2).deriv]
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
    have hd3 : |3 / d| = 3 / d := abs_of_nonneg (by positivity)
    calc _ ≤ |deriv shellProfile (1 + 3 * (t - α) / d) * (3 / d) *
            shellProfile (1 + 3 * (β - t) / d)| +
          |shellProfile (1 + 3 * (t - α) / d) *
            (deriv shellProfile (1 + 3 * (β - t) / d) * (-3 / d))| := abs_add_le _ _
      _ ≤ K * (3 / d) * 1 + 1 * (K * (3 / d)) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, neg_div, abs_neg, hd3]
          gcongr
          · exact hK _
          · exact (abs_of_nonneg (hr _).1).trans_le (hr _).2
          · exact (abs_of_nonneg (hr _).1).trans_le (hr _).2
          · exact hK _
      _ = 6 * K / d := by ring

/-- The factor of one step of the iteration at the power `P` grows at most polynomially. -/
theorem exists_stepFactor_le (CS K₀ δ U : ℝ) {c K : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K) (m : ℕ) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ P : ℝ, 1 ≤ P →
      P * (2 * limitFactor CS (c * P ^ m) * (1 + 2 * (K₀ / (δ / P)) ^ 2 + 2 * (K + 1)) +
        4 * potentialFactor CS (c * P ^ m) ^ 2 * √U) ≤ d * P ^ (4 * m + 3) := by
  set a₁ := √CS * (2 + 4 * c * (20 * c + 1))
  set b₁ := 4 * √CS * c ^ 2
  set w := 1 + 2 * (K₀ / δ) ^ 2 + 2 * (K + 1)
  refine ⟨2 * a₁ * w + 4 * b₁ ^ 2 * √U, by positivity, fun P hP => ?_⟩
  have hPm : 1 ≤ P ^ m := one_le_pow₀ hP
  have hLF : limitFactor CS (c * P ^ m) ≤ a₁ * (P ^ m) ^ 2 := by
    simp only [limitFactor, a₁]
    rw [mul_assoc (√CS) (2 + 4 * c * (20 * c + 1))]
    refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left hPm (mul_nonneg hc (by positivity : 0 ≤ P ^ m)),
      one_le_pow₀ hPm (n := 2)]
  have hPF : potentialFactor CS (c * P ^ m) = b₁ * (P ^ m) ^ 2 := by
    simp only [potentialFactor, b₁]
    ring
  have hw : 1 + 2 * (K₀ / (δ / P)) ^ 2 + 2 * (K + 1) ≤ w * P ^ 2 := by
    rw [show K₀ / (δ / P) = K₀ / δ * P by rw [div_div_eq_mul_div, mul_div_right_comm]]
    simp only [w]
    nlinarith [one_le_pow₀ hP (n := 2)]
  have h1 : P * ((P ^ m) ^ 2 * P ^ 2) ≤ P ^ (4 * m + 3) := by
    rw [← pow_mul, ← pow_add, ← pow_succ']
    exact pow_le_pow_right₀ hP (by omega)
  have h2 : P * ((P ^ m) ^ 2) ^ 2 ≤ P ^ (4 * m + 3) := by
    rw [← pow_mul, ← pow_mul, ← pow_succ']
    exact pow_le_pow_right₀ hP (by omega)
  calc _ ≤ P * (2 * (a₁ * (P ^ m) ^ 2) * (w * P ^ 2) + 4 * (b₁ * (P ^ m) ^ 2) ^ 2 * √U) := by
        rw [hPF]
        gcongr
    _ = 2 * a₁ * w * (P * ((P ^ m) ^ 2 * P ^ 2)) +
        4 * b₁ ^ 2 * √U * (P * ((P ^ m) ^ 2) ^ 2) := by ring
    _ ≤ 2 * a₁ * w * P ^ (4 * m + 3) + 4 * b₁ ^ 2 * √U * P ^ (4 * m + 3) := by gcongr
    _ = _ := by ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {e : OrientedFrame o} {c K a b : ℝ} {m : ℕ} {S : Finset (ℝ × M)}
  {un Wn : ℕ → ℝ → M → ℝ} {u W : ℝ → M → ℝ}

omit [MeasurableSpace M] [BorelSpace M] in
/-- A family with the inequalities of a velocity in moving frames at the times of a slab satisfies
the inequality of Bochner type with every weight against each cut-off supported inside it. -/
theorem IsFrameBochnerFamily.exists_isCutoffSubsolution {R C : ℝ}
    {F : ℝ → OrientedFrame o} {T : Set ℝ} {v p N V : ℝ → M → ℝ}
    {q : Fin 3 → ℝ → M → ℝ} (hd : IsFrameBochnerFamily e F R C T v p N V q) (hC : 0 ≤ C)
    (hT : Ioo a b ⊆ T) (k : ℕ) {l : ℝ} (hl : 0 < l) {χ : ℝ → M → ℝ} (hχ : IsSmoothFamily χ)
    {a₁ b₁ : ℝ} (ha : a < a₁) (hb : b₁ < b) (h0 : ∀ t ∉ Icc a₁ b₁, ∀ x, χ t x = 0) :
    ∃ (a' b' : ℝ) (p' G θ : ℝ → M → ℝ) (q' : Fin 3 → ℝ → M → ℝ),
      IsCutoffSubsolution e (96 * R ^ 5 * (C + 1) * (k + 1) ^ 2) a' b' v
        (fun t x => powerPrimitive l k (v t x)) p' G
        (fun t x => powerWeight l k (v t x) * V t x) θ χ q' := by
  set θ : ℝ → M → ℝ := fun t _ => max 0 (min 1 (min (t - (a₁ - 1)) (b₁ + 1 - t)))
  refine ⟨a₁ - 1, b₁ + 1, _, _, θ, _, hd.isCutoffSubsolution_power hC hl k hχ
    (by simp only [θ]; fun_prop) (fun t x => le_max_left _ _) (fun t ht x => ⟨?_, ?_⟩)
    (fun t x hne => ?_) fun t x hne => hT ?_⟩
  · exact h0 t (fun h => ht (Icc_subset_Icc (by linarith) (by linarith) h)) x
  · refine max_eq_left ((min_le_right _ _).trans ?_)
    rcases not_and_or.1 ht with h | h
    · exact (min_le_left _ _).trans (by linarith [not_le.1 h])
    · exact (min_le_right _ _).trans (by linarith [not_le.1 h])
  · have h : t ∈ Icc a₁ b₁ := by_contra fun hn => hne (h0 t hn x)
    refine le_max_of_le_right (le_min le_rfl (le_min ?_ ?_)) <;> linarith [h.1, h.2]
  · have h : t ∈ Icc a₁ b₁ := by_contra fun hn => hne (h0 t hn x)
    exact Icc_subset_Ioo ha hb h

namespace IsVelocityLimit

/-- **The limit is bounded** almost everywhere on each smaller slab. -/
theorem exists_ae_le (h : IsVelocityLimit e c m a b K S un Wn u W) {a' b' : ℝ} (ha : a < a')
    (hb : b' < b) :
    ∃ L, ∀ᵐ z ∂(slabMeasure e a b).restrict (Icc a' b' ×ˢ univ), u z.1 z.2 ≤ L := by
  obtain ⟨hc, hK⟩ := h.nonneg_const
  obtain ⟨CS, hCS0, hCS⟩ := exists_integral_pow_four_cylinder_le e
  obtain ⟨K₀, hK₀⟩ := exists_intervalCutoff
  set δ := min (a' - a) (b - b') / 2 with hδdef
  have hmin : 0 < min (a' - a) (b - b') := lt_min (sub_pos.2 ha) (sub_pos.2 hb)
  have hδ : 0 < δ := half_pos hmin
  set α : ℕ → ℝ := fun j => a' - δ / 2 ^ j
  set β : ℕ → ℝ := fun j => b' + δ / 2 ^ j
  set V : ℕ → Set (ℝ × M) := fun j => Icc (α j) (β j) ×ˢ univ
  have hV : ∀ j, Icc a' b' ×ˢ univ ⊆ V j := fun j => by
    have : 0 ≤ δ / 2 ^ j := by positivity
    exact prod_mono (Icc_subset_Icc (by linarith) (by linarith)) Subset.rfl
  have hin : ∀ j, a < α j ∧ β j < b := fun j => by
    have h1 : δ / 2 ^ j ≤ δ := div_le_self hδ.le (one_le_pow₀ one_le_two)
    simp only [α, β]
    constructor <;>
      linarith [min_le_left (a' - a) (b - b'), min_le_right (a' - a) (b - b'), hδdef]
  have hu0 : ∀ z : ℝ × M, 0 ≤ u z.1 z.2 := fun z => (h.nonneg z.1 z.2).2.1
  set U := ∫ z, u z.1 z.2 ^ 2 ∂slabMeasure e a b
  obtain ⟨d, hd0, hd⟩ := exists_stepFactor_le CS K₀ δ U hc hK m
  have hfin := isFiniteMeasure_slabMeasure e a b
  set T := (slabMeasure e a b).real univ
  set v := (slabMeasure e a b).real (Icc a' b' ×ˢ (univ : Set M))
  rcases (measureReal_nonneg (μ := slabMeasure e a b)
    (s := Icc a' b' ×ˢ (univ : Set M))).eq_or_lt with hv | hv
  · refine ⟨0, ?_⟩
    rw [Measure.restrict_eq_zero.2 ((measureReal_eq_zero_iff).1 hv.symm)]
    simp
  set g : ℝ × M → ℝ := fun z => max (u z.1 z.2) 1
  have hg1 : ∀ z, 1 ≤ g z := fun z => le_max_right _ _
  have hVm : ∀ j, MeasurableSet (V j) := fun j => measurableSet_Icc.prod MeasurableSet.univ
  have hgle : ∀ (i : ℕ) z, g z ^ i ≤ u z.1 z.2 ^ i + 1 := fun i z => by
    rcases le_total (u z.1 z.2) 1 with h1 | h1
    · simp [g, max_eq_right h1, hu0 z]
    · simp [g, max_eq_left h1]
  have hgm : AEStronglyMeasurable g (slabMeasure e a b) :=
    (aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (h.continuous_seq n).1.aestronglyMeasurable) h.tendsto_seq).sup
        aestronglyMeasurable_const
  have hgi : ∀ {i : ℕ} {s : Set (ℝ × M)},
      IntegrableOn (fun z => u z.1 z.2 ^ i) s (slabMeasure e a b) →
      IntegrableOn (fun z => g z ^ i) s (slabMeasure e a b) := fun {i s} hi =>
    (hi.add (integrable_const 1)).mono' (hgm.pow i).restrict (Eventually.of_forall fun z => by
      rw [norm_eq_abs, abs_of_nonneg (pow_nonneg (zero_le_one.trans (hg1 z)) i), Pi.add_apply]
      exact hgle i z)
  have hstep : ∀ j, IntegrableOn (fun z => u z.1 z.2 ^ 2 ^ (j + 1)) (V j) (slabMeasure e a b) →
      IntegrableOn (fun z => u z.1 z.2 ^ 2 ^ (j + 2)) (V (j + 1)) (slabMeasure e a b) ∧
        IntegrableOn (fun z => g z ^ 2 ^ (j + 2)) (V (j + 1)) (slabMeasure e a b) ∧
        ∫ z in V (j + 1), g z ^ 2 ^ (j + 2) ∂slabMeasure e a b ≤
          max 1 (d ^ 2 * 2 ^ (8 * m + 6) + T / v ^ 2) * (2 ^ (8 * m + 6)) ^ j *
            (∫ z in V j, g z ^ 2 ^ (j + 1) ∂slabMeasure e a b) ^ 2 := by
    intro j hi
    obtain ⟨ζ, hζ, hζ1, hζ0, hζone, hζd⟩ :=
      hK₀ (α j) (β j) (δ / 2 ^ (j + 1)) (by positivity)
    obtain ⟨k, hk⟩ : ∃ k, k + 1 = 2 ^ (j + 1) := ⟨2 ^ (j + 1) - 1,
      Nat.sub_add_cancel Nat.one_le_two_pow⟩
    rw [← hk] at hi ⊢
    rw [show 2 ^ (j + 2) = 2 * (k + 1) by rw [hk]; ring]
    obtain ⟨hI, hle⟩ := h.integrable_pow_two_mul hCS0 hCS k hζ hζ1 (hin j).1 (hin j).2 hζ0 hζd hi
    have hone : ∀ z ∈ V (j + 1), ζ z.1 ^ 4 * u z.1 z.2 ^ (2 * (k + 1)) =
        u z.1 z.2 ^ (2 * (k + 1)) := by
      intro z hz
      have e1 : δ / 2 ^ j = 2 * (δ / 2 ^ (j + 1)) := by rw [pow_succ]; field_simp
      rw [hζone z.1, one_pow, one_mul]
      constructor
      · linarith [hz.1.1, show α (j + 1) = α j + δ / 2 ^ (j + 1) by simp only [α]; linarith]
      · linarith [hz.1.2, show β (j + 1) = β j - δ / 2 ^ (j + 1) by simp only [β]; linarith]
    have hu2 : IntegrableOn (fun z => u z.1 z.2 ^ (2 * (k + 1))) (V (j + 1))
        (slabMeasure e a b) := hI.integrableOn.congr_fun hone (hVm _)
    have hg2 := hgi hu2
    refine ⟨hu2, hg2, ?_⟩
    refine (setIntegral_mono_on hg2 (hu2.add (integrable_const 1)) (hVm _)
      fun z _ => hgle _ z).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add hu2 (integrable_const 1), ← setIntegral_congr_fun (hVm _) hone,
      setIntegral_const, smul_eq_mul, mul_one]
    refine (add_le_add ((setIntegral_le_integral hI (Eventually.of_forall fun z =>
      mul_nonneg (Even.pow_nonneg (by decide) _) (pow_nonneg (hu0 z) _))).trans hle)
      (measureReal_mono (subset_univ _))).trans ?_
    set P : ℝ := (k : ℝ) + 1 with hPdef
    set I := ∫ z in V j, g z ^ (k + 1) ∂slabMeasure e a b
    have hIv : v ≤ I := by
      refine (measureReal_mono (hV j)).trans ?_
      rw [← mul_one ((slabMeasure e a b).real (V j)), ← smul_eq_mul,
        ← setIntegral_const (E := ℝ) (c := 1)]
      exact setIntegral_mono_on (integrable_const 1) (hgi hi) (hVm j)
        fun z _ => one_le_pow₀ (hg1 z)
    have hP : P = 2 ^ (j + 1) := by rw [hPdef]; exact_mod_cast hk
    have hI0 : 0 ≤ I := measureReal_nonneg.trans hIv
    have hT : T ≤ T / v ^ 2 * (2 ^ (8 * m + 6)) ^ j * I ^ 2 := by
      calc T = T / v ^ 2 * 1 * v ^ 2 := by rw [mul_one, div_mul_cancel₀ _ (pow_ne_zero 2 hv.ne')]
        _ ≤ _ := by
          have : 0 ≤ T := measureReal_nonneg
          gcongr
          exact one_le_pow₀ (one_le_pow₀ one_le_two)
    have hLF0 : 0 ≤ limitFactor CS (c * P ^ m) := by unfold limitFactor; positivity
    calc _ ≤ (d * P ^ (4 * m + 3) * I) ^ 2 + T := by
          refine add_le_add ?_ le_rfl
          refine pow_le_pow_left₀ (mul_nonneg (by linarith) (mul_nonneg (by positivity) hI0)) ?_ 2
          rw [← mul_assoc, ← hP]
          exact mul_le_mul_of_nonneg_right (hd P (hP ▸ one_le_pow₀ one_le_two)) hI0
      _ ≤ (d * P ^ (4 * m + 3) * I) ^ 2 + T / v ^ 2 * (2 ^ (8 * m + 6)) ^ j * I ^ 2 := by
          gcongr
      _ = (d ^ 2 * 2 ^ (8 * m + 6) + T / v ^ 2) * (2 ^ (8 * m + 6)) ^ j * I ^ 2 := by
          have hPp : (2 : ℝ) ^ (8 * m + 6) * (2 ^ (8 * m + 6)) ^ j = P ^ (8 * m + 6) := by
            rw [hP, ← pow_succ', ← pow_mul, ← pow_mul, mul_comm]
          linear_combination (-(d ^ 2 * I ^ 2)) * hPp
      _ ≤ _ := by gcongr; exact le_max_right _ _
  have hint : ∀ j, IntegrableOn (fun z => u z.1 z.2 ^ 2 ^ (j + 1)) (V j) (slabMeasure e a b) := by
    intro j
    induction j with
    | zero => simpa using h.integrable_sq.integrableOn
    | succ j ih => exact (hstep j ih).1
  refine ⟨_, (ae_le_of_moser (u := g) (le_max_left _ _) (one_le_pow₀ one_le_two)
    (fun z => zero_le_one.trans (hg1 z)) hV (fun j => hgi (hint j))
    fun j => (hstep j (hint j)).2.2).mono fun z hz => (le_max_left _ _).trans hz⟩

/-- **The limit is bounded at its points of continuity** in each smaller slab. -/
theorem exists_forall_le (h : IsVelocityLimit e c m a b K S un Wn u W) {a' b' : ℝ} (ha : a < a')
    (hb : b' < b) : ∃ L, ∀ t ∈ Ioo a' b', ∀ x,
      ContinuousAt (fun z : ℝ × M => u z.1 z.2) (t, x) → u t x ≤ L := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have := isOpenPosMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := CompactSpace.isFiniteMeasure
  obtain ⟨L, hL⟩ := h.exists_ae_le ha hb
  refine ⟨L, fun t ht x hc => le_of_not_gt fun hlt => ?_⟩
  obtain ⟨V, hV, hVo, hzV⟩ := mem_nhds_iff.1 (inter_mem (hc.eventually (lt_mem_nhds hlt))
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds (show (t, x) ∈ Ioo a' b' ×ˢ univ from ⟨ht, trivial⟩)))
  have h0 : (slabMeasure e a b).restrict (Icc a' b' ×ˢ univ) V = 0 :=
    measure_mono_null (fun z hz => not_le.2 (hV hz).1) (ae_iff.1 hL)
  have hsub : V ⊆ Ioo a b ×ˢ univ := fun z hz =>
    ⟨⟨ha.trans (hV hz).2.1.1, (hV hz).2.1.2.trans hb⟩, trivial⟩
  have hsub' : V ⊆ Icc a' b' ×ˢ univ := fun z hz => ⟨Ioo_subset_Icc_self (hV hz).2.1, trivial⟩
  rw [Measure.restrict_eq_self _ hsub'] at h0
  rw [slabMeasure, ← Measure.restrict_univ (μ := frameVolume e.toFun), Measure.prod_restrict,
    Measure.restrict_eq_self _ hsub] at h0
  exact (hVo.measure_pos _ ⟨(t, x), hzV⟩).ne' h0

end IsVelocityLimit

end FarTopology.InstantonClosed
