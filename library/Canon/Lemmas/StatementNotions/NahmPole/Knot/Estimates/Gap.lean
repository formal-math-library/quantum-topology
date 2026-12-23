/-
The gap of the angular operator.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Concentration
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.WeakLimit

/-!
# The gap

Without roots in `[-1 - m, -1 + m]` the angular operator has a gap strictly above `m`.  By the
absence of homogeneous solutions of degree in `[-3/2, -1/2]` this is so for `m = 1/2`.

## Main results

* `KapustinWitten.KnotEstimate.System.exists_gap_of_not_hasRoot`: the gap.
* `KapustinWitten.KnotEstimate.System.exists_gap`: the gap above `1/2`.
-/

open Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace ContDiff

noncomputable section

namespace KapustinWitten.KnotEstimate

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [InnerProductSpace ℝ F] in
/-- The density of a function measurable on the half space is measurable. -/
theorem aemeasurable_density {p : (Fin 3 → ℝ) → F}
    (hp : AEStronglyMeasurable p (volume.restrict upperThree)) : AEMeasurable (density p) := by
  refine (aemeasurable_indicator_iff isOpen_upperThree.measurableSet).2 ?_
  exact ((measurable_radius.inv.aemeasurable.mul
    (hp.norm.aemeasurable.pow_const 2))).ennreal_ofReal

/-- The density of a combination. -/
theorem density_add_smul_le (l : ℝ) (p q : (Fin 3 → ℝ) → F) (x : Fin 3 → ℝ) :
    density (p + l • q) x ≤ 2 * density p x + ENNReal.ofReal (2 * l ^ 2) * density q x := by
  by_cases hx : x ∈ upperThree
  · have hR := inv_nonneg.2 (radius_pos hx).le
    simp only [density, indicator_of_mem hx, Pi.add_apply, Pi.smul_apply]
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h : ‖p x + l • q x‖ ^ 2 ≤ 2 * ‖p x‖ ^ 2 + 2 * l ^ 2 * ‖q x‖ ^ 2 := by
      refine ((pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans add_sq_le).trans_eq ?_
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    exact (mul_le_mul_of_nonneg_left h hR).trans_eq (by ring)
  · simp [density_eq_zero _ x hx]

/-- The inequality of Cauchy and Schwarz for the weight `R⁻¹`. -/
theorem weighted_inner_sq_le {p q : (Fin 3 → ℝ) → F} {K : Set (Fin 3 → ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ upperThree) (hp : ContinuousOn p upperThree) (hq : ContinuousOn q upperThree)
    (hp0 : ∀ x ∉ K, p x = 0) (hq0 : ∀ x ∉ K, q x = 0) :
    (∫ x, (radius x)⁻¹ * ⟪p x, q x⟫) ^ 2 ≤ mass p * mass q := by
  have h : ∀ t : ℝ, 0 ≤ mass q * (t * t) + 2 * (∫ x, (radius x)⁻¹ * ⟪p x, q x⟫) * t + mass p :=
    fun t => by
      have h1 := mass_nonneg (p + t • q)
      rw [mass_add_smul hK hKU hp hq hp0 hq0] at h1
      linarith
  have := discrim_le_zero h
  rw [discrim] at this
  linarith

/-- A combination of two functions of finite mass on the base annulus has finite mass there. -/
theorem baseMass_add_smul_ne_top {p q : (Fin 3 → ℝ) → F} (hp : ContinuousOn p upperThree)
    (hpf : baseMass p ≠ ⊤) (hqf : baseMass q ≠ ⊤) (l : ℝ) : baseMass (p + l • q) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_
    (lintegral_mono fun x => mul_le_mul_right (density_add_smul_le l p q x) _)
  simp only [mul_add, mul_left_comm _ (2 : ℝ≥0∞),
    mul_left_comm _ (ENNReal.ofReal (2 * l ^ 2))]
  have hm : Measurable fun x => (Icc (2 : ℝ) 3).indicator (1 : ℝ → ℝ≥0∞) (radius x) * density p x :=
    ((measurable_annulus 2 3).comp measurable_radius).mul (measurable_density hp)
  rw [lintegral_add_left (hm.const_mul _), lintegral_const_mul' _ _ (by simp),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top (by simp) hpf, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hqf⟩

/-- Combinations of limits in square mean. -/
theorem tendsto_add_smul {p q : ℕ → (Fin 3 → ℝ) → F} {p₀ q₀ : (Fin 3 → ℝ) → F}
    (hp : ∀ n, ContinuousOn (p n) upperThree)
    (hp₀ : AEStronglyMeasurable p₀ (volume.restrict upperThree)) (l : ℝ) {a b : ℝ}
    (h1 : Tendsto (fun n => ∫⁻ x, (Icc a b).indicator 1 (radius x) * density (p n - p₀) x) atTop
      (𝓝 0))
    (h2 : Tendsto (fun n => ∫⁻ x, (Icc a b).indicator 1 (radius x) * density (q n - q₀) x) atTop
      (𝓝 0)) :
    Tendsto (fun n => ∫⁻ x, (Icc a b).indicator 1 (radius x) *
      density (p n + l • q n - (p₀ + l • q₀)) x) atTop (𝓝 0) := by
  have hT : Tendsto (fun n =>
      2 * (∫⁻ x, (Icc a b).indicator 1 (radius x) * density (p n - p₀) x) +
        ENNReal.ofReal (2 * l ^ 2) *
          ∫⁻ x, (Icc a b).indicator 1 (radius x) * density (q n - q₀) x) atTop (𝓝 0) := by
    have := (ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞)) h1 (Or.inr (by simp))).add
      (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 * l ^ 2)) h2
        (Or.inr ENNReal.ofReal_ne_top))
    rwa [mul_zero, mul_zero, add_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT (fun _ => zero_le)
    fun n => ?_
  have hm : AEMeasurable fun x => (Icc a b).indicator (1 : ℝ → ℝ≥0∞) (radius x) *
      density (p n - p₀) x :=
    ((measurable_annulus a b).comp measurable_radius).aemeasurable.mul (aemeasurable_density
      (((hp n).aestronglyMeasurable isOpen_upperThree.measurableSet).sub hp₀))
  simp only []
  rw [← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left' (hm.const_mul _)]
  refine lintegral_mono fun x => ?_
  rw [show p n + l • q n - (p₀ + l • q₀) = p n - p₀ + l • (q n - q₀) by rw [smul_sub]; abel]
  exact (mul_le_mul_right (density_add_smul_le l _ _ x) _).trans_eq (by ring)

/-- A radial cut-off that is one over a compact subset of the half space. -/
theorem exists_cutoff_support {K : Set (Fin 3 → ℝ)} (hK : IsCompact K) (hKU : K ⊆ upperThree) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ioi 0 ∧
      ∀ x ∈ K, χ (radius x) = 1 := by
  obtain ⟨b, hb⟩ := (hK.image continuous_radius).bddAbove
  obtain ⟨a, ha, hab⟩ : ∃ a, 0 < a ∧ ∀ x ∈ K, a ≤ radius x := by
    rcases K.eq_empty_or_nonempty with h | hne
    · exact ⟨1, one_pos, fun x hx => by simp [h] at hx⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne continuous_radius.continuousOn
      exact ⟨radius x₀, radius_pos (hKU hx₀), fun x hx => hmin hx⟩
  obtain ⟨χ, h1, h2, h3, h4⟩ := exists_cutoff ha (le_max_left a b)
  exact ⟨χ, h1, h2, h3.trans fun r hr => lt_of_lt_of_le (half_pos ha) hr.1, fun x hx =>
    h4 _ ⟨hab x hx, (hb (mem_image_of_mem _ hx)).trans (le_max_right a b)⟩⟩

end KapustinWitten.KnotEstimate

namespace KapustinWitten.KnotEstimate.System

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (S : System F)

/-- Where the energies tend to their infimum `G`, the almost eigenfunctions are weakly exact. -/
theorem tendsto_weak_eigen [FiniteDimensional ℝ F] {G : ℝ}
    (hG : ∀ u, IsTest u → G * mass u ≤ S.angularEnergy u) {f : ℕ → (Fin 3 → ℝ) → F}
    (hf : ∀ n, S.IsSection (f n)) (hf1 : ∀ n, baseMass (f n) = 1)
    (hfT : ∀ n, (baseMass (S.angular (f n))).toReal ≤ G + 1 / ((n : ℝ) + 1)) {η : (Fin 3 → ℝ) → F}
    (hη : IsTest η) :
    Tendsto (fun n => (∫ x, (radius x)⁻¹ * ⟪S.angular (S.angular (f n)) x, η x⟫) -
      G * ∫ x, (radius x)⁻¹ * ⟪f n x, η x⟫) atTop (𝓝 0) := by
  obtain ⟨χ, h1, h2, h3, h4⟩ := exists_cutoff_support hη.2.1.isCompact hη.2.2
  set c := (sqProfile χ).toReal * S.gapForm G η η
  have hs : Tendsto (fun n : ℕ => Real.sqrt (c * (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c).sqrt
  refine squeeze_zero_norm (fun n => ?_) hs
  have hp := (hf n).piece χ h1 h2 h3
  have e : (∫ x, (radius x)⁻¹ * ⟪S.angular (S.angular (f n)) x, η x⟫) -
      G * ∫ x, (radius x)⁻¹ * ⟪f n x, η x⟫ = S.gapForm G (radialPiece χ (f n)) η := by
    rw [S.integral_angular_symm ((S.contDiffOn_angular (hf n).smooth).of_le (by simp))
      (hη.1.of_le (by simp)) hη.2.1 hη.2.2, gapForm]
    congr 1
    · refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ tsupport η
      · simp [S.angular_radialPiece (h1.differentiable (by simp)) (hη.2.2 hx)
          ((hf n).differentiableAt (hη.2.2 hx)), h4 x hx]
      · simp [S.angular_eq_zero hx]
    · congr 1
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ tsupport η
      · simp [radialPiece, h4 x hx]
      · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [e, Real.norm_eq_abs]
  refine Real.abs_le_sqrt ((S.gapForm_sq_le hG hp hη).trans ?_)
  simp only [c]
  rw [mul_right_comm _ (S.gapForm G η η)]
  refine mul_le_mul_of_nonneg_right ?_ (by rw [gapForm_self]; linarith [hG η hη])
  rw [gapForm_self, ((hf n).angularEnergy_radialPiece h1 h2 h3).2,
    ((hf n).mass_radialPiece h1 h2 h3).2, hf1 n, ENNReal.toReal_one, mul_one, mul_comm G, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith [hfT n]) ENNReal.toReal_nonneg

/-- Where the energies tend to zero, so do the images weakly. -/
theorem tendsto_weak_kernel {f : ℕ → (Fin 3 → ℝ) → F} (hf : ∀ n, S.IsSection (f n))
    (hfT : ∀ n, (baseMass (S.angular (f n))).toReal ≤ 1 / ((n : ℝ) + 1)) {η : (Fin 3 → ℝ) → F}
    (hη : IsTest η) :
    Tendsto (fun n => ∫ x, (radius x)⁻¹ * ⟪S.angular (f n) x, η x⟫) atTop (𝓝 0) := by
  obtain ⟨χ, h1, h2, h3, h4⟩ := exists_cutoff_support hη.2.1.isCompact hη.2.2
  set c := (sqProfile χ).toReal * mass η
  have hs : Tendsto (fun n : ℕ => Real.sqrt (c * (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c).sqrt
  refine squeeze_zero_norm (fun n => ?_) hs
  have hp := (hf n).piece χ h1 h2 h3
  have hK := hp.2.1.isCompact.union hη.2.1.isCompact
  have e : ∫ x, (radius x)⁻¹ * ⟪S.angular (f n) x, η x⟫ =
      ∫ x, (radius x)⁻¹ * ⟪S.angular (radialPiece χ (f n)) x, η x⟫ := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ tsupport η
    · simp [S.angular_radialPiece (h1.differentiable (by simp)) (hη.2.2 hx)
        ((hf n).differentiableAt (hη.2.2 hx)), h4 x hx]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [e, Real.norm_eq_abs]
  refine Real.abs_le_sqrt ((weighted_inner_sq_le hK (union_subset hp.2.2 hη.2.2)
    (S.continuousOn_angular (hp.1.of_le (by simp)).contDiffOn) hη.1.continuous.continuousOn
    (fun x hx => S.angular_eq_zero fun h => hx (Or.inl h))
    fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (Or.inr h)).trans ?_)
  show S.angularEnergy (radialPiece χ (f n)) * mass η ≤ _
  simp only [c]
  rw [((hf n).angularEnergy_radialPiece h1 h2 h3).2, mul_right_comm _ (mass η)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hfT n) ENNReal.toReal_nonneg)
    (mass_nonneg η)

/-- The two combinations of a limit and the limit of its images vanish. -/
theorem combination_eq_zero [FiniteDimensional ℝ F] {G l : ℝ} (hlG : l ^ 2 = G)
    (hl : ¬S.HasRoot (-1 - l))
    (hG : ∀ u, IsTest u → G * mass u ≤ S.angularEnergy u) {f : ℕ → (Fin 3 → ℝ) → F}
    (hf : ∀ n, S.IsSection (f n)) (hf1 : ∀ n, baseMass (f n) = 1)
    (hfT : ∀ n, (baseMass (S.angular (f n))).toReal ≤ G + 1 / ((n : ℝ) + 1))
    {f₀ g₀ : (Fin 3 → ℝ) → F} (hfm : AEStronglyMeasurable f₀ (volume.restrict upperThree))
    (hgm : AEStronglyMeasurable g₀ (volume.restrict upperThree))
    (hfh : ∀ c : ℝ, 0 < c → ∀ᵐ x ∂volume.restrict upperThree, f₀ (c • x) = c⁻¹ • f₀ x)
    (hgh : ∀ c : ℝ, 0 < c → ∀ᵐ x ∂volume.restrict upperThree, g₀ (c • x) = c⁻¹ • g₀ x)
    (hfl : ∀ a b : ℝ, 0 < a → Tendsto
      (fun n => ∫⁻ x, (Icc a b).indicator 1 (radius x) * density (f n - f₀) x) atTop (𝓝 0))
    (hgl : ∀ a b : ℝ, 0 < a → Tendsto (fun n => ∫⁻ x, (Icc a b).indicator 1 (radius x) *
      density (S.angular (f n) - g₀) x) atTop (𝓝 0)) :
    g₀ + l • f₀ =ᵐ[volume.restrict upperThree] 0 := by
  have hgs : ∀ n, ContDiffOn ℝ ∞ (S.angular (f n)) upperThree := fun n =>
    S.contDiffOn_angular (hf n).smooth
  refine S.eq_zero_of_limit (h := fun n => S.angular (f n) + l • f n) hl
    (fun n => (hgs n).add ((hf n).smooth.const_smul l))
    (fun n c hc x hx => by
      simp [(hf n).hom c hc x hx, (hf n).hom_angular c hc x hx, smul_comm l c⁻¹])
    (fun n => baseMass_add_smul_ne_top (hgs n).continuousOn (hf n).baseMass_ne_top.2
      (hf n).baseMass_ne_top.1 l)
    (hgm.add (hfm.const_smul l)) (fun c hc => ?_)
    (fun a b ha => tendsto_add_smul (fun n => (hgs n).continuousOn) hgm l (hgl a b ha)
      (hfl a b ha)) fun η hη => ?_
  · filter_upwards [hgh c hc, hfh c hc] with x h1 h2
    simp [h1, h2, smul_comm l c⁻¹]
  refine (S.tendsto_weak_eigen hG hf hf1 hfT hη).congr fun n => ?_
  have hη0 : ∀ x ∉ tsupport η, η x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have i1 : Integrable fun x => (radius x)⁻¹ * ⟪S.angular (S.angular (f n)) x, η x⟫ :=
    integrable_weighted_inner hη.2.1 hη.2.2 (S.continuousOn_angular ((hgs n).of_le (by simp)))
      hη.1.continuous.continuousOn hη0
  have i2 : Integrable fun x => G * ((radius x)⁻¹ * ⟪f n x, η x⟫) :=
    (integrable_weighted_inner hη.2.1 hη.2.2 (hf n).smooth.continuousOn
      hη.1.continuous.continuousOn hη0).const_mul G
  rw [← integral_const_mul, ← integral_sub i1 i2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ tsupport η
  · simp only [S.angular_add_smul (((hgs n).contDiffAt
      (isOpen_upperThree.mem_nhds (hη.2.2 hx))).differentiableAt (by simp))
      ((hf n).differentiableAt (hη.2.2 hx)) l, Pi.add_apply, Pi.smul_apply, smul_add, smul_smul,
      ← sq, hlG, inner_sub_left, inner_add_left, real_inner_smul_left]
    ring
  · simp [hη0 x hx]

/-- **The gap.** -/
theorem exists_gap_of_not_hasRoot [FiniteDimensional ℝ F] {m : ℝ} (hm : 0 ≤ m)
    (h : ∀ d ∈ Icc (-1 - m) (-1 + m), ¬S.HasRoot d) :
    ∃ γ > m, ∀ u, IsTest u → γ ^ 2 * mass u ≤ S.angularEnergy u := by
  by_contra! hno
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨G, hG0, hGm, hG, f, hf, hf1, hfT, hcau⟩ := S.exists_concentration hm hno
  obtain ⟨f₀, hfm, hfh, hfl⟩ := exists_limit (fun n => (hf n).smooth.continuousOn)
    (fun n => (hf n).hom) fun ε hε => (hcau ε hε).imp fun N h i hi j hj => (h i hi j hj).1
  obtain ⟨g₀, hgm, hgh, hgl⟩ := exists_limit (f := fun n => S.angular (f n))
    (fun n => (S.contDiffOn_angular (hf n).smooth).continuousOn)
    (fun n => (hf n).hom_angular) fun ε hε => (hcau ε hε).imp fun N h i hi j hj => (h i hi j hj).2
  have hzero : f₀ =ᵐ[volume.restrict upperThree] 0 := by
    rcases hG0.eq_or_lt with h0 | h0
    · refine S.eq_zero_of_limit (l := 0) (h _ (by simp [hm])) (fun n => (hf n).smooth)
        (fun n => (hf n).hom) (fun n => by simp [hf1]) hfm hfh hfl fun η hη => ?_
      exact (S.tendsto_weak_kernel hf (fun n => by simpa [← h0] using hfT n) hη).congr fun n => by
        simp
    · have hr := Real.sqrt_pos.2 h0
      have hrm : Real.sqrt G ≤ m := (Real.sqrt_le_left hm).2 hGm
      filter_upwards [S.combination_eq_zero (Real.sq_sqrt hG0)
          (h _ ⟨by linarith, by linarith⟩) hG hf hf1 hfT hfm hgm hfh hgh hfl hgl,
        S.combination_eq_zero (l := -Real.sqrt G) (by rw [neg_sq, Real.sq_sqrt hG0])
          (h _ ⟨by linarith, by linarith⟩) hG hf hf1 hfT hfm hgm hfh hgh hfl hgl] with x h1 h2
      have e : (2 * Real.sqrt G) • f₀ x = 0 := by
        simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply] at h1 h2
        rw [← sub_self (0 : F)]
        nth_rw 1 [← h1]
        rw [← h2]
        module
      exact (smul_eq_zero.1 e).resolve_left (by positivity)
  have hone : ∀ n, (∫⁻ x, (Icc (2 : ℝ) 3).indicator 1 (radius x) * density (f n - f₀) x) = 1 :=
    fun n => Eq.trans (lintegral_congr_ae (by
      filter_upwards [(ae_restrict_iff' isOpen_upperThree.measurableSet).1 hzero] with x hx
      by_cases hxU : x ∈ upperThree
      · simp [density, hxU, hx hxU]
      · simp [density_eq_zero _ x hxU])) (hf1 n)
  have := hfl 2 3 two_pos
  simp only [hone] at this
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)

/-- The gap above `1/2`. -/
theorem exists_gap [FiniteDimensional ℝ F] :
    ∃ γ > (1 / 2 : ℝ), ∀ u, IsTest u → γ ^ 2 * mass u ≤ S.angularEnergy u :=
  S.exists_gap_of_not_hasRoot (by norm_num) fun _ hd =>
    S.not_hasRoot ⟨by linarith [hd.1], by linarith [hd.2]⟩

end KapustinWitten.KnotEstimate.System

end
