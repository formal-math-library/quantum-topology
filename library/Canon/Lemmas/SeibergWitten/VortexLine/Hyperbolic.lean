/-
Vortices in a tube about a hyperbolic orbit.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.NearProfile
import Canon.Lemmas.SeibergWitten.VortexLine.Shear.Parallel
import Canon.Lemmas.SeibergWitten.VortexLine.Shear.Rigidity
import Canon.Lemmas.SeibergWitten.VortexLine.Shear.Rotation

/-!
# Vortices about a hyperbolic orbit

In a frame turning with the linear flow, that of a hyperbolic orbit is `c z̄`. At some times the
electric field is small, and then the section nearly balances the flow.

## Main result

* `SeibergWitten.VortexLine.exists_forall_hyperbolic`: **periodic solutions about a hyperbolic
  orbit** have winding number at most one, and are near the radial vortex if this is one.
-/

open Complex Set Filter Metric MeasureTheory Topology StableMappingClass.Moduli ContinuousLog
  SeibergWitten.PlaneVortex
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexLine

variable {κ K ρ c d : ℝ} {s : ℝ → ℂ → ℝ} {q α b : ℝ → ℂ → ℂ} {g : ℂ → ℝ}

/-- **The electric field is small at some times**, for periodic solutions in a tube with a shear. -/
theorem exists_time_integral_le (hκ : 0 < κ) (hc : 0 ≤ c) (K : ℝ) {L : ℝ} (hL : 0 < L) :
    ∃ C, 0 ≤ C ∧ ∀ (ρ R θ : ℝ) (s : ℝ → ℂ → ℝ) (q α b : ℝ → ℂ → ℂ), 1 ≤ ρ → 1 ≤ R → θ ≤ 1 →
      (K + 1) * (2 + 6 * κ) ≤ θ * ρ →
      IsTubeSolution κ K ρ (4 * R) (fun _ => 0) (fun _ => c) s q α b →
      (∀ t z, ‖z‖ < 2 * R → ‖α (t + L) z‖ = ‖α t z‖ ∧ ‖b (t + L) z‖ = ‖b t z‖) →
      (∀ t, IsParallelNear κ K ρ R θ (α t)) → ∀ t₀ τ, 0 < τ → τ ≤ L → ∃ t ∈ Ioo t₀ (t₀ + τ),
        ∫ z, discCutoff R z * ‖2 * κ * conj (α t z) * b t z +
          I * c * conj z * (2 * (wirtinger (q t) z).im : ℝ)‖ ^ 2 ≤ C * (R ^ 4 * θ) / τ := by
  obtain ⟨C, hC, h⟩ := exists_energy_function hκ hc K
  refine ⟨C * (1 + L), by positivity, fun ρ R θ s q α b hρ hR hθ hρθ hs hper hfar t₀ τ hτ hτL => ?_⟩
  obtain ⟨Ψ, Ψ', hΨ, hΨ', h⟩ := h ρ R θ s q α b hρ hR hθ hρθ hs
  have hmono := monotone_of_hasDerivAt_nonneg hΨ fun t => (integral_nonneg fun z =>
    mul_nonneg (discCutoff_mem R z).1 (sq_nonneg _)).trans (hΨ' t (hfar t)).1
  obtain ⟨t, ht, h1⟩ := exists_hasDerivAt_eq_slope _ Ψ' (by linarith : t₀ < t₀ + τ)
    (fun t _ => (hΨ t).continuousAt.continuousWithinAt) fun t _ => hΨ t
  refine ⟨t, ht, (hΨ' t (hfar t)).1.trans ?_⟩
  rw [h1, add_sub_cancel_left]
  refine div_le_div_of_nonneg_right ?_ hτ.le
  have h2 := hmono (by linarith : t₀ + τ ≤ t₀ + L)
  have h3 := h t₀ (t₀ + L) (by linarith) (hfar _) (hfar _) (.inr (hper t₀))
  rw [add_sub_cancel_left] at h3
  linarith

/-- Where the electric field is small, the section nearly balances the shear. -/
theorem IsTubeSolution.exists_mem_ball_le (hκ : 0 < κ) (hc : 0 < c) (hK : 0 ≤ K)
    (h : IsTubeSolution κ K ρ d (fun _ => 0) (fun _ => c) s q α b) {t R R₁ : ℝ} (hR₁ : 0 < R₁)
    (hR : R₁ + R₁⁻¹ ≤ R) (hd : 2 * R ≤ d) (hρ : K / ρ ^ 2 ≤ R₁⁻¹)
    (hI : ∫ z, discCutoff R z * ‖2 * κ * conj (α t z) * b t z +
      I * c * conj z * (2 * (wirtinger (q t) z).im : ℝ)‖ ^ 2 ≤
        Real.pi * R₁⁻¹ ^ 2 * (κ * R₁⁻¹) ^ 2) (z₀ : ℂ) (hz₀ : z₀ ∈ ball (0 : ℂ) R₁) :
    ∃ z ∈ ball z₀ R₁⁻¹, c * ‖z‖ * (1 - ‖α t z‖ ^ 2) ≤
      2 * ‖α t z‖ * √(K * (1 - ‖α t z‖ ^ 2 + R₁⁻¹)) + R₁⁻¹ := by
  have hR₁' : 0 < R₁⁻¹ := inv_pos.2 hR₁
  have ht : ContDiff ℝ ∞ fun z : ℂ => (t, z) := contDiff_const.prodMk contDiff_id
  have hb (z : ℂ) (hz : z ∈ ball (0 : ℂ) (2 * R)) : ‖z‖ < d := (mem_ball_zero_iff.1 hz).trans_le hd
  have hq := (contDiffOn_wirtinger isOpen_ball
    (h.contDiffOn_connection.comp ht.contDiffOn hb)).1.continuousOn
  have hα := (h.contDiffOn_first.comp ht.contDiffOn hb).continuousOn
  have hβ := (h.contDiffOn_second.comp ht.contDiffOn hb).continuousOn
  obtain ⟨z, hz, h1⟩ := exists_mem_ball_norm_le (R := R) (z₀ := z₀) hR₁' (by positivity)
    (((continuousOn_const.mul (continuous_conj.comp_continuousOn hα)).mul hβ).add
      ((continuousOn_const.mul continuous_conj.continuousOn).mul
        (continuous_ofReal.comp_continuousOn
          (continuousOn_const.mul (continuous_im.comp_continuousOn hq)))))
    (by linarith [mem_ball_zero_iff.1 hz₀]) hI
  refine ⟨z, hz, ?_⟩
  have h2 : ‖z‖ < d := by
    have h3 := norm_add_le (z - z₀) z₀
    rw [mem_ball, dist_eq_norm] at hz
    rw [sub_add_cancel] at h3
    linarith [mem_ball_zero_iff.1 hz₀]
  have h3 : ‖b t z‖ ≤ √(K * (1 - ‖α t z‖ ^ 2 + R₁⁻¹)) := Real.le_sqrt_of_sq_le
    ((h.norm_second_sq_le t z h2).trans (mul_le_mul_of_nonneg_left (by linarith) hK))
  have h4 := norm_le_add_norm_add' (2 * κ * conj (α t z) * b t z)
    (I * c * conj z * (2 * (wirtinger (q t) z).im : ℝ))
  replace h4 := h4.trans (add_le_add_left h1 _)
  have h5 : κ * (1 - ‖α t z‖ ^ 2) ≤ |2 * (wirtinger (q t) z).im| := by
    refine le_trans ?_ (le_abs_self _)
    rw [h.curvature_plane t z h2]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hκ.le
  simp only [norm_mul, norm_I, norm_conj, norm_real, Real.norm_eq_abs, abs_of_pos hκ,
    abs_of_pos hc, one_mul, norm_ofNat] at h4
  refine le_of_mul_le_mul_left ?_ hκ
  have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ c * ‖z‖)
  have h7 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * κ * ‖α t z‖)
  rw [abs_mul, abs_two] at h6
  linarith

/-- The norm of the radial vortex hardly changes along the flow in a short time. -/
theorem eventually_forall_profile_sub_le (hg : IsProfile κ g) (c r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ z ∈ closedBall (0 : ℂ) r,
      |‖profileSection g (shearFlow c τ z)‖ ^ 2 - ‖profileSection g z‖ ^ 2| ≤ ε := by
  refine (isCompact_closedBall 0 r).eventually_forall_of_forall_eventually fun z _ => ?_
  have h1 : Continuous (profileSection g) := hg.isVortex.contDiff_section.continuous
  have h2 : Continuous fun p : ℝ × ℂ => shearFlow c p.1 p.2 := by
    unfold shearFlow
    fun_prop
  have h3 : Continuous fun p : ℝ × ℂ =>
      |‖profileSection g (shearFlow c p.1 p.2)‖ ^ 2 - ‖profileSection g p.2‖ ^ 2| := by
    fun_prop
  exact (h3.tendsto (0, z)).eventually_le_const (by simpa [shearFlow] using hε)

/-- At some times a solution in a tube with a shear is near the radial vortex. -/
theorem exists_forall_exists_time (hκ : 0 < κ) (hg : IsProfile κ g) (hc : 0 < c) (K E r' : ℝ)
    {L τ ε : ℝ} (hL : 0 < L) (hτ : 0 < τ) (hτL : τ ≤ L) (hε : 0 < ε) : ∃ r₀ ρ₀ : ℝ, 0 < r₀ ∧
      1 ≤ ρ₀ ∧ ∀ r ρ, r₀ ≤ r → ρ₀ ≤ ρ → ∀ s q α b, IsShearSolution κ K E c ρ r s q α b →
      (∀ t z, ‖z‖ < 2 * r → ‖α (t + L) z‖ = ‖α t z‖ ∧ ‖b (t + L) z‖ = ‖b t z‖) →
      ∀ m : ℤ, (∀ t, HasWinding m r (2 * r) (α t)) → ∀ t₀, ∃ t ∈ Ioo t₀ (t₀ + τ), m ≤ 1 ∧
        (m = 1 → ∀ z ∈ closedBall 0 r', |‖α t z‖ - ‖profileSection g z‖| ≤ ε) := by
  obtain hK | hK := lt_or_ge K 0
  · exact ⟨1, 1, one_pos, le_rfl, fun r ρ hr hρ s q α b h =>
      absurd (h.nonneg (one_pos.trans_le hr) hρ) hK.not_ge⟩
  set K' := (1 + κ) * (1 + K) ^ 2
  obtain ⟨a, -, ha, hflux⟩ := exists_forall_le_integral κ K'
  obtain ⟨C₁, r₁, ρ₁, h₁⟩ := exists_forall_norm_le hκ hc K E
    (max_lt ha one_half_lt_one : max a (1 / 2) < 1)
  have hr₂ : 0 < |C₁| + 1 := by positivity
  obtain ⟨ρ₂, hρ₂, hflux⟩ := hflux (|C₁| + 1) hr₂
  obtain ⟨R₁, ρ₃, hR₁, hρ₃, hrig⟩ :=
    exists_forall_sub_profile_le_of_shear hκ hg hc K' K E r' hr₂ hε
  obtain ⟨C, hC, hJ⟩ := exists_time_integral_le hκ hc.le K hL
  obtain ⟨R, θ, r₄, ρ₄, ⟨hR1, hRR₁⟩, hθ, hRθ, hr₄, hρ₄, hfar'⟩ :=
    exists_forall_isParallelNear hκ K E C₁ (R₁ + R₁⁻¹)
      (by positivity : 0 < Real.pi * R₁⁻¹ ^ 2 * (κ * R₁⁻¹) ^ 2 * τ / (C + 1))
  refine ⟨max (max r₁ (2 * (|C₁| + 1))) (max R₁ r₄),
    max (max (max ρ₁ ρ₂) (max ρ₃ ρ₄)) (K / R₁⁻¹), by positivity,
    le_max_of_le_left (le_max_of_le_right (le_max_of_le_right hρ₄)),
    fun r ρ hr hρ s q α b h hper m hm t₀ => ?_⟩
  simp only [max_le_iff] at hr hρ
  obtain ⟨⟨hr1, hr2⟩, hr3, hr4⟩ := hr
  obtain ⟨⟨⟨hρ1, hρ2⟩, hρ3, hρ4⟩, hρ5⟩ := hρ
  have hr0 : 0 < r := by linarith
  have hρ1' : 1 ≤ ρ := hρ₄.trans hρ4
  have hKR := div_sq_le (inv_pos.2 hR₁) hρ1' hρ5
  have hfar (t : ℝ) (z : ℂ) (hz : C₁ < ‖z‖) (hz' : ‖z‖ < 2 * r) :
      a ≤ ‖α t z‖ ∧ 1 / 2 ≤ ‖α t z‖ := by
    rw [← max_le_iff]
    by_contra! h3
    exact (h₁ r ρ hr1 hρ1 s q α b h t z hz' h3.le).not_gt hz
  have hnear (t : ℝ) {R : ℝ} (hR : R ≤ r) :=
    h.isNearVortex hκ hr0 hρ1' t (z := 0) (by simpa using hr0) hR
  have h0 (t : ℝ) (z : ℂ) (hz : C₁ < ‖z‖) (hz' : ‖z‖ < 2 * r) : α t z ≠ 0 :=
    norm_pos_iff.1 (one_half_pos.trans_le (hfar t z hz hz').2)
  have hcont (t : ℝ) : ContinuousOn (α t) (ball 0 (2 * r)) :=
    (h.isTubeSolution.isNearVortex hκ hK hρ1' t subset_rfl).contDiffOn_section.continuousOn
  obtain ⟨hρθ, hfar'⟩ := hfar' r ρ hr4 hρ4
  obtain ⟨t, ht, hI⟩ := hJ ρ R θ s q α b hρ1' hR1 hθ hρθ
    (h.isTubeSolution.congr (by linarith) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) fun _ _ _ => rfl) (fun t z hz => hper t z (by linarith))
    (fun t => hfar' c s q α b h t fun z hz hz' => (hfar t z hz hz').2) t₀ τ hτ hτL
  refine ⟨t, ht, hrig ρ hρ3 (q t) (α t) (hnear t hr3).1 (hnear t hr3).2
    ((hnear t le_rfl).1.contDiffOn_section.continuousOn.mono (ball_subset_ball hr2))
    (h.isTubeSolution.exists_mem_ball_le hκ hc hK hR₁ hRR₁ (by linarith) hKR (hI.trans ?_)) m ?_⟩
  · rw [div_le_iff₀ hτ]
    refine (mul_le_mul_of_nonneg_left hRθ hC).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · exact hflux ρ hρ2 (q t) (α t) (hnear t hr2).1 m (hasLogOn_annulus hr₂ hr2 (by linarith)
      (hcont t) (fun z hz hz' => h0 t z (by linarith [le_abs_self C₁]) hz')
      ((hm t).hasLogOn hr0 ((hcont t).mono fun z hz => mem_ball_zero_iff.2 hz.2)
        fun z hz => h0 t z (by linarith [le_abs_self C₁, hz.1]) hz.2))
      fun z hz => (hfar t z (by linarith [le_abs_self C₁, hz.1]) (by linarith [hz.2])).1

/-- **Solutions in a tube with a shear**: the winding number is at most one, and if it is one the
solution is near the radial vortex. -/
theorem exists_forall_isShearSolution (hκ : 0 < κ) (hg : IsProfile κ g) (hc : 0 < c) (K E : ℝ)
    {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) : ∃ r₀ ρ₀ : ℝ, ∀ r ρ, r₀ ≤ r → ρ₀ ≤ ρ → ∀ s q α b,
      IsShearSolution κ K E c ρ r s q α b →
      (∀ t z, ‖z‖ < 2 * r → ‖α (t + L) z‖ = ‖α t z‖ ∧ ‖b (t + L) z‖ = ‖b t z‖) →
      ∀ m : ℤ, (∀ t, HasWinding m r (2 * r) (α t)) → m ≤ 1 ∧
        (m = 1 → ∀ t z, ‖z‖ < 2 * r → |‖α t z‖ - ‖profileSection g z‖| ≤ ε) := by
  obtain ⟨C₂, r₂, ρ₂, h₂⟩ := exists_forall_norm_le hκ hc K E (by linarith : 1 - ε / 2 < 1)
  obtain ⟨C₃, h₃⟩ : ∃ r : ℝ, ∀ w, r < ‖w‖ → 1 - ε / 2 < ‖profileSection g w‖ := by
    have h2 := (hg.isVortex.tendsto_norm hκ).eventually_const_lt (by linarith : 1 - ε / 2 < 1)
    rw [← cobounded_eq_cocompact] at h2
    obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1 h2
    exact ⟨R, fun z hz => hR (by simpa using hz)⟩
  set r' := max C₂ C₃
  obtain ⟨τ, ⟨hτ, hτL, hτK⟩, hτp⟩ : ∃ τ, (0 < τ ∧ τ ≤ L ∧ 4 * |K| * τ ≤ ε ^ 2 / 3) ∧
      ∀ τ', |τ'| ≤ τ → ∀ z ∈ closedBall (0 : ℂ) r',
        |‖profileSection g (shearFlow c τ' z)‖ ^ 2 - ‖profileSection g z‖ ^ 2| ≤ ε ^ 2 / 3 := by
    obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff.1
      (eventually_forall_profile_sub_le hg c r' (by positivity : 0 < ε ^ 2 / 3))
    refine ⟨min (min L (ε ^ 2 / (12 * (|K| + 1)))) (δ / 2), ⟨by positivity,
      (min_le_left _ _).trans (min_le_left _ _), ?_⟩, fun τ' hτ' => h4 ?_⟩
    · have h5 : min (min L (ε ^ 2 / (12 * (|K| + 1)))) (δ / 2) ≤ ε ^ 2 / (12 * (|K| + 1)) :=
        (min_le_left _ _).trans (min_le_right _ _)
      have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 4 * (|K| + 1))
      have h7 : 4 * (|K| + 1) * (ε ^ 2 / (12 * (|K| + 1))) = ε ^ 2 / 3 := by
        field_simp
        norm_num
      have h8 : 0 ≤ min (min L (ε ^ 2 / (12 * (|K| + 1)))) (δ / 2) := by positivity
      linarith
    · rw [Real.dist_eq, sub_zero]
      linarith [min_le_right (min L (ε ^ 2 / (12 * (|K| + 1)))) (δ / 2)]
  obtain ⟨r₁, ρ₁, hr₁, hρ₁, key⟩ := exists_forall_exists_time hκ hg hc K E (Real.exp (c * τ) * r')
    hL hτ hτL (by positivity : 0 < min 1 (ε ^ 2 / 9))
  refine ⟨max (max r₁ r₂) (Real.exp (c * τ) * r'), max (max ρ₁ ρ₂) (|K| / min 1 (ε / 2)),
    fun r ρ hr hρ s q α b h hper m hm => ?_⟩
  simp only [max_le_iff] at hr hρ
  obtain ⟨⟨hr1, hr2⟩, hr3⟩ := hr
  obtain ⟨⟨hρ1, hρ2⟩, hρ3⟩ := hρ
  have hr0 : 0 < r := hr₁.trans_le hr1
  have hρ1' : 1 ≤ ρ := hρ₁.trans hρ1
  have hK := h.nonneg hr0 hρ1'
  rw [abs_of_nonneg hK] at hτK hρ3
  obtain ⟨hKρ1, hKρε⟩ := le_min_iff.1 (div_sq_le (by positivity) hρ1' hρ3)
  replace key := key r ρ hr1 hρ1 s q α b h hper m hm
  refine ⟨(key 0).choose_spec.2.1, fun hm1 t₀ z hz => ?_⟩
  have hp := hg.isVortex.norm_le_one
  by_cases hz' : ‖z‖ ≤ r'
  · obtain ⟨t, ht, -, h3⟩ := key t₀
    have hr' : 0 ≤ r' := (norm_nonneg z).trans hz'
    have h4 : |t - t₀| ≤ τ := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h5 : Real.exp (c * |t - t₀|) * ‖z‖ ≤ Real.exp (c * τ) * r' := by gcongr
    have h6 := h.isTubeSolution.abs_norm_sq_sub_le hc.le hKρ1 (t := t₀) (τ := t - t₀) (z := z)
      (by linarith)
    have h7 := h3 hm1 (shearFlow c (t - t₀) z)
      (mem_closedBall_zero_iff.2 ((norm_shearFlow_le hc.le _ _).trans h5))
    have h8 := hτp _ h4 z (mem_closedBall_zero_iff.2 hz')
    rw [add_sub_cancel] at h6
    set w := shearFlow c (t - t₀) z
    have h9 : |‖α t w‖ ^ 2 - ‖profileSection g w‖ ^ 2| ≤ ε ^ 2 / 3 := by
      obtain ⟨h10, h11⟩ := le_min_iff.1 h7
      have h12 : |‖α t w‖ + ‖profileSection g w‖| ≤ 3 := by
        rw [abs_of_nonneg (by positivity)]
        linarith [(abs_le.1 h10).2, hp w]
      rw [sq_sub_sq, abs_mul]
      linarith [mul_le_mul h12 h11 (abs_nonneg _) zero_le_three]
    have h10 : 4 * K * |t - t₀| ≤ 4 * K * τ := mul_le_mul_of_nonneg_left h4 (by positivity)
    refine abs_le_of_sq_le_sq (le_trans ?_
      (?_ : |‖α t₀ z‖ ^ 2 - ‖profileSection g z‖ ^ 2| ≤ ε ^ 2)) hε.le
    · rw [sq_sub_sq, abs_mul, ← sq_abs, sq]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_of_nonneg (by positivity : 0 ≤ ‖α t₀ z‖ + ‖profileSection g z‖)]
      exact abs_le.2 ⟨by linarith [norm_nonneg (α t₀ z)],
        by linarith [norm_nonneg (profileSection g z)]⟩
    · rw [abs_le] at h6 h8 h9 ⊢
      constructor <;> linarith [h6.1, h6.2, h8.1, h8.2, h9.1, h9.2]
  · obtain ⟨h3, h4⟩ := max_lt_iff.1 (not_le.1 hz')
    have h5 : 1 - ε / 2 < ‖α t₀ z‖ := by
      by_contra! h5
      exact (h₂ r ρ hr2 hρ2 s q α b h t₀ z hz h5).not_gt h3
    have h6 : ‖α t₀ z‖ ≤ 1 + ε / 2 := le_of_sq_le_sq ((h.isTubeSolution.norm_first_sq_le t₀ z
      hz).trans (by linarith [sq_nonneg ε])) (by positivity)
    have h7 := h₃ z h4
    exact abs_le.2 ⟨by linarith [hp z], by linarith⟩

/-- **Hyperbolic orbits.** A periodic solution in a tube about a hyperbolic orbit has winding number
at most one, and if this is one it is near the radial vortex about the orbit. -/
theorem exists_forall_hyperbolic (hκ : 0 < κ) (hg : IsProfile κ g) (K k : ℝ) (M : ℤ) {c l : ℝ}
    (hc : 0 < c) (hl : 0 < l) (hkl : exp (2 * I * k * l) = 1) :
    ∃ η₀, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ ε, 0 < ε → ∃ ρ₀, ∀ ρ, ρ₀ ≤ ρ → ∀ s q α b,
      IsTubeSolution κ K ρ (2 * η * ρ) (fun _ => k) (fun t => c * exp (2 * I * k * t)) s q α b →
        (∀ t z, ‖z‖ < 2 * η * ρ → α (t + l) z = α t z ∧ b (t + l) z = b t z) → ∀ m ≤ M,
        (∀ t, HasWinding m (η * ρ) (2 * η * ρ) (α t)) →
        (∀ t z, η * ρ ≤ ‖z‖ → ‖z‖ < 2 * η * ρ → 1 - ‖α t z‖ ^ 2 ≤ K / ρ ^ 2) → m ≤ 1 ∧
          (m = 1 → ∀ t z, ‖z‖ < 2 * η * ρ → |‖α t z‖ - ‖profileSection g z‖| ≤ ε) := by
  obtain ⟨C, hC, hE⟩ := exists_energy_le hκ K
  refine ⟨min 1 (C + 1)⁻¹, by positivity, fun η hη ε hε => ?_⟩
  have hη0 := hη.1
  have hCη : C * η ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left (hη.2.trans (min_le_right _ _)) (by linarith : 0 ≤ C + 1)
    rw [mul_inv_cancel₀ (by linarith)] at h1
    linarith
  obtain ⟨ρ₁, hE⟩ := hE η ⟨hη.1, hη.2.trans (min_le_left _ _)⟩
  obtain ⟨r₀, ρ₂, H⟩ := exists_forall_isShearSolution hκ hg hc K (2 * Real.pi * M + 1)
    (by positivity : 0 < 2 * l) hε
  refine ⟨max (max ρ₁ ρ₂) (r₀ / η), fun ρ hρ s q α b h hper m hm hw hα => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ1, hρ2⟩, hρ3⟩ := hρ
  have h' := h.rotate
  have hw' (t : ℝ) := (hw t).rotate k t
  have hα' (t : ℝ) (z : ℂ) (hz : η * ρ ≤ ‖z‖) (hz' : ‖z‖ < 2 * η * ρ) :=
    hα t (exp (I * k * t) * z) (by rwa [norm_exp_mul]) (by rwa [norm_exp_mul])
  have hE' (t : ℝ) := hE ρ hρ1 _ _ _ _ _ _ h' t m (hw' t) (hα' t)
  rw [mul_assoc] at h'
  simp only [mul_assoc 2 η ρ] at hw' hα' hE'
  obtain ⟨h1, h2⟩ := H (η * ρ) ρ ((div_le_iff₀' hη0).1 hρ3) hρ2 _ _ _ _ {
    isTubeSolution := h'
    energy_le t S hS hr := ((hE' t S hS hr).1).trans (by
      have h3 : (m : ℝ) ≤ M := by exact_mod_cast hm
      have h4 := mul_le_mul_of_nonneg_left h3 Real.two_pi_pos.le
      linarith)
    one_sub_le := hα' } (fun t z hz => by
      have h3 : exp (I * k * (t + 2 * l : ℝ)) = exp (I * k * t) := by
        rw [← mul_one (exp (I * k * t)), ← hkl, ← exp_add]
        push_cast
        ring_nf
      have h4 : ‖exp (I * k * t) * z‖ < 2 * η * ρ := by rwa [norm_exp_mul, mul_assoc]
      have h5 := hper t _ h4
      have h6 := hper (t + l) _ h4
      rw [h3, norm_mul, norm_mul, show t + 2 * l = t + l + l by ring, h6.1, h5.1, h6.2, h5.2]
      exact ⟨rfl, rfl⟩) m hw'
  refine ⟨h1, fun hm1 t z hz => ?_⟩
  have h3 : ‖exp (-(I * k * t)) * z‖ = ‖z‖ := by
    rw [norm_mul, norm_exp]
    simp
  have h4 := h2 hm1 t (exp (-(I * k * t)) * z) (by rwa [h3, ← mul_assoc])
  rwa [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul, profileSection, norm_mul, h3,
    hg.eq_of_norm_eq _ _ h3, ← norm_mul] at h4

end SeibergWitten.VortexLine
