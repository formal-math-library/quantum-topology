/-
The pages of a Heegaard plug near its zeros.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DistinctZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineSaddle

/-!
# Pages near the zeros

In the flat ball about a zero of a Heegaard plug the time increases along the linear field. So each
line of the field near the zero takes all times that are near that of the zero, and these points lie
on the pages.

## Main results

* `SeibergWitten.HeegaardPlug.exists_saddlePoint_eq`: functions on the lines of a linear field.
* `SeibergWitten.HeegaardPlug.PlugField.HasCollar.exists_page_eq_near`: the pages near a zero.
-/

open Complex HeegaardFloer Manifold Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **Functions that increase along the linear field** `(q₁, -2 q₂)` take all small values on its
lines near the origin. -/
theorem exists_saddlePoint_eq {g : ℂ × ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g {p | ‖p.1‖ ^ 2 + p.2 ^ 2 < 1})
    (h0 : g 0 = 0) (h : ∀ p : ℂ × ℝ, ‖p.1‖ ^ 2 + p.2 ^ 2 < 1 → p ≠ 0 →
      0 < fderiv ℝ g p (p.1, -2 * p.2)) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ δ > 0, ∃ c > 0, ∀ u : ℂ, ‖u‖ = 1 → ∀ y : ℝ, |y| < δ → ∀ t ∈ Ioo 0 c,
      ∃ R ∈ Ioc 0 ε, |y| ≤ ε * R ^ 2 ∧ g (saddlePoint u y R) = t := by
  set B : Set (ℂ × ℝ) := {p | ‖p.1‖ ^ 2 + p.2 ^ 2 < 1} with hB
  have hBo : IsOpen B := isOpen_lt (by fun_prop) continuous_const
  -- the function on the axes
  have hv (v : ℂ × ℝ) (hv : v ∈ B) : ContinuousOn (fun s : ℝ => g (s • v)) (Icc 0 1) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, s • v ∈ B ∧ deriv (fun s : ℝ => g (s • v)) s = fderiv ℝ g (s • v) v := by
    have h1 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : s • v ∈ B := by
      have h2 : s ^ 2 ≤ 1 := pow_le_one₀ hs.1 hs.2
      have h3 : 0 ≤ ‖v.1‖ ^ 2 + v.2 ^ 2 := by positivity
      change ‖s • v.1‖ ^ 2 + (s • v.2) ^ 2 < 1
      rw [norm_smul, mul_pow, smul_eq_mul, mul_pow, Real.norm_eq_abs, sq_abs, ← mul_add]
      exact (mul_le_of_le_one_left h3 h2).trans_lt hv
    refine ⟨hg.continuousOn.comp (by fun_prop) h1, fun s hs => ⟨h1 s (Ioo_subset_Icc_self hs), ?_⟩⟩
    have h2 := (hg.differentiableOn (by simp)).differentiableAt
      (hBo.mem_nhds (h1 s (Ioo_subset_Icc_self hs)))
    have h3 : HasDerivAt (fun s : ℝ => s • v) v s := by
      simpa using (hasDerivAt_id s).smul_const v
    exact (h2.hasFDerivAt.comp_hasDerivAt s h3).deriv
  have hpos (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) : 0 < g (q, 0) := by
    obtain ⟨h1, h2⟩ := hv (q, 0) (by
      have : ‖q‖ ^ 2 < 1 := by nlinarith [norm_nonneg q]
      simpa [hB] using this)
    have h3 := strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1) h1 fun s hs => by
      rw [interior_Icc] at hs
      obtain ⟨h4, h5⟩ := h2 s hs
      have h6 := h _ h4 (by simp [hs.1.ne', hq0])
      have h7 : ((s • (q, (0 : ℝ))).1, -2 * (s • (q, (0 : ℝ))).2) = s • (q, (0 : ℝ)) := by simp
      rw [h7, map_smul, smul_eq_mul] at h6
      rw [h5]
      exact (mul_pos_iff_of_pos_left hs.1).1 h6
    simpa [h0] using h3 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos
  have hneg (x : ℝ) (hx0 : x ≠ 0) (hx : |x| < 1) : g (0, x) < 0 := by
    obtain ⟨h1, h2⟩ := hv (0, x) (by
      have : x ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one x).2 hx
      simpa [hB] using this)
    have h3 := strictAntiOn_of_deriv_neg (convex_Icc (0 : ℝ) 1) h1 fun s hs => by
      rw [interior_Icc] at hs
      obtain ⟨h4, h5⟩ := h2 s hs
      have h6 := h _ h4 (by simp [hs.1.ne', hx0])
      have h7 : ((s • ((0 : ℂ), x)).1, -2 * (s • ((0 : ℂ), x)).2) = (-2 * s) • ((0 : ℂ), x) := by
        simp [mul_assoc]
      rw [h7, map_smul, smul_eq_mul] at h6
      rw [h5]
      nlinarith [hs.1]
    simpa [h0] using h3 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos
  -- the far end of the lines
  have hsph (q : ℂ) (hq : q ∈ sphere (0 : ℂ) ε) : q ≠ 0 ∧ ‖q‖ < 1 := by
    rw [mem_sphere_zero_iff_norm] at hq
    exact ⟨norm_pos_iff.1 (hq ▸ hε), by linarith⟩
  have hax (q : ℂ) (hq : ‖q‖ < 1) : (q, (0 : ℝ)) ∈ B := by
    have : ‖q‖ ^ 2 < 1 := by nlinarith [norm_nonneg q]
    simpa [hB] using this
  obtain ⟨q₀, hq₀, hmin⟩ := (isCompact_sphere (0 : ℂ) ε).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hε.le) (f := fun q => g (q, 0))
    (hg.continuousOn.comp (by fun_prop) fun q hq => hax q (hsph q hq).2)
  have hc : 0 < g (q₀, 0) := hpos q₀ (hsph q₀ hq₀).1 (hsph q₀ hq₀).2
  obtain ⟨u₁, v₁, -, hv₁, hu, hv, h₁⟩ := generalized_tube_lemma (isCompact_sphere (0 : ℂ) ε)
    (isCompact_singleton (x := (0 : ℝ)))
    (hg.continuousOn.isOpen_inter_preimage hBo (isOpen_Ioi (a := g (q₀, 0) / 2))) (by
      rintro ⟨q, x⟩ ⟨hq, rfl⟩
      exact ⟨hax q (hsph q hq).2, (half_lt_self hc).trans_le (hmin hq)⟩)
  obtain ⟨η₁, hη₁, hv₁⟩ := Metric.isOpen_iff.1 hv₁ 0 (hv rfl)
  -- the near end of the lines
  have hε' (x : ℝ) (hx : x ∈ ({ε, -ε} : Set ℝ)) : |x| = ε := by
    rcases hx with rfl | rfl <;> simp [hε.le]
  obtain ⟨u₂, v₂, hu₂, -, hu', hv', h₂⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℂ))) (toFinite {ε, -ε}).isCompact
    (hg.continuousOn.isOpen_inter_preimage hBo (isOpen_Iio (a := 0))) (by
      rintro ⟨q, x⟩ ⟨rfl, hx⟩
      have hx := hε' x hx
      refine ⟨?_, hneg x (abs_pos.1 (hx ▸ hε)) (by linarith)⟩
      have : x ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one x).2 (by linarith)
      simpa [hB] using this)
  obtain ⟨η₂, hη₂, hu₂⟩ := Metric.isOpen_iff.1 hu₂ 0 (hu' rfl)
  refine ⟨min (η₁ * ε ^ 2) (min (ε * η₂ ^ 2) (ε ^ 3)), by positivity, g (q₀, 0) / 2, half_pos hc,
    fun u hu1 y hy t ht => ?_⟩
  obtain ⟨hy1, hy2, hy3⟩ : |y| < η₁ * ε ^ 2 ∧ |y| < ε * η₂ ^ 2 ∧ |y| < ε ^ 3 := by
    rwa [lt_min_iff, lt_min_iff] at hy
  have hn (R : ℝ) (hR : 0 ≤ R) : ‖(R : ℂ) * u‖ = R := by
    rw [norm_mul, hu1, mul_one, norm_real, Real.norm_of_nonneg hR]
  have htop : t < g (ε * u, y / ε ^ 2) := by
    refine ht.2.trans (h₁ ⟨hu ?_, hv₁ ?_⟩).2
    · rw [mem_sphere_zero_iff_norm, hn ε hε.le]
    · rwa [mem_ball_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hε 2),
        div_lt_iff₀ (pow_pos hε 2)]
  obtain ⟨R₀, hR₀, hyR₀, hlow⟩ : ∃ R₀ ∈ Ioc 0 ε, |y| ≤ ε * R₀ ^ 2 ∧ g (R₀ * u, y / R₀ ^ 2) < t := by
    rcases eq_or_ne y 0 with rfl | hy0
    · have h3 : Filter.Tendsto (fun R : ℝ => g (R * u, 0 / R ^ 2)) (𝓝[>] 0) (𝓝 0) := by
        have h4 := (hg.continuousOn.continuousAt (hBo.mem_nhds (by simp [hB]))).tendsto (x := 0)
        rw [h0] at h4
        refine (h4.comp ?_).mono_left nhdsWithin_le_nhds
        have h5 := (by fun_prop : Continuous fun R : ℝ => ((R : ℂ) * u, (0 : ℝ))).tendsto 0
        simp only [ofReal_zero, zero_mul] at h5
        simp only [zero_div]
        exact h5
      obtain ⟨R, h4, hR⟩ := ((h3.eventually_lt_const ht.1).and (Ioc_mem_nhdsGT hε)).exists
      exact ⟨R, hR, by rw [abs_zero]; positivity, h4⟩
    · have hy' := abs_pos.2 hy0
      have h3 : √(|y| / ε) ^ 2 = |y| / ε := Real.sq_sqrt (by positivity)
      have h4 : 0 < √(|y| / ε) := by positivity
      refine ⟨√(|y| / ε), ⟨h4, Real.sqrt_le_iff.2 ⟨hε.le, ?_⟩⟩, ?_,
        (h₂ ⟨hu₂ ?_, hv' ?_⟩).2.trans ht.1⟩
      · rw [div_le_iff₀ hε]
        exact hy3.le.trans_eq (by ring)
      · rw [h3, mul_div_cancel₀ _ hε.ne']
      · rw [mem_ball_zero_iff, hn _ h4.le, Real.sqrt_lt' hη₂, div_lt_iff₀' hε]
        exact hy2
      · rw [h3]
        rcases abs_choice y with h5 | h5 <;> rw [h5]
        · left
          field_simp
        · right
          rw [mem_singleton_iff]
          field_simp
  have hcont : ContinuousOn (fun R : ℝ => g (R * u, y / R ^ 2)) (Icc R₀ ε) := by
    refine hg.continuousOn.comp (ContinuousOn.prodMk (by fun_prop) (continuousOn_const.div
      (by fun_prop) fun R hR => (pow_pos (hR₀.1.trans_le hR.1) 2).ne')) fun R hR => ?_
    have hR0 := hR₀.1.trans_le hR.1
    have h3 : |y / R ^ 2| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (pow_pos hR0 2), div_le_iff₀ (pow_pos hR0 2)]
      calc |y| ≤ ε * R₀ ^ 2 := hyR₀
        _ ≤ 1 / 2 * R ^ 2 := by
          gcongr
          · exact hR₀.1.le
          · exact hR.1
    change ‖(R : ℂ) * u‖ ^ 2 + (y / R ^ 2) ^ 2 < 1
    rw [hn R hR0.le, ← sq_abs (y / R ^ 2)]
    have := hR.2
    have := abs_nonneg (y / R ^ 2)
    nlinarith
  obtain ⟨R, hR, hRt⟩ := intermediate_value_Icc hR₀.2 hcont ⟨hlow.le, htop.le⟩
  refine ⟨R, ⟨hR₀.1.trans_le hR.1, hR.2⟩, hyR₀.trans ?_, hRt⟩
  have := hR₀.1.le
  gcongr
  exact hR.1

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w : ℝ}
  {F : PlugField o ι a b c thin T L}

/-- Near the zeros the pages through a neighbourhood of the curve run in the flat balls. -/
theorem PlugField.HasCollar.exists_page_eq_near (hD : IsPlugDiagram a b c T) {C : Set S} {P : ℂ → S}
    {δ R₀ : ℝ} {j : Fin g ⊕ Fin g}
    (h : F.HasCollar (zeroSign j) w δ R₀ (Sum.elim F.lower F.upper j) C P) (hw : 0 < w) (hδ : 0 < δ)
    (hR₀ : 0 < R₀) {τ : ℂ × ℝ → ℝ} (hτ : ContDiffOn ℝ ∞ τ (Sum.elim F.lower F.upper j).source)
    (hτ0 : τ 0 = (3 - zeroSign j) / 2)
    (hτF : ∀ p ∈ (Sum.elim F.lower F.upper j).source,
      F.winding (Sum.elim F.lower F.upper j p) = exp (2 * π / T * (τ p * I)) ∧
      (p ≠ 0 → 0 < zeroSign j * fderiv ℝ τ p (p.1, -2 * p.2))) {r : ℝ} (hr : 0 < r) :
    ∃ δ₁ > 0, ∃ c > 0, ∀ z : ℂ, |z.im| < δ₁ → ∀ t ∈ Ioo 0 c, ∃ R > 0,
      let q := flatPoint (zeroSign j) F.scale w R z
      q ∈ (Sum.elim F.lower F.upper j).source ∧ ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r ^ 2 ∧
        τ q = (3 - zeroSign j) / 2 + zeroSign j * t ∧ (P z, τ q) ∈ F.page.source ∧
          F.page (P z, τ q) = Sum.elim F.lower F.upper j q := by
  have hσ : zeroSign j = 1 ∨ zeroSign j = -1 := by cases j <;> simp [zeroSign]
  have hf := F.isFlatZero j
  generalize Sum.elim F.lower F.upper j = f at *
  generalize zeroSign j = σ at *
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> simp
  have hρ := F.scale_pos
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = w / (π * F.scale ^ 2) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]
    positivity
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (min (1 / 2) (r / 2)) (min R₀ (κ * (δ / 2))) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    positivity
  obtain ⟨⟨hε1, hε2⟩, hε3, hε4⟩ : (ε ≤ 1 / 2 ∧ ε ≤ r / 2) ∧ ε ≤ R₀ ∧ ε ≤ κ * (δ / 2) := by
    rw [← le_min_iff, ← le_min_iff, ← le_min_iff, hε]
  obtain ⟨δ', hδ', c', hc', h1⟩ := exists_saddlePoint_eq (g := fun p => σ * (τ p - τ 0))
    (by
      rw [← hf.source_eq]
      exact contDiffOn_const.mul (hτ.sub contDiffOn_const)) (by simp) (fun p hp hp0 => by
      have hp' : p ∈ f.source := hf.source_eq ▸ hp
      have h1 := ((hτ.differentiableOn (by simp)).differentiableAt
        (f.open_source.mem_nhds hp')).hasFDerivAt
      rw [((h1.sub_const (τ 0)).const_mul σ).fderiv]
      exact (hτF p hp').2 hp0) hε0 hε1
  refine ⟨δ' / κ, by positivity, min c' (1 / 8), by positivity, fun z hz t ht => ?_⟩
  have hu : ‖exp (2 * π * z.re / w * I)‖ = 1 := by
    rw [show (2 * π * z.re / w * I : ℂ) = (2 * π * z.re / w : ℝ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  have hy : |σ * w * z.im / (π * F.scale ^ 2)| = κ * |z.im| := by
    rw [mul_assoc, mul_div_assoc, abs_mul, hσ1, one_mul, mul_div_right_comm, ← hκ, abs_mul,
      abs_of_pos hκ0]
  obtain ⟨R, hR, hyR, hRt⟩ := h1 _ hu (σ * w * z.im / (π * F.scale ^ 2))
    (by rwa [hy, ← lt_div_iff₀' hκ0]) t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  rw [← flatPoint_eq] at hRt
  have hR0 := hR.1
  rw [hy] at hyR
  obtain ⟨h2, t', h3, h4⟩ := h.exists_page_eq z R hR0 (hR.2.trans hε3) (by
    have h2 : κ * |z.im| ≤ κ * (δ / 2 * R ^ 2) := hyR.trans (by
      rw [← mul_assoc]
      gcongr)
    have h3 := le_of_mul_le_mul_left h2 hκ0
    have h4 : 0 < δ * R ^ 2 := by positivity
    linarith)
  have h5 : τ (flatPoint σ F.scale w R z) = (3 - σ) / 2 + σ * t := by
    rw [← hτ0, ← hRt, ← mul_assoc, hσ2, one_mul, add_sub_cancel]
  -- the time on the page
  have h6 : t' = τ (flatPoint σ F.scale w R z) := by
    refine eq_of_exp_eq (T := T) (by linarith [hD.lt]) (h := F.height (P z)) (h' := 0) ?_ ?_
    · have h7 := h3
      rw [F.page_source] at h7
      obtain ⟨h8, h9⟩ := h7.2.1
      have h10 := ht.2.trans_le (min_le_right _ _)
      rw [h5, abs_lt]
      rcases hσ with rfl | rfl <;> constructor <;> linarith [hD.lt, ht.1]
    · rw [← F.winding_page _ h3, h4, (hτF _ h2).1, ofReal_zero, zero_add]
  rw [h6] at h3 h4
  refine ⟨R, hR0, h2, ?_, h5, h3, h4⟩
  have h7 : κ * |z.im| / R ^ 2 ≤ ε := (div_le_iff₀ (by positivity)).2 hyR
  have h8 : 0 ≤ κ * |z.im| / R ^ 2 := by positivity
  rw [flatPoint_eq, saddlePoint, norm_mul, hu, mul_one, norm_real, Real.norm_of_nonneg hR0.le,
    ← sq_abs (_ / _), abs_div, hy, abs_of_pos (pow_pos hR0 2)]
  nlinarith [hR.2]

end SeibergWitten.HeegaardPlug
