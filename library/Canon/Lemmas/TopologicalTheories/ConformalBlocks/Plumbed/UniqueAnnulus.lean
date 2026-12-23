/-
A diffeomorphism of an annulus which does not twist is isotopic to the identity.
-/
import Canon.Lemmas.BordismPresentation.Model.PlaneRigidity
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.UniqueOrigin

/-!
# Diffeomorphisms of an annulus without a twist

A diffeomorphism of the annulus `a < |z| < b` with compact support is extended by the identity to
the plane.  By Smale's theorem it ends an isotopy with compact support, which fixes a disc about
the origin when the image of a radius does not wind about the origin.  Powers of the radius carry
the support of this isotopy into the annulus.

## Main results

* `FarTopology.ConformalBlocks.isotopicToIdIn_annulus`: the diffeomorphism is isotopic to the
  identity inside the annulus.
-/

open Set Filter Function Metric Complex
open scoped ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

/-- A power of the radius, times a constant, changes the logarithm of the radius affinely. -/
theorem log_norm_radialPower (c d : ℝ) {z : ℂ} (hz : z ≠ 0) :
    Real.log ‖Real.exp (d + (c - 1) * Real.log ‖z‖) • z‖ = d + c * Real.log ‖z‖ := by
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.2 hz), Real.log_exp]
  ring

/-- The powers of the radius with reciprocal exponents undo each other. -/
theorem radialPower_radialPower {c c' d d' : ℝ} (hc : c' * c = 1) (hd : d' + c' * d = 0) (z : ℂ) :
    Real.exp (d' + (c' - 1) * Real.log ‖Real.exp (d + (c - 1) * Real.log ‖z‖) • z‖) •
      (Real.exp (d + (c - 1) * Real.log ‖z‖) • z) = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  rw [log_norm_radialPower c d hz, smul_smul, ← Real.exp_add,
    show d' + (c' - 1) * (d + c * Real.log ‖z‖) + (d + (c - 1) * Real.log ‖z‖) = 0 by
      linear_combination (Real.log ‖z‖) * hc + hd, Real.exp_zero, one_smul]

/-- An isotopy which fixes a disc about the origin, conjugated by powers of the radius which do
not shrink the disc, is smooth, and it moves only points whose logarithmic radius is the affine
image of one of a moved point. -/
theorem radialPower_conj {H : ℝ → ℂ → ℂ} (hH : ContDiff ℝ ∞ fun p : ℝ × ℂ => H p.1 p.2) {η : ℝ}
    (hη : 0 < η) (hfix : ∀ s z, ‖z‖ ≤ η → H s z = z) (hne : ∀ s z, z ≠ 0 → H s z ≠ 0)
    {μ c d : ℝ → ℝ} (hμ : ContDiff ℝ ∞ μ) (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d)
    (hpos : ∀ s, 0 < c s) (hbig : ∀ s, Real.log η ≤ c s * Real.log η + d s) :
    let F : ℝ → ℂ → ℂ := fun s z =>
      let x := Real.exp (-(d s) / c s + ((c s)⁻¹ - 1) * Real.log ‖z‖) • z
      Real.exp (d s + (c s - 1) * Real.log ‖H (μ s) x‖) • H (μ s) x
    ContDiff ℝ ∞ (fun p : ℝ × ℂ => F p.1 p.2) ∧
      ∀ (s : ℝ) (z : ℂ), z = 0 ∨ (∀ x : ℂ, x ≠ 0 →
        c s * Real.log ‖x‖ + d s = Real.log ‖z‖ → H (μ s) x = x) → F s z = z := by
  intro F
  have hid : ∀ (s : ℝ) (z : ℂ), z = 0 ∨ (∀ x : ℂ, x ≠ 0 →
      c s * Real.log ‖x‖ + d s = Real.log ‖z‖ → H (μ s) x = x) → F s z = z := fun s z h => by
    rcases eq_or_ne z 0 with rfl | hz
    · simp [F, hfix _ 0 (by simpa using hη.le)]
    · simp only [F]
      rw [(h.resolve_left hz) _ (smul_ne_zero (Real.exp_pos _).ne' hz) (by
        rw [log_norm_radialPower _ _ hz]
        field_simp [(hpos s).ne']
        ring)]
      exact radialPower_radialPower (mul_inv_cancel₀ (hpos s).ne')
        (by field_simp [(hpos s).ne']; ring) z
  refine ⟨contDiff_iff_contDiffAt.2 fun p => ?_, hid⟩
  rcases lt_or_ge ‖p.2‖ η with hp | hp
  · refine contDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_norm.comp continuous_snd).continuousAt.eventually_lt
      continuousAt_const hp] with q hq
    refine hid q.1 q.2 ?_
    rcases eq_or_ne q.2 0 with h0 | h0
    · exact Or.inl h0
    refine Or.inr fun x hx he => hfix _ _ ((Real.log_le_log_iff (norm_pos_iff.2 hx) hη).1 ?_)
    have h2 : Real.log ‖q.2‖ < Real.log η := Real.log_lt_log (norm_pos_iff.2 h0) hq
    have h3 := hbig q.1
    by_contra h4
    nlinarith [mul_lt_mul_of_pos_left (not_le.1 h4) (hpos q.1)]
  · have hp0 : p.2 ≠ 0 := norm_ne_zero_iff.1 (hη.trans_le hp).ne'
    let x : ℝ × ℂ → ℂ := fun q =>
      Real.exp (-(d q.1) / c q.1 + ((c q.1)⁻¹ - 1) * Real.log ‖q.2‖) • q.2
    have hc' : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => c q.1) p := (hc.comp contDiff_fst).contDiffAt
    have hd' : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => d q.1) p := (hd.comp contDiff_fst).contDiffAt
    have hx : ContDiffAt ℝ ∞ x p :=
      ((hd'.neg.div hc' (hpos _).ne').add (((hc'.inv (hpos _).ne').sub contDiffAt_const).mul
        ((contDiffAt_snd.norm ℝ hp0).log (norm_ne_zero_iff.2 hp0)))).exp.smul contDiffAt_snd
    have hy : ContDiffAt ℝ ∞ (fun q => H (μ q.1) (x q)) p :=
      hH.contDiffAt.comp p ((hμ.comp contDiff_fst).contDiffAt.prodMk hx)
    have hy0 : H (μ p.1) (x p) ≠ 0 := hne _ _ (smul_ne_zero (Real.exp_pos _).ne' hp0)
    exact (hd'.add ((hc'.sub contDiffAt_const).mul
      ((hy.norm ℝ hy0).log (norm_ne_zero_iff.2 hy0)))).exp.smul hy

/-- An isotopy of the plane which fixes a disc about the origin and ends at a map which moves
only points of a closed ring may be pushed into every annulus about the ring. -/
theorem isotopicToIdIn_of_fixing_ball {H Hi : ℝ → ℂ → ℂ} {Ψ : ℂ → ℂ} {a a' b' b η R : ℝ}
    (hH : ContDiff ℝ ∞ fun p : ℝ × ℂ => H p.1 p.2)
    (hHi : ContDiff ℝ ∞ fun p : ℝ × ℂ => Hi p.1 p.2)
    (hinv : ∀ s z, Hi s (H s z) = z ∧ H s (Hi s z) = z)
    (hfix : ∀ s z, R ≤ ‖z‖ → H s z = z) (h0 : ∀ z, H 0 z = z) (h1 : ∀ z, H 1 z = Ψ z)
    (hη : 0 < η) (hball : ∀ s z, ‖z‖ ≤ η → H s z = z)
    (ha : 0 < a) (haa : a < a') (hab : a' ≤ b') (hbb : b' < b)
    (hΨ : ∀ z, ‖z‖ ≤ a' ∨ b' ≤ ‖z‖ → Ψ z = z) :
    BordismPresentation.IsotopicToIdIn {z | a < ‖z‖ ∧ ‖z‖ < b} Ψ := by
  obtain ⟨b'', hb', hb''⟩ := exists_between hbb
  have ha' : 0 < a' := ha.trans haa
  have hb''0 : 0 < b'' := by linarith
  set η₀ := min η a'
  set R₀ := max R b''
  have hη₀ : 0 < η₀ := lt_min hη ha'
  have hη₀a : η₀ ≤ a' := min_le_right _ _
  have hR₀b : b'' ≤ R₀ := le_max_right _ _
  set L₀ := Real.log η₀
  set L₁ := Real.log R₀
  set T₀ := Real.log a'
  set T₁ := Real.log b''
  have hT : T₀ < T₁ := Real.log_lt_log ha' (by linarith)
  have hL₀ : L₀ ≤ T₀ := Real.log_le_log hη₀ hη₀a
  have hL₁ : T₁ ≤ L₁ := Real.log_le_log hb''0 hR₀b
  set k := (T₁ - T₀) / (L₁ - L₀) with hk
  have hk0 : 0 < k := div_pos (by linarith) (by linarith)
  have hkL : k * L₁ + (T₀ - k * L₀) = T₁ := by
    have h : k * (L₁ - L₀) = T₁ - T₀ := div_mul_cancel₀ _ (by linarith : L₁ - L₀ ≠ 0)
    linarith
  let σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  let μ : ℝ → ℝ := fun s => σ (2 * s)
  let lam : ℝ → ℝ := fun s => σ (2 * s - 1)
  let c : ℝ → ℝ := fun s => (1 - lam s) * k + lam s
  let d : ℝ → ℝ := fun s => (1 - lam s) * (T₀ - k * L₀)
  have hμ : ContDiff ℝ ∞ μ := hσ.comp (contDiff_const.mul contDiff_id)
  have hlam : ContDiff ℝ ∞ lam := hσ.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hlI : ∀ s, 0 ≤ lam s ∧ lam s ≤ 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hc : ContDiff ℝ ∞ c := ((contDiff_const.sub hlam).mul contDiff_const).add hlam
  have hd : ContDiff ℝ ∞ d := (contDiff_const.sub hlam).mul contDiff_const
  have hpos : ∀ s, 0 < c s := fun s => by
    have h := hlI s
    rcases eq_or_lt_of_le h.1 with he | he
    · simpa [c, ← he] using hk0
    · simp only [c]
      nlinarith
  have hbig : ∀ s, Real.log η₀ ≤ c s * Real.log η₀ + d s := fun s => by
    have h := hlI s
    simp only [c, d]
    nlinarith
  have hne : ∀ {A B : ℝ → ℂ → ℂ}, (∀ s z, B s (A s z) = z) → (∀ s z, ‖z‖ ≤ η → B s z = z) →
      ∀ s z, z ≠ 0 → A s z ≠ 0 := fun {A B} hBA hB s z hz h => hz <| by
    rw [← hBA s z, h, hB s 0 (by simpa using hη.le)]
  have hballi : ∀ s z, ‖z‖ ≤ η → Hi s z = z := fun s z hz => by
    conv_lhs => rw [← hball s z hz, (hinv s z).1]
  have hfixi : ∀ {s z}, H s z = z → Hi s z = z := fun {s z} hz => by
    conv_lhs => rw [← hz, (hinv s z).1]
  obtain ⟨hF, hFid⟩ := radialPower_conj hH hη₀
    (fun s z hz => hball s z (hz.trans (min_le_left _ _)))
    (hne (fun s z => (hinv s z).1) hballi) hμ hc hd hpos hbig
  obtain ⟨hG, -⟩ := radialPower_conj hHi hη₀
    (fun s z hz => hballi s z (hz.trans (min_le_left _ _)))
    (hne (fun s z => (hinv s z).2) hball) hμ hc hd hpos hbig
  refine ⟨fun p => _, fun p => _, hF, hG, fun s z => ⟨?_, ?_⟩, fun z => ?_, fun z => ?_,
    closedBall 0 b'' \ ball 0 a', (isCompact_closedBall _ _).diff isOpen_ball,
    fun z hz => ?_, fun s z hz => ?_⟩
  · dsimp only
    rw [radialPower_radialPower (c := c s) (c' := (c s)⁻¹) (inv_mul_cancel₀ (hpos s).ne')
      (by field_simp [(hpos s).ne']; ring), (hinv _ _).1]
    exact radialPower_radialPower (mul_inv_cancel₀ (hpos s).ne')
      (by field_simp [(hpos s).ne']; ring) z
  · dsimp only
    rw [radialPower_radialPower (c := c s) (c' := (c s)⁻¹) (inv_mul_cancel₀ (hpos s).ne')
      (by field_simp [(hpos s).ne']; ring), (hinv _ _).2]
    exact radialPower_radialPower (mul_inv_cancel₀ (hpos s).ne')
      (by field_simp [(hpos s).ne']; ring) z
  · refine hFid 0 z (Or.inr fun x _ _ => ?_)
    simpa [μ, σ, Real.smoothTransition.zero] using h0 x
  · have hm : μ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have hl : lam 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    simp [hm, c, d, hl, h1]
  · rw [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt] at hz
    exact ⟨haa.trans_le hz.2, hz.1.trans_lt hb''⟩
  · refine hFid s z ?_
    rcases eq_or_ne z 0 with h | hz0
    · exact Or.inl h
    refine Or.inr fun x hx he => ?_
    rw [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_and_or, not_le,
      not_not] at hz
    have hout : c s * Real.log ‖x‖ + d s < T₀ ∨ T₁ < c s * Real.log ‖x‖ + d s := he ▸
      hz.elim (fun h => Or.inr (Real.log_lt_log hb''0 h))
        fun h => Or.inl (Real.log_lt_log (norm_pos_iff.2 hz0) h)
    have hlI' := hlI s
    by_cases hs : s ≤ 1 / 2
    · have hl : lam s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      simp only [c, d, hl, sub_zero, one_mul, add_zero] at hout
      rcases hout with h | h
      · refine hball _ _ ((le_trans ?_ (min_le_left _ a')))
        refine ((Real.log_lt_log_iff (norm_pos_iff.2 hx) hη₀).1 ?_).le
        by_contra h'
        nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 h') hk0.le]
      · refine hfix _ _ ((le_max_left R b'').trans ?_)
        refine ((Real.log_lt_log_iff (hb''0.trans_le hR₀b) (norm_pos_iff.2 hx)).1 ?_).le
        by_contra h'
        nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 h') hk0.le]
    · have hm : μ s = 1 := Real.smoothTransition.one_of_one_le (by linarith [not_le.1 hs])
      rw [hm, h1]
      refine hΨ x ?_
      by_contra h
      rw [not_or, not_le, not_le] at h
      have h2 : T₀ ≤ Real.log ‖x‖ := (Real.log_le_log ha' h.1.le)
      have h3 : Real.log ‖x‖ ≤ T₁ :=
        Real.log_le_log (norm_pos_iff.2 hx) (h.2.le.trans hb'.le)
      simp only [c, d] at hout
      have h4 : k * Real.log ‖x‖ + (T₀ - k * L₀) ≤ T₁ := by
        nlinarith [mul_le_mul_of_nonneg_left (h3.trans hL₁) hk0.le]
      have h5 : T₀ ≤ k * Real.log ‖x‖ + (T₀ - k * L₀) := by
        nlinarith [mul_le_mul_of_nonneg_left (hL₀.trans h2) hk0.le]
      rcases hout with h | h <;> nlinarith

/-- **A diffeomorphism of an annulus without a twist is isotopic to the identity inside it.**
It is the identity near the two circles, and the argument along the image of the positive radius
comes back to its first value. -/
theorem isotopicToIdIn_annulus {a a' b' b : ℝ} (ha : 0 < a) (haa : a < a') (hab : a' ≤ b')
    (hbb : b' < b) {Ψ Ψi : ℂ → ℂ} (hΨ : ContDiff ℝ ∞ Ψ) (hΨi : ContDiff ℝ ∞ Ψi)
    (hl : LeftInverse Ψi Ψ) (hfix : ∀ z, ‖z‖ ≤ a' ∨ b' ≤ ‖z‖ → Ψ z = z) {θ : ℝ → ℝ}
    (hθ : ContinuousOn θ (Icc a b)) (hθa : θ a = 0) (hθb : θ b = 0)
    (hΨθ : ∀ r ∈ Icc a b, Ψ r = ‖Ψ r‖ * exp (θ r * I)) :
    BordismPresentation.IsotopicToIdIn {z | a < ‖z‖ ∧ ‖z‖ < b} Ψ := by
  have ha' : 0 < a' := ha.trans haa
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), Ψ z = z :=
    eventually_of_mem (closedBall_mem_nhds 0 ha') fun z hz =>
      hfix z (Or.inl (mem_closedBall_zero_iff.1 hz))
  obtain ⟨G, Gi, hG, hGi, hl', hr', h0, h1, L, hL, hfixL⟩ :=
    BordismPresentation.PlaneSmale.exists_isotopy_to_compactlySupported hΨ hΨi hl
      (isCompact_closedBall (0 : ℂ) b') fun z hz =>
        hfix z (Or.inr (le_of_not_ge fun h => hz (mem_closedBall_zero_iff.2 h)))
  obtain ⟨R, hR⟩ := hL.isBounded.subset_ball 0
  obtain ⟨G₁, Gi₁, R₁, hG₁, hGi₁, hinv₁, hfix₁, h0₁, h1₁, horig₁⟩ :=
    exists_isotopy_fixing_origin hG hGi (fun s z => ⟨hl' s z, hr' s z⟩)
      (fun s z hz => hfixL s z fun h => (mem_ball_zero_iff.1 (hR h)).not_ge hz) h0
      (fun z => congrFun h1 z) hnear.self_of_nhds
  have hle : a ≤ b := by linarith
  let θ' : ℝ → ℝ := fun r => θ (max a (min b r))
  have hmem : ∀ r, max a (min b r) ∈ Icc a b := fun r =>
    ⟨le_max_left _ _, max_le hle (min_le_left _ _)⟩
  have hθ' : Continuous θ' :=
    hθ.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hmem
  have hθb' : ∀ r, b ≤ r → θ' r = 0 := fun r hr => by
    simp [θ', min_eq_left hr, max_eq_right hle, hθb]
  have hθΨ : ∀ r : ℝ, 0 < r → Ψ r = ‖Ψ r‖ * exp (θ' r * I) := fun r hr => by
    rcases le_or_gt r a with h | h
    · have : θ' r = 0 := by simp [θ', min_eq_right (h.trans hle), max_eq_left h, hθa]
      rw [this, hfix r (Or.inl (by simp [abs_of_pos hr]; linarith))]
      simp [abs_of_pos hr]
    rcases le_or_gt b r with h' | h'
    · rw [hθb' r h', hfix r (Or.inr (by simp [abs_of_pos hr]; linarith))]
      simp [abs_of_pos hr]
    · simpa [θ', min_eq_right h'.le, max_eq_right h.le] using hΨθ r ⟨h.le, h'.le⟩
  have hd : fderiv ℝ Ψ 0 = ContinuousLinearMap.id ℝ ℂ := by
    rw [(show Ψ =ᶠ[𝓝 0] id from hnear).fderiv_eq, fderiv_id]
  obtain ⟨G₂, Gi₂, R₂, hG₂, hGi₂, hinv₂, hfix₂, h0₂, h1₂, horig₂, hd₂⟩ :=
    exists_isotopy_fderiv_eq_id hG₁ hGi₁ hinv₁ hfix₁ h0₁ h1₁ horig₁ hθ'
      (show θ' 0 = 0 by simp [θ', min_eq_right (ha.le.trans hle), max_eq_left ha.le, hθa])
      hθb' hθΨ hd
  obtain ⟨G₃, Gi₃, R₃, η, hη, hG₃, hGi₃, hinv₃, hfix₃, h0₃, h1₃, hball⟩ :=
    exists_isotopy_fixing_ball hG₂ hGi₂ hinv₂ hfix₂ h0₂ h1₂ horig₂ hd₂ hnear
  exact isotopicToIdIn_of_fixing_ball hG₃ hGi₃ hinv₃ hfix₃ h0₃ h1₃ hη hball ha haa hab hbb hfix

end FarTopology.ConformalBlocks

end
