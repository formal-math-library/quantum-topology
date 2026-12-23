import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Necklace
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.StandardBands

/-!
# The necklace of the standard surface

The ovals in the vertical plane of symmetry and the boundary circles in the horizontal one,
taken in turn, form a necklace of `2 * g + 2` circles on the standard surface of genus `g`. Its
four quarters are parametrised by the closed disc through the coordinate on a quarter and the
Cayley map.

## Main results

* `Canon.StandardSurface.exists_discModel`: the closed disc parametrises a quarter;
* `Canon.StandardSurface.exists_necklace`: the necklace.
-/

noncomputable section

open Set Filter Function Complex
open scoped Manifold Topology ContDiff Real

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g : ℕ}

/-- A point of the surface is known from its coordinates on the axis. -/
theorem eq_of_axis {p p' : Surface g} (hy : incl p 1 = 0) (hz : incl p 2 = 0)
    (hy' : incl p' 1 = 0) (hz' : incl p' 2 = 0) (hx : incl p 0 = incl p' 0) : p = p' := by
  refine isEmbedding_incl.injective ?_
  ext j
  fin_cases j <;> simp [hx, hy, hz, hy', hz']

/-- The extreme abscissae occur on the axis only. -/
theorem eq_zero_of_extreme {p : Surface g} (h : incl p 0 ^ 2 = (3 * (g : ℝ) + 2) ^ 2) :
    incl p 1 = 0 ∧ incl p 2 = 0 := by
  have hy : incl p 1 = 0 := by nlinarith [sq_add_sq_le p, sq_nonneg (incl p 1)]
  exact ⟨hy, (height_eq_zero_iff p).2 ⟨none, by simp [factor, hy, h]⟩⟩

/-- A closed quarter is parametrised by the closed disc, smoothly up to its edges. -/
theorem exists_discModel (q : Bool × Bool) :
    ∃ Φ : ℂ → Surface g, IsDiscModel Φ (openQuarter g q) (quarter g q) := by
  have : Nonempty (Surface g) := ⟨base g⟩
  set b := (q.1 == q.2)
  set R : ℝ := 3 * g + 2 with hR
  have hR0 : 0 < R := by positivity
  set F := quarterMap g b
  set K := quarter g q
  set χ : Surface g → ℂ := fun p =>
    if incl p 0 = R then 1 else if incl p 0 = -R then -1 else (F p - I) / (F p + I) with hχdef
  have hle : ∀ p : Surface g, -R ≤ incl p 0 ∧ incl p 0 ≤ R := fun p =>
    abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_add_sq_le p, sq_nonneg (incl p 1)]) hR0.le)
  have hdom : ∀ p : Surface g, incl p 0 ≠ R → incl p 0 ≠ -R → p ∈ quarterDomain g := fun p h h' =>
    abs_lt.2 ⟨(hle p).1.lt_of_ne' h', (hle p).2.lt_of_ne h⟩
  have hχ : ∀ p ∈ quarterDomain g, χ p = (F p - I) / (F p + I) := fun p hp => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (show |incl p 0| < R from hp)
    simp [hχdef, h2.ne, h1.ne']
  have him : ∀ p ∈ K, p ∈ quarterDomain g → 0 ≤ (F p).im := fun p hp hd => by
    by_cases h : p ∈ openQuarter g q
    · exact ((bijOn_quarterMap q).mapsTo h).le
    · refine ((im_quarterMap_eq_zero_iff b hd).2 (or_iff_not_imp_left.2 fun hy => ?_)).ge
      by_contra hz
      exact h ⟨hp.1.lt_of_ne' (mul_ne_zero (sign_ne_zero _) hy),
        hp.2.lt_of_ne' (mul_ne_zero (sign_ne_zero _) hz)⟩
  have hden : ∀ p ∈ K, p ∈ quarterDomain g → F p + I ≠ 0 := fun p hp hd e => by
    have := congrArg im e
    simp at this
    linarith [him p hp hd]
  have hcl : IsClosed K := (isClosed_le continuous_const (continuous_const.mul
    ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp isEmbedding_incl.continuous))).inter
      (isClosed_le continuous_const (continuous_const.mul
    ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp isEmbedding_incl.continuous)))
  have hK : IsCompact K := hcl.isCompact
  have hx0 : Continuous fun p : Surface g => incl p 0 :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous.comp isEmbedding_incl.continuous
  have hχc : ContinuousOn χ K := by
    intro p hp
    by_cases h : incl p 0 = R ∨ incl p 0 = -R
    · have hev : ∃ s : ℝ, s * s = 1 ∧ χ p = s ∧ incl p 0 = s * R ∧ ∀ x ∈ K, 0 < s * incl x 0 →
          ‖χ x - s‖ ≤ (R - s * incl x 0) / (s * incl x 0) := by
        rcases h with h | h
        · refine ⟨1, by norm_num, by simp [hχdef, h], by linarith, fun x hx hx0 => ?_⟩
          rw [one_mul] at hx0 ⊢
          by_cases hxR : incl x 0 = R
          · simp [hχdef, hxR]
          have hd := hdom x hxR (by linarith)
          have hr : ‖F x‖ - 1 ≤ ‖F x + I‖ := by
            simpa using norm_sub_le_norm_add (F x) I
          have hn : ‖F x‖ = axisRatio g (incl x 0) := norm_quarterMap b hd
          have hRx : 0 < R - incl x 0 := sub_pos.2 ((hle x).2.lt_of_ne hxR)
          have hr' : axisRatio g (incl x 0) - 1 = 2 * incl x 0 / (R - incl x 0) := by
            rw [axisRatio, ← hR]; field_simp; ring
          rw [hn, hr'] at hr
          rw [hχ x hd, ofReal_one, div_sub_one (hden x hx hd), norm_div,
            show F x - I - (F x + I) = -(2 * I) by ring, norm_neg, norm_mul, norm_I, mul_one,
            Complex.norm_two]
          calc 2 / ‖F x + I‖ ≤ 2 / (2 * incl x 0 / (R - incl x 0)) :=
                div_le_div_of_nonneg_left two_pos.le (by positivity) hr
            _ = _ := by field_simp
        · have hne : (-R : ℝ) ≠ R := by linarith
          refine ⟨-1, by norm_num, by simp [hχdef, h, hne], by linarith, fun x hx hx0 => ?_⟩
          by_cases hxR : incl x 0 = -R
          · simp [hχdef, hxR, hne]
          have hd := hdom x (by linarith) hxR
          have hr : 1 - ‖F x‖ ≤ ‖F x + I‖ := by
            simpa [add_comm] using norm_sub_le_norm_add I (F x)
          have hn : ‖F x‖ = axisRatio g (incl x 0) := norm_quarterMap b hd
          have hRx : 0 < R - incl x 0 := by linarith
          have hRx' : 0 < R + incl x 0 := by linarith [(hle x).1.lt_of_ne' hxR]
          have hr' : 1 - axisRatio g (incl x 0) = -2 * incl x 0 / (R - incl x 0) := by
            rw [axisRatio, ← hR]; field_simp; ring
          rw [hn, hr'] at hr
          rw [hχ x hd, show ((-1 : ℝ) : ℂ) = -1 by simp, sub_neg_eq_add,
            div_add_one (hden x hx hd), norm_div,
            show F x - I + (F x + I) = 2 * F x by ring, norm_mul, Complex.norm_two, hn, axisRatio,
            ← hR]
          have hpos : 0 < -2 * incl x 0 / (R - incl x 0) := div_pos (by linarith) hRx
          calc 2 * ((R + incl x 0) / (R - incl x 0)) / ‖F x + I‖
              ≤ 2 * ((R + incl x 0) / (R - incl x 0)) / (-2 * incl x 0 / (R - incl x 0)) :=
                div_le_div_of_nonneg_left (by positivity) hpos hr
            _ = _ := by
                have : incl x 0 ≠ 0 := by linarith
                field_simp
                ring
      obtain ⟨s, hs, hp0, hps, hb⟩ := hev
      have hsx : s * incl p 0 = R := by rw [hps, ← mul_assoc, hs, one_mul]
      show Tendsto χ (𝓝[K] p) (𝓝 (χ p))
      rw [hp0, tendsto_iff_norm_sub_tendsto_zero]
      have hlim : Tendsto (fun x => (R - s * incl x 0) / (s * incl x 0)) (𝓝[K] p) (𝓝 0) := by
        have : ContinuousAt (fun x => (R - s * incl x 0) / (s * incl x 0)) p :=
          (continuousAt_const.sub (hx0.const_mul s).continuousAt).div
            (hx0.const_mul s).continuousAt (by rw [hsx]; exact hR0.ne')
        have h' := this.tendsto.mono_left (nhdsWithin_le_nhds (s := K))
        simpa [hsx] using h'
      refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hlim
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((hx0.const_mul s).continuousAt.eventually (lt_mem_nhds (show (0 : ℝ) < s * incl p 0 by
          rw [hsx]; exact hR0)))] with x hx hx' using hb x hx hx'
    · rw [not_or] at h
      have hd := hdom p h.1 h.2
      have hc := ((contMDiffOn_quarterMap b).continuousOn.continuousAt
        (isOpen_quarterDomain.mem_nhds hd))
      refine (((hc.sub (continuousAt_const (y := I))).div (hc.add (continuousAt_const (y := I)))
        (hden p hp hd)).congr_of_eventuallyEq ?_).continuousWithinAt
      filter_upwards [isOpen_quarterDomain.mem_nhds hd] with x hx using hχ x hx
  have hne1 : ∀ p ∈ K, p ∈ quarterDomain g → χ p ≠ 1 ∧ χ p ≠ -1 := fun p hp hd => by
    rw [hχ p hd]
    refine ⟨fun e => ?_, fun e => ?_⟩ <;> rw [div_eq_iff (hden p hp hd)] at e
    · have := congrArg im e
      simp at this
      linarith
    · have h0 : F p = 0 := by linear_combination e / 2
      have := norm_quarterMap b hd
      rw [show quarterMap g b p = F p from rfl, h0, norm_zero] at this
      linarith [axisRatio_pos (show |incl p 0| < 3 * g + 2 from hd)]
  have hcases : ∀ p : Surface g,
      p ∈ quarterDomain g ∨ χ p = 1 ∧ incl p 0 = R ∨ χ p = -1 ∧ incl p 0 = -R := fun p => by
    by_cases h : incl p 0 = R
    · exact .inr (.inl ⟨by simp [hχdef, h], h⟩)
    by_cases h' : incl p 0 = -R
    · exact .inr (.inr ⟨by
        have : (-R : ℝ) ≠ R := by linarith
        simp [hχdef, h', this], h'⟩)
    exact .inl (hdom p h h')
  have hext : ∀ p p' : Surface g, incl p 0 = incl p' 0 → incl p 0 ^ 2 = R ^ 2 → p = p' :=
    fun p p' e h => by
      obtain ⟨hy, hz⟩ := eq_zero_of_extreme (hR ▸ h)
      obtain ⟨hy', hz'⟩ := eq_zero_of_extreme (p := p') (hR ▸ e ▸ h)
      exact eq_of_axis hy hz hy' hz' e
  have hinj : InjOn χ K := fun p hp p' hp' e => by
    rcases hcases p with hd | ⟨h1, hx⟩ | ⟨h1, hx⟩ <;>
      rcases hcases p' with hd' | ⟨h1', hx'⟩ | ⟨h1', hx'⟩
    · rw [hχ p hd, hχ p' hd', div_eq_div_iff (hden p hp hd) (hden p' hp' hd')] at e
      refine injOn_quarterMap q ⟨hp, hd⟩ ⟨hp', hd'⟩ ?_
      show F p = F p'
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero) (by linear_combination e)
    · exact absurd (e.trans h1') (hne1 p hp hd).1
    · exact absurd (e.trans h1') (hne1 p hp hd).2
    · exact absurd (e.symm.trans h1) (hne1 p' hp' hd').1
    · exact hext p p' (hx.trans hx'.symm) (by rw [hx])
    · rw [h1, h1'] at e; norm_num at e
    · exact absurd (e.symm.trans h1) (hne1 p' hp' hd').2
    · rw [h1, h1'] at e; norm_num at e
    · exact hext p p' (hx.trans hx'.symm) (by rw [hx]; ring)
  set κ : ℂ → ℂ := fun z => I * (1 + z) / (1 - z) with hκ
  have hκχ : ∀ z, z ≠ 1 → (κ z - I) / (κ z + I) = z := fun z hz => by
    have h : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 hz.symm
    have e1 : κ z + I = 2 * I / (1 - z) := by simp only [κ]; field_simp; ring
    have e2 : κ z - I = 2 * I * z / (1 - z) := by simp only [κ]; field_simp; ring
    rw [e1, e2]
    field_simp
  have hχκ : ∀ p ∈ K, p ∈ quarterDomain g → κ (χ p) = F p := fun p hp hd => by
    have h := hden p hp hd
    rw [hχ p hd]
    simp only [κ]
    rw [show 1 + (F p - I) / (F p + I) = 2 * F p / (F p + I) by field_simp; ring,
      show 1 - (F p - I) / (F p + I) = 2 * I / (F p + I) by field_simp; ring]
    field_simp
  have hball : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∃ p ∈ openQuarter g q, χ p = z := fun z hz => by
    rw [mem_ball_zero_iff] at hz
    have hz1 : z ≠ 1 := fun e => by simp [e] at hz
    have hzi : 0 < (κ z).im := by
      have hn : normSq z < 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
      have e : (κ z).im = (1 - normSq z) / normSq (1 - z) := by
        simp [κ, div_im, normSq_apply]
        ring
      rw [e]
      exact div_pos (by linarith) (normSq_pos.2 (sub_ne_zero.2 hz1.symm))
    obtain ⟨p, hp, hpF⟩ := (bijOn_quarterMap q).surjOn hzi
    refine ⟨p, hp, ?_⟩
    rw [hχ p (openQuarter_subset_quarterDomain q hp), show F p = κ z from hpF, hκχ z hz1]
  have hmaps : MapsTo χ K (Metric.closedBall 0 1) := fun p hp => by
    rw [mem_closedBall_zero_iff]
    rcases hcases p with hd | ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [hχ p hd, norm_div, div_le_one (norm_pos_iff.2 (hden p hp hd)),
        ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
      simp [normSq_apply]
      nlinarith [him p hp hd]
    all_goals simp [h1]
  have himage : χ '' K = Metric.closedBall 0 1 := by
    refine Subset.antisymm (image_subset_iff.2 hmaps) ?_
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact closure_minimal (fun z hz => by
      obtain ⟨p, hp, rfl⟩ := hball z hz
      exact ⟨p, openQuarter_subset_quarter q hp, rfl⟩) (hK.image_of_continuousOn hχc).isClosed
  set M : ℂ → Surface g := invFunOn χ K
  have hM : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, M z ∈ K ∧ χ (M z) = z := fun z hz =>
    ⟨invFunOn_mem (himage.symm ▸ hz : z ∈ χ '' K), invFunOn_eq (himage.symm ▸ hz : z ∈ χ '' K)⟩
  have hMinv : ∀ p ∈ K, M (χ p) = p := hinj.leftInvOn_invFunOn
  have hMc : ContinuousOn M (Metric.closedBall 0 1) := continuousOn_iff_isClosed.2 fun C hC =>
    ⟨χ '' (C ∩ K), ((hK.inter_left hC).image_of_continuousOn
      (hχc.mono inter_subset_right)).isClosed, by
      ext z
      constructor
      · rintro ⟨hzC, hz⟩
        exact ⟨⟨M z, ⟨hzC, (hM z hz).1⟩, (hM z hz).2⟩, hz⟩
      · rintro ⟨⟨p, ⟨hpC, hpK⟩, rfl⟩, hz⟩
        exact ⟨show M (χ p) ∈ C by rw [hMinv p hpK]; exact hpC, hz⟩⟩
  have hMball : M '' Metric.ball 0 1 = openQuarter g q := by
    refine Subset.antisymm (image_subset_iff.2 fun z hz => ?_) fun p hp => ?_
    · obtain ⟨p, hp, rfl⟩ := hball z hz
      show M (χ p) ∈ openQuarter g q
      rwa [hMinv p (openQuarter_subset_quarter q hp)]
    · refine ⟨χ p, ?_, hMinv p (openQuarter_subset_quarter q hp)⟩
      have hd := openQuarter_subset_quarterDomain q hp
      have hK' := openQuarter_subset_quarter q hp
      rw [mem_ball_zero_iff, hχ p hd, norm_div, div_lt_one (norm_pos_iff.2 (hden p hK' hd)),
        ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
      have : 0 < (F p).im := (bijOn_quarterMap q).mapsTo hp
      simp [normSq_apply]
      nlinarith
  have hin : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ∃ G : ℂ → Surface g,
      ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ G ζ ∧ Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) G ζ) ∧ G =ᶠ[𝓝 ζ] M := by
    intro ζ hz
    have hζ := Metric.ball_subset_closedBall hz
    have hd : M ζ ∈ quarterDomain g :=
      openQuarter_subset_quarterDomain q (hMball.subset (mem_image_of_mem M hz))
    have hyz : incl (M ζ) 1 ≠ 0 ∨ incl (M ζ) 2 ≠ 0 :=
      .inl fun e => by simpa [e] using (hMball.subset (mem_image_of_mem M hz)).1
    obtain ⟨hp, hχp⟩ := hM ζ hζ
    have hζ1 : ζ ≠ 1 := fun e => (hne1 _ hp hd).1 (hχp.trans e)
    have hl := isLocalDiffeomorphAt_quarterMap b hd hyz
    have hFp : F (M ζ) = κ ζ := by rw [← hχκ _ hp hd, hχp]
    have hcp : hl.localInverse (κ ζ) = M ζ := by
      rw [← hFp]; exact hl.localInverse_left_inv hl.localInverse_mem_target
    set G : ℂ → Surface g := hl.localInverse ∘ κ
    have hκs : ContDiffAt ℝ ∞ κ ζ := by
      have h : ContDiffAt ℂ ∞ κ ζ := (contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id)).div
        (contDiffAt_const.sub contDiffAt_id) (sub_ne_zero.2 hζ1.symm)
      exact h.restrict_scalars ℝ
    have hls : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ hl.localInverse (κ ζ) :=
      hFp ▸ hl.localInverse_contMDiffAt
    have hGs : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ G ζ := hls.comp ζ hκs.contMDiffAt
    have hGζ : G ζ = M ζ := hcp
    have hsrc : ∀ᶠ z in 𝓝 ζ, κ z ∈ hl.localInverse.source :=
      hκs.continuousAt.eventually_mem
        (hl.localInverse.open_source.mem_nhds (hFp ▸ hl.localInverse_mem_source))
    refine ⟨G, hGs, ?_, ?_⟩
    · have hFG : (F ∘ G) =ᶠ[𝓝 ζ] κ := hsrc.mono fun z hz => hl.localInverse_right_inv hz
      have hid : (fun w => (w - I) / (w + I)) ∘ κ =ᶠ[𝓝 ζ] id :=
        (isOpen_ne.mem_nhds hζ1 : {z : ℂ | z ≠ 1} ∈ 𝓝 ζ) |> fun h => Filter.eventually_of_mem h
          fun z hz => hκχ z hz
      have hne : κ ζ + I ≠ 0 := hFp ▸ hden _ hp hd
      have hcayC : DifferentiableAt ℂ (fun w : ℂ => (w - I) / (w + I)) (κ ζ) :=
        (differentiableAt_id.sub (differentiableAt_const _)).div
          (differentiableAt_id.add (differentiableAt_const _)) hne
      have hcay := hcayC.restrictScalars ℝ
      have hinjκ : Injective (fderiv ℝ κ ζ) := by
        have h := fderiv_comp ζ hcay (hκs.differentiableAt (by simp))
        rw [hid.fderiv_eq, fderiv_id] at h
        intro u v huv
        have := congrArg (fun L : ℂ →L[ℝ] ℂ => (L u, L v)) h
        simp only [ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.comp_apply,
          Prod.mk.injEq] at this
        rw [this.1, this.2, huv]
      have hc : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (F ∘ G) ζ =
          (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) F (G ζ)).comp (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) G ζ) :=
        mfderiv_comp ζ (by
          rw [hGζ]
          exact ((contMDiffOn_quarterMap b).contMDiffAt
            (isOpen_quarterDomain.mem_nhds hd)).mdifferentiableAt (by simp))
          (hGs.mdifferentiableAt (by simp))
      rw [hFG.mfderiv_eq, mfderiv_eq_fderiv] at hc
      have hinjG : Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) G ζ) := fun u v huv =>
        hinjκ ((DFunLike.congr_fun hc u).trans
          ((congrArg (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) F (G ζ)) huv).trans (DFunLike.congr_fun hc v).symm))
      exact ⟨hinjG, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (differential 𝓘(ℝ, ℂ) (𝓡 2) G ζ).toLinearMap)
        (by rw [finrank_euclideanSpace_fin, Complex.finrank_real_complex])).1 hinjG⟩
    · have hnhds : Metric.closedBall (0 : ℂ) 1 ∈ 𝓝 ζ :=
        mem_of_superset (Metric.isOpen_ball.mem_nhds hz) Metric.ball_subset_closedBall
      have hc := (hMc.continuousAt hnhds)
      filter_upwards [hc.eventually_mem
          (hl.localInverse.open_target.mem_nhds hl.localInverse_mem_target),
        hc.eventually_mem (isOpen_quarterDomain.mem_nhds hd), hnhds] with z h1 h2 hz
      show hl.localInverse (κ z) = M z
      conv_lhs => rw [← (hM z hz).2, hχκ _ (hM z hz).1 h2]
      exact hl.localInverse_left_inv h1
  refine ⟨M, hMc, fun z hz z' hz' e => by rw [← (hM z hz).2, ← (hM z' hz').2, e], hMball, ?_,
    fun z hz => ?_, fun z hz => ?_⟩
  · refine Subset.antisymm (image_subset_iff.2 fun z hz => (hM z hz).1) fun p hp =>
      ⟨χ p, hmaps hp, hMinv p hp⟩
  · obtain ⟨G, h1, -, h3⟩ := hin z hz
    exact (h1.congr_of_eventuallyEq h3.symm).contMDiffWithinAt
  · obtain ⟨G, -, h2, h3⟩ := hin z hz
    rwa [← h3.mfderiv_eq]

/-- The `k`th boundary circle along the necklace: the holes from the left and then the outer
circle. -/
def holeAt (g k : ℕ) : Option (Fin g) := if h : k < g then some ⟨k, h⟩ else none

/-- The standard surface of genus `g` has a necklace of `2 * g + 2` circles. -/
theorem exists_necklace (hg : 1 ≤ g) : Nonempty (Necklace (Surface g) (2 * g + 2)) := by
  choose Bm hBm hBmr hBms using fun k : Fin (g + 1) =>
    exists_meridianBand (g := g) (k := (k : ℕ)) (Nat.lt_succ_iff.1 k.2)
  choose Be hBe hBer hBes using exists_equatorBand (g := g)
  choose Φ hΦ using exists_discModel (g := g)
  have : NeZero (2 * g + 2) := ⟨by omega⟩
  let band : ZMod (2 * g + 2) → ℝ × ℝ → Surface g := fun j =>
    if j.val % 2 = 0 then Bm ⟨j.val / 2, by have := j.val_lt; omega⟩ else Be (holeAt g (j.val / 2))
  have hbm : ∀ k (hk : k < g + 1) (j : ZMod (2 * g + 2)), j.val = 2 * k →
      band j = Bm ⟨k, hk⟩ := fun k hk j hj => by
    simp only [band, hj]
    rw [if_pos (by omega)]
    congr 1
    exact Fin.ext (by simp)
  have hbe : ∀ k (j : ZMod (2 * g + 2)), j.val = 2 * k + 1 → band j = Be (holeAt g k) :=
    fun k j hj => by
      simp only [band, hj]
      rw [if_neg (by omega), show (2 * k + 1) / 2 = k by omega]
  have hjcases : ∀ j : ZMod (2 * g + 2), (∃ k < g + 1, j.val = 2 * k) ∨
      ∃ k < g + 1, j.val = 2 * k + 1 := fun j => by
    have := j.val_lt
    rcases Nat.mod_two_eq_zero_or_one j.val with h | h
    · exact .inl ⟨j.val / 2, by omega, by omega⟩
    · exact .inr ⟨j.val / 2, by omega, by omega⟩
  have hof : ∀ v < 2 * g + 2, ∃ j : ZMod (2 * g + 2), j.val = v := fun v hv =>
    ⟨(v : ZMod (2 * g + 2)), ZMod.val_cast_of_lt hv⟩
  have hadd : ∀ j : ZMod (2 * g + 2), (j + 1).val = (j.val + 1) % (2 * g + 2) := fun j => by
    rw [ZMod.val_add, ZMod.val_one'' (by omega)]
  have hhole : ∀ k k', k < g + 1 → k' < g + 1 → holeAt g k = holeAt g k' → k = k' := by
    intro k k' hk hk' h
    unfold holeAt at h
    split_ifs at h with h1 h2 <;> simp at h <;> omega
  -- the middle of a band
  have hm0 : ∀ k : Fin (g + 1), ∀ s, Bm k (s, 0) ∈ gap g k ∧ incl (Bm k (s, 0)) 1 = 0 := fun k s =>
    ⟨hBmr k ▸ mem_range_self _, sign_eq_zero_iff.1 (by rw [(hBms k s 0).1, sign_zero])⟩
  have he0 : ∀ l, ∀ s, Be l (s, 0) ∈ collar g l ∧ incl (Be l (s, 0)) 2 = 0 := fun l s =>
    ⟨hBer l ▸ mem_range_self _, sign_eq_zero_iff.1 (by rw [(hBes l s 0).1, sign_zero])⟩
  have hm1 : ∀ k : Fin (g + 1), ∀ s, Real.sin (2 * π * s) = 0 →
      incl (Bm k (s, 0)) 2 = 0 := fun k s hs =>
    sign_eq_zero_iff.1 (by rw [(hBms k s 0).2.1, hs, sign_zero])
  have he1 : ∀ l, ∀ s, Real.sin (2 * π * s) = 0 →
      incl (Be l (s, 0)) 1 = 0 := fun l s hs =>
    sign_eq_zero_iff.1 (by rw [(hBes l s 0).2.1, hs, sign_zero])
  have hsin0 : Real.sin (2 * π * 0) = 0 := by simp
  have hsin1 : Real.sin (2 * π * (1 / 2)) = 0 := by
    rw [show 2 * π * (1 / 2) = π by ring, Real.sin_pi]
  -- the abscissae of the vertices
  have hmr : ∀ k : Fin (g + 1), incl (Bm k (1 / 2, 0)) 0 = 3 * ((k : ℕ) : ℝ) + 2 := fun k => by
    obtain ⟨hp, hy⟩ := hm0 k (1 / 2)
    obtain ⟨l, hl⟩ := (height_eq_zero_iff _).1 (hm1 k (1 / 2) hsin1)
    have hs := (hBms k (1 / 2) 0).2.2
    rw [show 2 * π * (1 / 2) = π by ring, Real.cos_pi, sign_neg (by norm_num : (-1 : ℝ) < 0),
      sign_eq_neg_one_iff, gapCentre] at hs
    rcases axisPoint_cases (Nat.lt_succ_iff.1 k.2) hp hy hl with
      ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨i, -, -, h⟩ | ⟨i, -, -, h⟩
    · linarith [(g.cast_nonneg (α := ℝ)), ((k : ℕ).cast_nonneg (α := ℝ))]
    · exact h
    · exact h
    · linarith
  have hml : ∀ k : Fin (g + 1), incl (Bm k (0, 0)) 0 =
      if (k : ℕ) = 0 then -(3 * (g : ℝ) + 2) else 3 * ((k : ℕ) : ℝ) + 1 := fun k => by
    obtain ⟨hp, hy⟩ := hm0 k 0
    obtain ⟨l, hl⟩ := (height_eq_zero_iff _).1 (hm1 k 0 hsin0)
    have hs := (hBms k 0 0).2.2
    rw [mul_zero, Real.cos_zero, sign_pos one_pos, sign_eq_one_iff, gapCentre] at hs
    rcases axisPoint_cases (Nat.lt_succ_iff.1 k.2) hp hy hl with
      ⟨-, hk, h⟩ | ⟨-, -, h⟩ | ⟨i, -, -, h⟩ | ⟨i, -, hk, h⟩
    · rw [if_pos hk, h]
    · linarith
    · linarith
    · rw [if_neg (by omega), h]
  have hel : ∀ k < g + 1, incl (Be (holeAt g k) (0, 0)) 0 = 3 * (k : ℝ) + 2 ∧
      incl (Be (holeAt g k) (1 / 2, 0)) 0 =
        if k = g then -(3 * (g : ℝ) + 2) else 3 * (k : ℝ) + 4 := fun k hk => by
    have key : ∀ s, Real.sin (2 * π * s) = 0 →
        factor g (holeAt g k) (incl (Be (holeAt g k) (s, 0))) = 0 ∧
          incl (Be (holeAt g k) (s, 0)) 1 = 0 := fun s hs =>
      ⟨factor_eq_zero_of_mem_collar (he0 _ s).1 (he0 _ s).2, he1 _ s hs⟩
    obtain ⟨f0, y0⟩ := key 0 hsin0
    obtain ⟨f1, y1⟩ := key (1 / 2) hsin1
    have s0 := (hBes (holeAt g k) 0 0).2.2
    have s1 := (hBes (holeAt g k) (1 / 2) 0).2.2
    rw [mul_zero, Real.cos_zero, sign_pos one_pos, sign_eq_one_iff] at s0
    rw [show 2 * π * (1 / 2) = π by ring, Real.cos_pi, sign_neg (by norm_num : (-1 : ℝ) < 0),
      sign_eq_neg_one_iff] at s1
    by_cases h : k < g
    · simp only [holeAt, h, dif_pos] at f0 y0 f1 y1 s0 s1 ⊢
      simp [factor, y0, sub_eq_zero] at f0
      simp [factor, y1, sub_eq_zero, -one_div] at f1
      simp [side, centre, -one_div] at s0 s1
      rw [if_neg (by omega)]
      constructor
      · rcases f0 with e | e <;> linarith
      · rcases f1 with e | e <;> linarith
    · have hk' : k = g := by omega
      subst hk'
      simp only [holeAt, h, dif_neg, not_false_eq_true] at f0 y0 f1 y1 s0 s1 ⊢
      simp [factor, y0, sub_eq_zero] at f0
      simp [factor, y1, sub_eq_zero, -one_div] at f1
      simp [side, centre, -one_div] at s0 s1
      simp only [if_true]
      have := k.cast_nonneg (α := ℝ)
      constructor
      · rcases sq_eq_sq_iff_eq_or_eq_neg.1 f0 with e | e <;> linarith
      · rcases sq_eq_sq_iff_eq_or_eq_neg.1 f1 with e | e <;> linarith
  have hcross : ∀ (k k' : Fin (g + 1)) (i j : ZMod (2 * g + 2)), i.val = 2 * (k : ℕ) →
      j.val = 2 * (k' : ℕ) + 1 → ∀ s s', Bm k (s, 0) = Be (holeAt g k') (s', 0) →
      j = i + 1 ∨ i = j + 1 := by
    intro k k' i j hi hj s s' h
    obtain ⟨hp, hy⟩ := hm0 k s
    obtain ⟨hp', hz⟩ := he0 (holeAt g k') s'
    rw [← h] at hp' hz
    have hl := factor_eq_zero_of_mem_collar hp' hz
    have hk' := k'.2
    have hk := k.2
    rcases axisPoint_cases (Nat.lt_succ_iff.1 hk) hp hy hl with
      ⟨e, hk0, -⟩ | ⟨e, hk0, -⟩ | ⟨a, e, hk0, -⟩ | ⟨a, e, hk0, -⟩
    all_goals unfold holeAt at e; split_ifs at e with h'; simp at e
    · refine .inr (ZMod.val_injective _ ?_)
      rw [hadd, hi, hj, show 2 * (k' : ℕ) + 1 + 1 = 2 * g + 2 by omega, Nat.mod_self, hk0]
    · refine .inl (ZMod.val_injective _ ?_)
      rw [hadd, hi, hj, Nat.mod_eq_of_lt (by omega)]
      omega
    · subst e
      simp at hk0
      refine .inl (ZMod.val_injective _ ?_)
      rw [hadd, hi, hj, Nat.mod_eq_of_lt (by omega)]
      omega
    · subst e
      simp at hk0
      refine .inr (ZMod.val_injective _ ?_)
      rw [hadd, hi, hj, Nat.mod_eq_of_lt (by omega)]
      omega
  refine ⟨{
    four_le := by omega
    plane := fun j => decide (j.val % 2 = 1)
    plane_add_one := fun j => ?_
    band := band
    isAnnularBand := fun j => ?_
    band_half := fun j => ?_
    disjoint_of_plane_eq := fun i j hij h => ?_
    disjoint_of_ne := fun i j hij h1 h2 => ?_
    height := fun b => ⟨fun p => incl p (bif b then 2 else 1), ?_⟩
    height_eq_zero_iff := fun b p => ?_
    sign_height := fun i s t => ?_
    sign_height_not := fun i s t => ?_
    model := Φ
    isDiscModel := fun q => ?_ }⟩
  · have := j.val_lt
    rw [hadd]
    rcases Nat.mod_two_eq_zero_or_one j.val with h | h
    · simp [h, show (j.val + 1) % (2 * g + 2) % 2 = 1 by
        rw [Nat.mod_mod_of_dvd _ ⟨g + 1, by ring⟩]; omega]
    · simp [h, show (j.val + 1) % (2 * g + 2) % 2 = 0 by
        rw [Nat.mod_mod_of_dvd _ ⟨g + 1, by ring⟩]; omega]
  · rcases hjcases j with ⟨k, hk, hv⟩ | ⟨k, hk, hv⟩
    · rw [hbm k hk j hv]; exact hBm _
    · rw [hbe k j hv]; exact hBe _
  · rcases hjcases j with ⟨k, hk, hv⟩ | ⟨k, hk, hv⟩
    · rw [hbm k hk j hv, hbe k (j + 1) (by rw [hadd, hv, Nat.mod_eq_of_lt (by omega)])]
      exact eq_of_axis (hm0 _ _).2 (hm1 _ _ hsin1) (he1 _ _ hsin0) (he0 _ _).2
        (by rw [hmr, (hel k hk).1])
    · rcases Nat.lt_or_ge k g with hkg | hkg
      · rw [hbe k j hv, hbm (k + 1) (by omega) (j + 1)
          (by rw [hadd, hv, Nat.mod_eq_of_lt (by omega)]; ring)]
        refine eq_of_axis (he1 _ _ hsin1) (he0 _ _).2 (hm0 _ _).2 (hm1 _ _ hsin0) ?_
        rw [hml, (hel k hk).2, if_neg (by omega), if_neg (by simp)]
        push_cast
        ring
      · rw [hbe k j hv, hbm 0 (by omega) (j + 1)
          (by rw [hadd, hv, show 2 * k + 1 + 1 = 2 * g + 2 by omega, Nat.mod_self])]
        refine eq_of_axis (he1 _ _ hsin1) (he0 _ _).2 (hm0 _ _).2 (hm1 _ _ hsin0) ?_
        rw [hml, (hel k hk).2, if_pos (by omega), if_pos rfl]
  · refine disjoint_left.2 ?_
    rintro _ ⟨s, rfl⟩ ⟨s', h'⟩
    simp only [decide_eq_decide] at h
    rcases hjcases i with ⟨k, hk, hv⟩ | ⟨k, hk, hv⟩ <;>
      rcases hjcases j with ⟨k', hk', hv'⟩ | ⟨k', hk', hv'⟩
    · simp only [hbm k hk i hv, hbm k' hk' j hv'] at h'
      have := gap_unique (Nat.lt_succ_iff.1 hk) (Nat.lt_succ_iff.1 hk') (hm0 ⟨k, hk⟩ s).1
        (h' ▸ (hm0 ⟨k', hk'⟩ s').1)
      exact hij (ZMod.val_injective _ (by omega))
    · omega
    · omega
    · simp only [hbe k i hv, hbe k' j hv'] at h'
      have := hhole k k' hk hk' (collar_unique (he0 (holeAt g k) s).1
        (h' ▸ (he0 (holeAt g k') s').1))
      exact hij (ZMod.val_injective _ (by omega))
  · refine disjoint_left.2 ?_
    rintro _ ⟨s, rfl⟩ ⟨s', h'⟩
    rcases hjcases i with ⟨k, hk, hv⟩ | ⟨k, hk, hv⟩ <;>
      rcases hjcases j with ⟨k', hk', hv'⟩ | ⟨k', hk', hv'⟩
    · simp only [hbm k hk i hv, hbm k' hk' j hv'] at h'
      have := gap_unique (Nat.lt_succ_iff.1 hk) (Nat.lt_succ_iff.1 hk') (hm0 ⟨k, hk⟩ s).1
        (h' ▸ (hm0 ⟨k', hk'⟩ s').1)
      exact hij (ZMod.val_injective _ (by omega))
    · simp only [hbm k hk i hv, hbe k' j hv'] at h'
      exact (hcross ⟨k, hk⟩ ⟨k', hk'⟩ i j hv hv' s s' h'.symm).elim h1 h2
    · simp only [hbe k i hv, hbm k' hk' j hv'] at h'
      exact (hcross ⟨k', hk'⟩ ⟨k, hk⟩ j i hv' hv s' s h').elim h2 h1
    · simp only [hbe k i hv, hbe k' j hv'] at h'
      have := hhole k k' hk hk' (collar_unique (he0 (holeAt g k) s).1
        (h' ▸ (he0 (holeAt g k') s').1))
      exact hij (ZMod.val_injective _ (by omega))
  · exact (EuclideanSpace.proj (bif b then (2 : Fin 3) else 1)).continuous.comp
      isEmbedding_incl.continuous
  · show incl p (bif b then 2 else 1) = 0 ↔ _
    constructor
    · intro h
      cases b
      · obtain ⟨k, hk, hp⟩ := exists_mem_gap (p := p) (by simp [show incl p 1 = 0 from h])
        rw [← hBmr ⟨k, Nat.lt_succ_of_le hk⟩] at hp
        obtain ⟨⟨s, t⟩, rfl⟩ := hp
        have ht : t = 0 := sign_eq_zero_iff.1 (by
          rw [← (hBms _ s t).1, show incl (Bm _ (s, t)) 1 = 0 from h, sign_zero])
        obtain ⟨i, hi⟩ := hof (2 * k) (by omega)
        refine ⟨i, by simp [hi], s, ?_⟩
        rw [hbm k (by omega) i hi, ht]
      · obtain ⟨l, hp⟩ := exists_mem_collar (p := p) h
        rw [← hBer l] at hp
        obtain ⟨⟨s, t⟩, rfl⟩ := hp
        have ht : t = 0 := sign_eq_zero_iff.1 (by
          rw [← (hBes _ s t).1, show incl (Be l (s, t)) 2 = 0 from h, sign_zero])
        obtain ⟨k, hk, hkl⟩ : ∃ k < g + 1, holeAt g k = l := by
          cases l with
          | none => exact ⟨g, by omega, by simp [holeAt]⟩
          | some a => exact ⟨a, by omega, by simp [holeAt]⟩
        obtain ⟨i, hi⟩ := hof (2 * k + 1) (by omega)
        refine ⟨i, by simp [hi], s, ?_⟩
        rw [hbe k i hi, hkl, ht]
    · rintro ⟨i, rfl, s, rfl⟩
      rcases hjcases i with ⟨k, hk, hv⟩ | ⟨k, hk, hv⟩
      · simp only [hbm k hk i hv]
        simp [hv, (hm0 _ s).2]
      · simp only [hbe k i hv]
        simp [hv, (he0 _ s).2]
  · rcases hjcases i with ⟨k, hk, hv⟩ | ⟨k, hk, hv⟩
    · simp [hbm k hk i hv, hv, (hBms ⟨k, hk⟩ s t).1]
    · simp [hbe k i hv, hv, (hBes (holeAt g k) s t).1]
  · rcases hjcases i with ⟨k, hk, hv⟩ | ⟨k, hk, hv⟩
    · simp [hbm k hk i hv, hv, (hBms ⟨k, hk⟩ s t).2.1]
    · simp [hbe k i hv, hv, (hBes (holeAt g k) s t).2.1]
  · rcases q with ⟨a, b⟩
    convert hΦ (a, b) using 2 <;> cases a <;> cases b <;>
      ext p <;> simp [openQuarter, quarter, sign]

end Canon.StandardSurface

end
