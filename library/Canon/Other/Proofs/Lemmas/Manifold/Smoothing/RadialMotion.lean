import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Order.IntermediateValue

/-!
# Radial motions of the plane near the unit circle

A function on a thin band about the unit circle which is zero on the circle and increases along
each radius is made the radial coordinate there by a motion of the plane along the radii,
supported in a slightly wider band.

## Main results

* `Canon.Smoothing.exists_homeomorph_family`: a jointly continuous family of bijections of a
  proper space fixed off a ball is a family of homeomorphisms with jointly continuous inverses;
* `Canon.Smoothing.exists_radial_motion`: the motion.
-/

noncomputable section

open Set Filter Topology Metric Function

namespace Canon.Smoothing

/-- A jointly continuous family of bijections that move no point off a ball is a family of
homeomorphisms whose inverses are jointly continuous too. -/
theorem exists_homeomorph_family {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {f : ℝ → E → E} (hf : Continuous fun p : ℝ × E => f p.1 p.2) (hbij : ∀ τ, Bijective (f τ))
    {R : ℝ} (hfix : ∀ τ x, R < ‖x‖ → f τ x = x) :
    ∃ T : ℝ → E ≃ₜ E, (∀ τ x, T τ x = f τ x) ∧
      Continuous fun p : ℝ × E => (T p.1).symm p.2 := by
  let Q : ℝ × E ≃ ℝ × E := Equiv.ofBijective (fun p => (p.1, f p.1 p.2))
    ⟨fun p q h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      rw [← h1] at h2
      exact Prod.ext h1 ((hbij p.1).1 h2), fun p => by
      obtain ⟨x, hx⟩ := (hbij p.1).2 p.2
      exact ⟨(p.1, x), Prod.ext rfl hx⟩⟩
  have hQc : Continuous Q := continuous_fst.prodMk hf
  have hQp : IsProperMap Q := isProperMap_iff_isCompact_preimage.2 ⟨hQc, fun {K} hK => by
    obtain ⟨R', hR'⟩ := (hK.image continuous_snd).isBounded.subset_closedBall (0 : E)
    refine ((hK.image continuous_fst).prod
      (isCompact_closedBall (0 : E) (max R R'))).of_isClosed_subset
      (hK.isClosed.preimage hQc) fun p hp => ⟨⟨_, hp, rfl⟩, ?_⟩
    rw [mem_closedBall_zero_iff]
    by_contra! hbig
    have h := hR' ⟨_, hp, rfl⟩
    rw [show (Q p).2 = f p.1 p.2 from rfl, hfix _ _ ((le_max_left _ _).trans_lt hbig),
      mem_closedBall_zero_iff] at h
    exact ((le_max_right _ _).trans_lt hbig).not_ge h⟩
  let Qh := Q.toHomeomorphOfContinuousClosed hQc hQp.isClosedMap
  have hinv : Continuous fun p : ℝ × E => (Qh.symm p).2 :=
    continuous_snd.comp Qh.symm.continuous
  have hfst : ∀ p, (Qh.symm p).1 = p.1 := fun p => by
    conv_rhs => rw [← Qh.apply_symm_apply p]
    rfl
  have hsnd : ∀ τ y, f τ (Qh.symm (τ, y)).2 = y := fun τ y => by
    have h := congrArg Prod.snd (Qh.apply_symm_apply (τ, y))
    change f (Qh.symm (τ, y)).1 (Qh.symm (τ, y)).2 = y at h
    rwa [hfst] at h
  exact ⟨fun τ =>
    { toFun := f τ
      invFun := fun y => (Qh.symm (τ, y)).2
      left_inv := fun x => (hbij τ).1 (hsnd τ _)
      right_inv := hsnd τ
      continuous_toFun := hf.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := hinv.comp (continuous_const.prodMk continuous_id) },
    fun _ _ => rfl, hinv⟩

/-- The radial coordinate blended with a function `h`: it is `h` for `|t| ≤ s₀` and `t` for
`2 * s₀ ≤ |t|`. -/
private def blend (s₀ : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  max (min (h (max (-(2 * s₀)) (min (2 * s₀) t))) (max t (2 * (t + s₀)))) (min t (2 * (t - s₀)))

private theorem blend_spec {s₀ : ℝ} (hs : 0 < s₀) {h : ℝ → ℝ}
    (hmono : StrictMonoOn h (Icc (-(2 * s₀)) (2 * s₀))) (h0 : h 0 = 0)
    (hle : ∀ t ∈ Icc (-(2 * s₀)) (2 * s₀), |h t| ≤ |t| / 2) :
    StrictMono (blend s₀ h) ∧ (∀ t, |t| ≤ s₀ → blend s₀ h t = h t) ∧
      ∀ t, 2 * s₀ ≤ |t| → blend s₀ h t = t := by
  have hz : (0 : ℝ) ∈ Icc (-(2 * s₀)) (2 * s₀) := ⟨by linarith, by linarith⟩
  have hA : StrictMono fun t : ℝ => min t (2 * (t - s₀)) := fun a b hab =>
    min_lt_min hab (by linarith)
  have hB : StrictMono fun t : ℝ => max t (2 * (t + s₀)) := fun a b hab =>
    max_lt_max hab (by linarith)
  set k : ℝ → ℝ := fun t => h (max (-(2 * s₀)) (min (2 * s₀) t)) with hk
  have hkin : ∀ t ∈ Icc (-(2 * s₀)) (2 * s₀), k t = h t := fun t ht => by
    simp only [hk, min_eq_right ht.2, max_eq_right ht.1]
  have habove : ∀ t, 2 * s₀ ≤ t → blend s₀ h t = t := fun t ht => by
    have h1 := abs_le.1 (hle _ ⟨by linarith, le_rfl⟩)
    rw [abs_of_pos (show (0:ℝ) < 2 * s₀ by linarith)] at h1
    simp only [blend, min_eq_left ht, max_eq_right (show -(2 * s₀) ≤ 2 * s₀ by linarith),
      max_eq_right (show t ≤ 2 * (t + s₀) by linarith),
      min_eq_left (show t ≤ 2 * (t - s₀) by linarith)]
    exact max_eq_right ((min_le_left _ _).trans (by linarith [h1.2]))
  have hbelow : ∀ t, t ≤ -(2 * s₀) → blend s₀ h t = t := fun t ht => by
    have h1 := abs_le.1 (hle _ ⟨le_rfl, by linarith⟩)
    rw [abs_neg, abs_of_pos (show (0:ℝ) < 2 * s₀ by linarith)] at h1
    simp only [blend, min_eq_right (show t ≤ 2 * s₀ by linarith), max_eq_left ht,
      max_eq_left (show 2 * (t + s₀) ≤ t by linarith),
      min_eq_right (show 2 * (t - s₀) ≤ t by linarith)]
    rw [min_eq_right (by linarith [h1.1]), max_eq_left (by linarith)]
  have hin : StrictMonoOn (blend s₀ h) (Icc (-(2 * s₀)) (2 * s₀)) := fun a ha b hb hab => by
    show max (min (k a) _) _ < max (min (k b) _) _
    rw [hkin a ha, hkin b hb]
    exact max_lt_max (min_lt_min (hmono ha hb hab) (hB hab)) (hA hab)
  refine ⟨fun a b hab => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rcases le_or_gt b (-(2 * s₀)) with hb | hb
    · rwa [hbelow b hb, hbelow a (hab.le.trans hb)]
    rcases le_or_gt (2 * s₀) a with ha | ha
    · rwa [habove a ha, habove b (ha.trans hab.le)]
    -- compare through the two ends of the band
    set a' := max a (-(2 * s₀))
    set b' := min b (2 * s₀)
    have hab' : a' < b' := max_lt (lt_min hab ha) (lt_min hb (by linarith))
    have hm : blend s₀ h a' < blend s₀ h b' :=
      hin ⟨le_max_right _ _, max_le ha.le (by linarith)⟩
        ⟨le_min hb.le (by linarith), min_le_right _ _⟩ hab'
    have hl : blend s₀ h a ≤ blend s₀ h a' := by
      rcases le_total (-(2 * s₀)) a with h' | h'
      · rw [show a' = a from max_eq_left h']
      · rw [show a' = -(2 * s₀) from max_eq_right h', hbelow a h', hbelow _ le_rfl]
        exact h'
    have hr : blend s₀ h b' ≤ blend s₀ h b := by
      rcases le_total b (2 * s₀) with h' | h'
      · rw [show b' = b from min_eq_left h']
      · rw [show b' = 2 * s₀ from min_eq_right h', habove b h', habove _ le_rfl]
        exact h'
    linarith
  · obtain ⟨h1, h2⟩ := abs_le.1 ht
    have hmem : t ∈ Icc (-(2 * s₀)) (2 * s₀) := ⟨by linarith, by linarith⟩
    have hh := abs_le.1 (hle t hmem)
    show max (min (k t) _) _ = _
    rw [hkin t hmem, max_eq_right (show t ≤ 2 * (t + s₀) by linarith),
      min_eq_right (show 2 * (t - s₀) ≤ t by linarith)]
    rcases le_total 0 t with ht0 | ht0
    · have := h0 ▸ hmono.monotoneOn hz hmem ht0
      rw [abs_of_nonneg ht0] at hh
      rw [min_eq_left (by linarith [hh.2]), max_eq_left (by linarith [hh.1])]
    · have := h0 ▸ hmono.monotoneOn hmem hz ht0
      rw [abs_of_nonpos ht0] at hh
      rw [min_eq_left (by linarith [hh.2]), max_eq_left (by linarith [hh.1])]
  · rcases le_abs.1 ht with h' | h'
    · exact habove t h'
    · exact hbelow t (by linarith)

/-- A function `h` near the unit circle that increases along each radius from the value zero on
the circle and grows at most half as fast as the radius becomes the radial coordinate after a
motion of the plane along the radii. -/
theorem exists_radial_motion {h : ℂ → ℝ → ℝ} {s₀ : ℝ} (hs : 0 < s₀) (hs1 : 2 * s₀ < 1)
    (hc : ContinuousOn (fun p : ℂ × ℝ => h p.1 p.2) (sphere 0 1 ×ˢ Icc (-(2 * s₀)) (2 * s₀)))
    (hmono : ∀ θ : ℂ, ‖θ‖ = 1 → StrictMonoOn (h θ) (Icc (-(2 * s₀)) (2 * s₀)))
    (h0 : ∀ θ : ℂ, ‖θ‖ = 1 → h θ 0 = 0)
    (hle : ∀ θ : ℂ, ‖θ‖ = 1 → ∀ t ∈ Icc (-(2 * s₀)) (2 * s₀), |h θ t| ≤ |t| / 2) :
    ∃ P : ℝ → ℂ ≃ₜ ℂ, Continuous (fun p : ℝ × ℂ => P p.1 p.2) ∧
      Continuous (fun p : ℝ × ℂ => (P p.1).symm p.2) ∧ (∀ z, P 0 z = z) ∧
      (∀ τ z, 2 * s₀ ≤ |‖z‖ - 1| → P τ z = z) ∧
      ∀ θ : ℂ, ‖θ‖ = 1 → ∀ t, |t| ≤ s₀ → P 1 ((1 + t) • θ) = (1 + h θ t) • θ := by
  set ρ : ℂ → ℝ → ℝ := fun θ => blend s₀ (h θ) with hρ
  have hspec := fun θ hθ => blend_spec hs (hmono θ hθ) (h0 θ hθ) (hle θ hθ)
  let c : ℝ → ℝ := fun τ => max 0 (min 1 τ)
  have hc01 : ∀ τ, c τ ∈ Icc (0 : ℝ) 1 := fun τ =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let μ : ℝ → ℂ → ℝ → ℝ := fun τ θ t => (1 - c τ) * t + c τ * ρ θ t
  have hμmono : ∀ τ θ, ‖θ‖ = 1 → StrictMono (μ τ θ) := fun τ θ hθ a b hab => by
    have h1 := (hspec θ hθ).1 hab
    obtain ⟨h2, h3⟩ := hc01 τ
    show (1 - c τ) * a + c τ * ρ θ a < (1 - c τ) * b + c τ * ρ θ b
    rcases h2.eq_or_lt with h4 | h4
    · rw [← h4]; simpa using hab
    · have := mul_le_mul_of_nonneg_left hab.le (show 0 ≤ 1 - c τ by linarith)
      have := mul_lt_mul_of_pos_left h1 h4
      linarith
  have hμout : ∀ τ θ, ‖θ‖ = 1 → ∀ t, 2 * s₀ ≤ |t| → μ τ θ t = t := fun τ θ hθ t ht => by
    show (1 - c τ) * t + c τ * ρ θ t = t
    rw [show ρ θ t = t from (hspec θ hθ).2.2 t ht]
    ring
  let f : ℝ → ℂ → ℂ := fun τ z =>
    if z = 0 then 0 else (1 + μ τ ((‖z‖⁻¹ : ℝ) • z) (‖z‖ - 1)) • ((‖z‖⁻¹ : ℝ) • z)
  have hunit : ∀ z : ℂ, z ≠ 0 → ‖(‖z‖⁻¹ : ℝ) • z‖ = 1 := fun z hz => norm_smul_inv_norm hz
  have hpolar : ∀ τ (θ : ℂ) (t : ℝ), ‖θ‖ = 1 → -1 < t → f τ ((1 + t) • θ) = (1 + μ τ θ t) • θ :=
    fun τ θ t hθ ht => by
    have hn : ‖(1 + t) • θ‖ = 1 + t := by
      rw [norm_smul, hθ, mul_one, Real.norm_of_nonneg (by linarith)]
    have hne : (1 + t) • θ ≠ 0 := fun h => by
      rw [h, norm_zero] at hn
      linarith
    show (if _ then _ else _) = _
    rw [if_neg hne, hn, smul_smul _ (1 + t) θ, inv_mul_cancel₀ (by linarith), one_smul,
      show 1 + t - 1 = t by ring]
  have hdec : ∀ z : ℂ, z ≠ 0 →
      z = (1 + (‖z‖ - 1)) • ((‖z‖⁻¹ : ℝ) • z) := fun z hz => by
    rw [smul_smul, show 1 + (‖z‖ - 1) = ‖z‖ by ring, mul_inv_cancel₀ (norm_ne_zero_iff.2 hz),
      one_smul]
  have hout : ∀ τ z, 2 * s₀ ≤ |‖z‖ - 1| → f τ z = z := fun τ z hz => by
    rcases eq_or_ne z 0 with rfl | hz0
    · exact if_pos rfl
    show (if _ then _ else _) = _
    rw [if_neg hz0, hμout τ _ (hunit z hz0) _ hz, ← hdec z hz0]
  have hμpos : ∀ τ θ t, ‖θ‖ = 1 → -1 < t → -1 < μ τ θ t := fun τ θ t hθ ht => by
    have h := hμmono τ θ hθ ht
    rwa [hμout τ θ hθ (-1) (by rw [abs_neg, abs_one]; linarith)] at h
  have hfc : Continuous fun p : ℝ × ℂ => f p.1 p.2 := continuous_iff_continuousAt.2 fun p => by
    by_cases hp : p.2 = 0
    · refine (continuousAt_snd (p := p)).congr (EventuallyEq.symm ?_)
      filter_upwards [(isOpen_lt (continuous_snd.norm) continuous_const).mem_nhds
        (show ‖p.2‖ < 1 - 2 * s₀ by rw [hp, norm_zero]; linarith)] with q hq
      exact hout _ _ (le_abs.2 (Or.inr (by linarith [(hq : ‖q.2‖ < 1 - 2 * s₀)])))
    · have hU : IsOpen {q : ℝ × ℂ | q.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
      refine ContinuousAt.congr (f := fun q : ℝ × ℂ =>
        (1 + μ q.1 ((‖q.2‖⁻¹ : ℝ) • q.2) (‖q.2‖ - 1)) • ((‖q.2‖⁻¹ : ℝ) • q.2)) ?_
        (eventually_of_mem (hU.mem_nhds hp) fun q hq => (if_neg hq).symm)
      have hθc : ContinuousAt (fun q : ℝ × ℂ => (‖q.2‖⁻¹ : ℝ) • q.2) p :=
        ((continuous_snd.norm.continuousAt).inv₀ (norm_ne_zero_iff.2 hp)).smul continuousAt_snd
      have harg : ContinuousAt (fun q : ℝ × ℂ => (((‖q.2‖⁻¹ : ℝ) • q.2),
          max (-(2 * s₀)) (min (2 * s₀) (‖q.2‖ - 1)))) p :=
        hθc.prodMk (by fun_prop)
      have hkc : ContinuousAt (fun q : ℝ × ℂ => h ((‖q.2‖⁻¹ : ℝ) • q.2)
          (max (-(2 * s₀)) (min (2 * s₀) (‖q.2‖ - 1)))) p :=
        (hc.continuousWithinAt ⟨mem_sphere_zero_iff_norm.2 (hunit _ hp), le_max_left _ _,
          max_le (by linarith) (min_le_left _ _)⟩).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨harg, eventually_of_mem (hU.mem_nhds hp) fun q hq =>
            ⟨mem_sphere_zero_iff_norm.2 (hunit _ hq), le_max_left _ _,
              max_le (by linarith) (min_le_left _ _)⟩⟩)
      have htc : ContinuousAt (fun q : ℝ × ℂ => ‖q.2‖ - 1) p := by fun_prop
      have hcc : ContinuousAt (fun q : ℝ × ℂ => c q.1) p := by fun_prop
      exact (continuousAt_const.add (((continuousAt_const.sub hcc).mul htc).add (hcc.mul
        ((hkc.min (htc.max (continuousAt_const.mul (htc.add continuousAt_const)))).max
          (htc.min (continuousAt_const.mul (htc.sub continuousAt_const))))))).smul hθc
  have hbij : ∀ τ, Bijective (f τ) := fun τ => by
    refine ⟨fun z w hzw => ?_, fun w => ?_⟩
    · have hval : ∀ v : ℂ, v ≠ 0 → f τ v ≠ 0 ∧
          (‖f τ v‖⁻¹ : ℝ) • f τ v = (‖v‖⁻¹ : ℝ) • v ∧
          ‖f τ v‖ = 1 + μ τ ((‖v‖⁻¹ : ℝ) • v) (‖v‖ - 1) := fun v hv => by
        have hpos : 0 < 1 + μ τ ((‖v‖⁻¹ : ℝ) • v) (‖v‖ - 1) := by
          linarith [hμpos τ _ (‖v‖ - 1) (hunit v hv) (by linarith [norm_pos_iff.2 hv])]
        have he : f τ v = (1 + μ τ ((‖v‖⁻¹ : ℝ) • v) (‖v‖ - 1)) • ((‖v‖⁻¹ : ℝ) • v) := if_neg hv
        have hn : ‖f τ v‖ = 1 + μ τ ((‖v‖⁻¹ : ℝ) • v) (‖v‖ - 1) := by
          rw [he, norm_smul, hunit v hv, mul_one, Real.norm_of_nonneg hpos.le]
        refine ⟨fun h => ?_, ?_, hn⟩
        · rw [h, norm_zero] at hn
          linarith
        · rw [hn, he, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
      rcases eq_or_ne z 0 with rfl | hz
      · rcases eq_or_ne w 0 with rfl | hw
        · rfl
        · exact absurd (hzw.symm.trans (if_pos rfl)) (hval w hw).1
      rcases eq_or_ne w 0 with rfl | hw
      · exact absurd (hzw.trans (if_pos rfl)) (hval z hz).1
      obtain ⟨-, h1, h2⟩ := hval z hz
      obtain ⟨-, h3, h4⟩ := hval w hw
      rw [hzw, h3] at h1
      rw [hzw, h4, h1] at h2
      have := (hμmono τ _ (hunit z hz)).injective (by linarith :
        μ τ ((‖z‖⁻¹ : ℝ) • z) (‖w‖ - 1) = μ τ ((‖z‖⁻¹ : ℝ) • z) (‖z‖ - 1))
      rw [hdec z hz, hdec w hw, h1, this]
    · rcases eq_or_ne w 0 with rfl | hw
      · exact ⟨0, if_pos rfl⟩
      set θ := (‖w‖⁻¹ : ℝ) • w
      have hθ : ‖θ‖ = 1 := hunit w hw
      set u := ‖w‖ - 1
      have hu : -1 < u := by linarith [norm_pos_iff.2 hw]
      have hcont : ContinuousOn (μ τ θ) (Icc (-1) (max u 1)) := by
        have h' : ContinuousOn (fun t => h θ (max (-(2 * s₀)) (min (2 * s₀) t)))
            (Icc (-1) (max u 1)) :=
          hc.comp (f := fun t => (θ, max (-(2 * s₀)) (min (2 * s₀) t)))
            (by fun_prop) fun t _ => ⟨mem_sphere_zero_iff_norm.2 hθ, le_max_left _ _,
              max_le (by linarith) (min_le_left _ _)⟩
        exact fun x hx => (continuousWithinAt_const.mul continuousWithinAt_id).add
          (continuousWithinAt_const.mul (((h' x hx).min (continuousWithinAt_id.max
            (continuousWithinAt_const.mul
              (continuousWithinAt_id.add continuousWithinAt_const)))).max
              (continuousWithinAt_id.min (continuousWithinAt_const.mul
                (continuousWithinAt_id.sub continuousWithinAt_const)))))
      obtain ⟨t, ht, htu⟩ := intermediate_value_Icc (by linarith [le_max_right u 1]) hcont
        (show u ∈ Icc (μ τ θ (-1)) (μ τ θ (max u 1)) from
          ⟨by rw [hμout τ θ hθ (-1) (by rw [abs_neg, abs_one]; linarith)]; exact hu.le,
           by
            rw [hμout τ θ hθ (max u 1) (le_trans (by linarith [le_max_right u 1]) (le_abs_self _))]
            exact le_max_left _ _⟩)
      have ht' : -1 < t := ht.1.lt_of_ne fun h => by
        rw [← htu, ← h, hμout τ θ hθ (-1) (by rw [abs_neg, abs_one]; linarith)] at hu
        exact lt_irrefl _ hu
      exact ⟨(1 + t) • θ, by rw [hpolar τ θ t hθ ht', htu]; exact (hdec w hw).symm⟩
  obtain ⟨P, hP, hPinv⟩ := exists_homeomorph_family hfc hbij (R := 1 + 2 * s₀)
    fun τ z hz => hout τ z (le_abs.2 (Or.inl (by linarith)))
  refine ⟨P, by simpa only [hP] using hfc, hPinv, fun z => ?_, fun τ z hz => (hP τ z).trans
    (hout τ z hz), fun θ hθ t ht => ?_⟩
  · rw [hP]
    rcases eq_or_ne z 0 with rfl | hz
    · exact if_pos rfl
    show (if _ then _ else _) = _
    rw [if_neg hz]
    simp only [μ, c]
    simpa using (hdec z hz).symm
  · have hlt : -1 < t := by linarith [(abs_le.1 ht).1]
    rw [hP, hpolar 1 θ t hθ hlt]
    simp only [μ, c, hρ, (hspec θ hθ).2.1 t ht]
    norm_num

end Canon.Smoothing

end
