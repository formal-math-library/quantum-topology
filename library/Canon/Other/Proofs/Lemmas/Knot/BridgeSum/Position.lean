import Canon.Other.Proofs.Knot.BridgeNumber
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.CapNormalForm

/-!
# A minimal knot in cap normal form

A Morse knot with the fewest maxima is laid on its side, so that its height becomes the first
coordinate, and a highest point is made the only one and replaced by a round cap. No maximum is
gained.
-/

noncomputable section

open scoped ContDiff Topology
open Set Real Function Filter

namespace Canon.Knot

open CapMoves

/-- The rotation about the second axis, by the angle `φ` at time one. -/
def rollY (φ : ℝ) : AmbientIsotopy :=
  AmbientIsotopy.ofFlow
    (fun u p => !₂[cos (φ * u) * p 0 + sin (φ * u) * p 2, p 1,
      -(sin (φ * u) * p 0) + cos (φ * u) * p 2])
    (contDiff_euclidean.2 fun j => by fin_cases j <;> simp [uncurry] <;> fun_prop)
    (fun x => by ext j; fin_cases j <;> simp)
    (fun s t x => by ext j; fin_cases j <;> simp [mul_add, cos_add, sin_add] <;> ring)

lemma rollY_apply (φ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    (rollY φ).toFun 1 p =
      !₂[cos φ * p 0 + sin φ * p 2, p 1, -(sin φ * p 0) + cos φ * p 2] := by
  simp [rollY, AmbientIsotopy.ofFlow]

/-- The height of a knot and of the knot on its side: a quarter turn brings the third axis to the
first. -/
lemma curve_zero_rollY_quarter (K : Knot) (t : ℝ) :
    (K.move (rollY (π / 2))).curve t 0 = K.curve t 2 := by
  simp [move_curve_apply, rollY_apply]

/-- A Morse knot is one whose height has simple critical points. -/
lemma isMorse_iff (K : Knot) :
    K.1.IsMorse ↔ HasSimpleCriticalPoints fun t => K.curve t 2 := by
  refine ⟨fun h => ?_, fun h i => ?_⟩
  · have := h ⟨0, Nat.one_pos.trans_eq (K.2 : K.1.numComponents = 1).symm⟩
    exact this
  · rw [curve_apply]; exact h

/-- The maxima of a knot are the peaks of its height. -/
lemma numMaxima_eq_ncard_peaks (K : Knot) :
    K.numMaxima = (peaks fun t => K.curve t 2).ncard := by
  rw [ncard_peaks (f := fun t => K.curve t 2) (K.periodic_curve.comp fun p => p 2) 0, zero_add]
  rfl

/-- A point of largest first coordinate is brought to the origin, keeping the peaks. -/
lemma exists_highest_at_origin (K : Knot)
    (hM : HasSimpleCriticalPoints fun t => K.curve t 0) :
    ∃ K₀ : Knot, K.1.IsIsotopic K₀.1 ∧ (∀ j, K₀.curve 0 j = 0) ∧ 0 < deriv K₀.curve 0 1 ∧
      (∀ t, K₀.curve t 0 ≤ 0) ∧ HasSimpleCriticalPoints (fun t => K₀.curve t 0) ∧
      (peaks fun t => K₀.curve t 0).ncard = (peaks fun t => K.curve t 0).ncard := by
  obtain ⟨m, -, hm⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    (nonempty_Icc.2 zero_le_one) (K.contDiff_curve_apply 0).continuous.continuousOn
  have hmax : ∀ u, K.curve u 0 ≤ K.curve m 0 := fun u => by
    obtain ⟨v, hv, huv⟩ := K.periodic_curve.exists_mem_Ico₀ one_pos u
    rw [huv]; exact hm (Ico_subset_Icc_self hv)
  have hd0 : deriv K.curve m 0 = 0 := by
    rw [← (K.hasDerivAt_curve_apply m 0).deriv]
    exact IsLocalMax.deriv_eq_zero (Eventually.of_forall hmax)
  set w : ℂ := ⟨deriv K.curve m 1, deriv K.curve m 2⟩ with hw
  have hw0 : w ≠ 0 := fun h => K.deriv_curve_ne_zero m <| by
    ext j
    fin_cases j
    · simpa using hd0
    · simpa [hw] using congrArg Complex.re h
    · simpa [hw] using congrArg Complex.im h
  set φ := -w.arg
  set h := CircleReparam.shift m
  set K₀ := ((K.reparam h).move (translate (-K.curve m))).move (rotate φ) with hK₀
  have hcur : ∀ t, K₀.curve t = !₂[K.curve (t + m) 0 - K.curve m 0,
      cos φ * (K.curve (t + m) 1 - K.curve m 1) - sin φ * (K.curve (t + m) 2 - K.curve m 2),
      sin φ * (K.curve (t + m) 1 - K.curve m 1) + cos φ * (K.curve (t + m) 2 - K.curve m 2)] :=
    fun t => by
      simp [hK₀, h, move_curve_apply, reparam_curve, translate_apply, rotate_apply,
        CircleReparam.shift, sub_eq_add_neg]
  have e : (fun t => K₀.curve t 0) =
      fun t => 1 * ((fun s => K.curve s 0) ∘ h.toOrderIso) t + -K.curve m 0 := funext fun t => by
    rw [hcur]; simp [h, CircleReparam.shift, CircleReparam.toOrderIso, sub_eq_add_neg]
  have hper : Periodic (fun t => K.curve t 0) 1 := K.periodic_curve.comp fun p => p 0
  obtain ⟨hM', hP'⟩ := (hM.comp (K.contDiff_curve_apply 0) h.smooth h.deriv_pos).const_mul_add
    one_pos (-K.curve m 0)
  refine ⟨K₀, ((K.isIsotopic_reparam _).trans (Knot.isIsotopic_move _ _)).trans
    (Knot.isIsotopic_move _ _), fun j => by fin_cases j <;> simp [hcur], ?_, fun t => ?_,
    e ▸ hM', ?_⟩
  · have hp : ∀ j, HasDerivAt (fun t => K.curve (t + m) j - K.curve m j) (deriv K.curve m j) 0 :=
      fun j => by
        have h := HasDerivAt.comp_add_const 0 m
          (show HasDerivAt (fun s => K.curve s j) (deriv K.curve m j) (0 + m) by
            rw [zero_add]; exact K.hasDerivAt_curve_apply m j)
        exact h.sub_const _
    have hY := ((hp 1).const_mul (cos φ)).fun_sub ((hp 2).const_mul (sin φ))
    rw [(K₀.hasDerivAt_curve_apply 0 1).unique (by simpa [hcur] using hY)]
    have hpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have hn : (deriv K.curve m 1) ^ 2 + (deriv K.curve m 2) ^ 2 = ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hw]; ring
    have hcos : cos φ = deriv K.curve m 1 / ‖w‖ := by
      simp only [φ, cos_neg, Complex.cos_arg hw0]; rfl
    have hsin : sin φ = -(deriv K.curve m 2 / ‖w‖) := by
      simp only [φ, sin_neg, Complex.sin_arg]; rfl
    have : deriv K.curve m 1 / ‖w‖ * deriv K.curve m 1
        - -(deriv K.curve m 2 / ‖w‖) * deriv K.curve m 2 = ‖w‖ := by
      field_simp
      linarith
    rw [hcos, hsin]
    linarith
  · simpa [hcur] using hmax (t + m)
  · rw [e]
    exact (congrArg ncard hP').trans (ncard_peaks_comp hper h.toOrderIso h.map_add_one)

/-- A knot with a highest point at the origin is isotopic to one whose first coordinate has its
strict maximum there, with no new peak. -/
lemma exists_strictly_highest (K : Knot) (h0 : ∀ j, K.curve 0 j = 0)
    (hy : 0 < deriv K.curve 0 1) (hle : ∀ t, K.curve t 0 ≤ 0)
    (hM : HasSimpleCriticalPoints fun t => K.curve t 0) :
    ∃ K' : Knot, K.1.IsIsotopic K'.1 ∧ (∀ j, K'.curve 0 j = 0) ∧ 0 < deriv K'.curve 0 1 ∧
      (∀ t, |t| ≤ 1 / 2 → t ≠ 0 → K'.curve t 0 < 0) ∧
      HasSimpleCriticalPoints (fun t => K'.curve t 0) ∧
      (peaks fun t => K'.curve t 0).ncard ≤ (peaks fun t => K.curve t 0).ncard := by
  set x : ℝ → ℝ := fun t => K.curve t 0
  have hmax : IsLocalMax x 0 := Eventually.of_forall fun t => (hle t).trans_eq (h0 0).symm
  obtain ⟨hd, hdd⟩ := (hM.isLocalMax_iff (K.contDiff_curve_apply 0).continuous).1 hmax
  have hy'c : Continuous fun s => deriv K.curve s 1 := by
    have h := ((contDiff_infty_iff_deriv.1 (K.contDiff_curve_apply 1)).2).continuous
    rwa [funext fun s => (K.hasDerivAt_curve_apply s 1).deriv] at h
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1
    ((hy'c.continuousAt.eventually_const_lt hy).and (eventually_deriv_sign hdd hd))
  set a := min (r / 4) (1 / 8)
  have ha : 0 < a := lt_min (by linarith) (by norm_num)
  have ha8 : a ≤ 1 / 8 := min_le_right _ _
  have hwin : ∀ t, |t| ≤ 2 * a → 0 < deriv K.curve t 1 ∧
      (0 < t → deriv K.curve t 0 < 0) ∧ (t < 0 → 0 < deriv K.curve t 0) := fun t ht => by
    have h := hr' (show dist t 0 < r by
      rw [dist_zero_right, Real.norm_eq_abs]; linarith [min_le_left (r / 4) (1 / 8)])
    simp only [x, (K.hasDerivAt_curve_apply t 0).deriv] at h
    exact ⟨h.1, h.2⟩
  have hymono : StrictMonoOn (fun t => K.curve t 1) (Icc (-(2 * a)) (2 * a)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (K.contDiff_curve_apply 1).continuous.continuousOn
      fun t ht => by
        rw [(K.hasDerivAt_curve_apply t 1).deriv]
        exact (hwin t (abs_le.2 (interior_subset (s := Icc _ _) ht))).1
  have hxneg : ∀ t, |t| ≤ 2 * a → t ≠ 0 → K.curve t 0 < 0 := fun t ht ht0 => by
    have hb := abs_le.1 ht
    rcases ht0.lt_or_gt with h | h
    · have hmono : StrictMonoOn x (Icc (-(2 * a)) 0) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _)
          (K.contDiff_curve_apply 0).continuous.continuousOn fun s hs => by
            rw [interior_Icc] at hs
            rw [(K.hasDerivAt_curve_apply s 0).deriv]
            exact (hwin s (abs_le.2 ⟨hs.1.le, by linarith [hs.2]⟩)).2.2 hs.2
      exact (hmono ⟨hb.1, h.le⟩ (right_mem_Icc.2 (by linarith)) h).trans_eq (h0 0)
    · have hanti : StrictAntiOn x (Icc 0 (2 * a)) :=
        strictAntiOn_of_deriv_neg (convex_Icc _ _)
          (K.contDiff_curve_apply 0).continuous.continuousOn fun s hs => by
            rw [interior_Icc] at hs
            rw [(K.hasDerivAt_curve_apply s 0).deriv]
            exact (hwin s (abs_le.2 ⟨by linarith [hs.1], hs.2.le⟩)).2.1 hs.1
      exact (hanti (left_mem_Icc.2 (by linarith)) ⟨h.le, hb.2⟩ h).trans_eq (h0 0)
  obtain ⟨η, hη, hsep⟩ : ∃ η, 0 < η ∧ ∀ s t, |s| ≤ a → 2 * a ≤ |t| → |t| ≤ 1 / 2 →
      η ≤ ‖K.curve t - K.curve s‖ := by
    set S := Icc (-a) a ×ˢ (Icc (-(1 / 2)) (-(2 * a)) ∪ Icc (2 * a) (1 / 2))
    have hne : S.Nonempty :=
      ⟨(0, 2 * a), ⟨⟨by linarith, ha.le⟩, Or.inr ⟨le_rfl, by linarith⟩⟩⟩
    obtain ⟨⟨s₀, t₀⟩, ⟨hs₀, ht₀⟩, hle'⟩ :=
      (isCompact_Icc.prod (isCompact_Icc.union isCompact_Icc)).exists_isMinOn hne
        ((K.contDiff_curve.continuous.comp continuous_snd).sub
          (K.contDiff_curve.continuous.comp continuous_fst)).norm.continuousOn
    refine ⟨‖K.curve t₀ - K.curve s₀‖, norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_),
      fun s t hs ht ht' => hle' (a := (s, t)) ⟨abs_le.1 hs, ?_⟩⟩
    · obtain ⟨k, hk⟩ := unitAddCircle_coe_eq_iff.1 (K.coe_eq_of_curve_eq h)
      have hk0 : k ≠ 0 := fun e => by
        rw [e, Int.cast_zero, add_zero] at hk
        rcases ht₀ with h' | h' <;> linarith [hs₀.1, hs₀.2, h'.1, h'.2]
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      rw [show (k : ℝ) = s₀ - t₀ by linarith] at hk1
      rcases le_abs'.1 hk1 with hk2 | hk2 <;>
        rcases ht₀ with h' | h' <;> linarith [hs₀.1, hs₀.2, h'.1, h'.2]
    · rcases le_or_gt 0 t with h | h
      · exact Or.inr ⟨by rwa [abs_of_nonneg h] at ht, (abs_le.1 ht').2⟩
      · exact Or.inl ⟨(abs_le.1 ht').1, by rw [abs_of_neg h] at ht; linarith⟩
  set e₀ : EuclideanSpace ℝ (Fin 3) := !₂[η / 2, 0, 0]
  have hne₀ : ‖e₀‖ = η / 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [e₀, abs_of_pos hη, Real.sqrt_sq (show 0 ≤ η / 2 by positivity)]
  set d : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => bump (t / a) • e₀ with hd'
  have hdz : ∀ t, a ≤ |t| → d t = 0 := fun t ht => by
    simp [hd', bump_eq_zero (s := t / a) (by rw [abs_div, abs_of_pos ha, le_div_iff₀ ha]; linarith)]
  have hds : ContDiff ℝ ∞ d := (contDiff_bump.comp (contDiff_id.div_const a)).smul contDiff_const
  have hd1 : ∀ t, d t 1 = 0 := fun t => by simp [hd', e₀]
  have hdd1 : ∀ t, deriv d t 1 = 0 := fun t => by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
      (hds.differentiable (by simp) t).hasDerivAt
    have h' : HasDerivAt (fun u => d u 1) (deriv d t 1) t := h
    simp only [hd1] at h'
    exact h'.unique (hasDerivAt_const t 0)
  obtain ⟨K₁, hiso, hcur⟩ := K.exists_isIsotopic_window (b := a) (by linarith) hds hdz
    (fun u hu t ht h => by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
      simp [hdd1] at this
      linarith [(hwin t (by linarith)).1])
    (fun u hu s t hs ht h => by
      rcases le_or_gt |t| (2 * a) with hta | hta
      · refine hymono.injOn (abs_le.1 (by linarith)) (abs_le.1 hta) ?_
        have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
        simpa [hd1] using this
      · exfalso
        rw [hdz t (by linarith), smul_zero, add_zero] at h
        have h1 := hsep s t hs.le hta.le ht
        rw [← h, add_sub_cancel_left, hd', norm_smul, norm_smul, hne₀, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg hu.1, abs_of_nonneg (bump_nonneg _)] at h1
        have := mul_le_mul hu.2 (mul_le_of_le_one_left (by linarith : (0 : ℝ) ≤ η / 2)
          (bump_le_one (s / a))) (by have := bump_nonneg (s / a); positivity) zero_le_one
        linarith)
  set K' := K₁.move (translate (-e₀)) with hK'
  have hx' : ∀ t, |t| ≤ 1 / 2 → K'.curve t 0 = x t + η / 2 * (bump (t / a) - 1) := fun t ht => by
    rw [hK', move_curve_apply, translate_apply, hcur t ht]
    simp [hd', e₀, x]; ring
  have hd01 : deriv K'.curve 0 1 = deriv K.curve 0 1 := by
    refine (K'.hasDerivAt_curve_apply 0 1).unique
      ((K.hasDerivAt_curve_apply 0 1).congr_of_eventuallyEq ?_)
    filter_upwards [(continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually
      (eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with t ht
    rw [hK', move_curve_apply, translate_apply, hcur t ht]
    simp [hd', e₀]
  refine ⟨K', hiso.trans (Knot.isIsotopic_move _ _), fun j => ?_, hd01 ▸ hy, fun t ht ht0 => ?_, ?_⟩
  · rw [hK', move_curve_apply, translate_apply, hcur 0 (by norm_num)]
    simp [hd', bump_eq_one (s := 0) (by norm_num), h0 j]
  · rw [hx' t ht]
    have hb1 := bump_le_one (t / a)
    rcases le_or_gt |t| (2 * a) with hta | hta
    · have hlt : x t < 0 := hxneg t hta ht0
      nlinarith
    · rw [bump_eq_zero (s := t / a) (by rw [abs_div, abs_of_pos ha, le_div_iff₀ ha]; linarith)]
      have hle' : x t ≤ 0 := hle t
      linarith
  set G : ℝ → ℝ := fun t => 1 * x t + -(η / 2)
  obtain ⟨hMG, hPG⟩ := hM.const_mul_add one_pos (-(η / 2))
  have hGmax : IsLocalMax G 0 := by
    filter_upwards [hmax] with t ht
    simp only [G]; linarith
  have hev : ∀ t, |t| < 1 / 2 →
      (fun s => K'.curve s 0) =ᶠ[𝓝 t] fun s => x s + η / 2 * (bump (s / a) - 1) := fun t ht => by
    filter_upwards [continuous_abs.continuousAt.eventually_lt_const ht] with s hs
    exact hx' s hs.le
  have hbump : ∀ t, HasDerivAt (fun s => x s + η / 2 * (bump (s / a) - 1))
      (deriv K.curve t 0 + η / 2 * (deriv bump (t / a) / a)) t := fun t => by
    have h := ((contDiff_bump.differentiable (by simp) (t / a)).hasDerivAt).comp t
      ((hasDerivAt_id t).div_const a)
    exact (K.hasDerivAt_curve_apply t 0).fun_add
      ((((by simpa [comp_def, div_eq_mul_inv] using h :
        HasDerivAt (fun s => bump (s / a)) (deriv bump (t / a) / a) t)).sub_const 1).const_mul _)
  suffices hw : HasSimpleCriticalPoints (fun t => K'.curve t 0) ∧
      peaks (fun t => K'.curve t 0) ⊆ peaks G by
    obtain ⟨hM', hP'⟩ := hw
    exact ⟨hM', (ncard_le_ncard hP' (hMG.finite_peaks
      ((contDiff_const.mul (K.contDiff_curve_apply 0)).add contDiff_const)
      fun t => by simp [x, K.periodic_curve t])).trans (congrArg ncard hPG).le⟩
  refine hMG.window hGmax (K'.periodic_curve.comp fun p => p 0) (b := a) ?_
    (fun t ht ht0 => ?_) (fun t ht ht' => ?_)
  · have he : (fun s => K'.curve s 0) =ᶠ[𝓝 0] x := by
      filter_upwards [hev 0 (by norm_num), continuous_abs.continuousAt.eventually_lt_const
        (show |(0 : ℝ)| < a / 2 by rw [abs_zero]; positivity)] with s hs hs'
      rw [hs, bump_eq_one (by rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]; linarith)]
      simp
    rw [he.deriv.deriv_eq]
    exact hdd.ne
  · rw [(hev t (by linarith)).deriv_eq, (hbump t).deriv]
    have hA : deriv K.curve t 0 * t < 0 := by
      rcases ht0.lt_or_gt with h | h
      · exact mul_neg_of_pos_of_neg ((hwin t (by linarith)).2.2 h) h
      · exact mul_neg_of_neg_of_pos ((hwin t (by linarith)).2.1 h) h
    have hB : η / 2 * (deriv bump (t / a) / a) * t ≤ 0 := by
      rw [show η / 2 * (deriv bump (t / a) / a) * t = η / 2 * (deriv bump (t / a) * (t / a)) by ring]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (deriv_bump_mul_nonpos _)
    intro h
    have := congrArg (fun z => z * t) h
    simp only [zero_mul, add_mul] at this
    linarith
  · have h1 : ∀ᶠ s in 𝓝 t, a < |s| :=
      continuousAt_const.eventually_lt continuous_abs.continuousAt ht
    have h2 : ∀ᶠ s in 𝓝 t, |s| < 1 - a :=
      continuous_abs.continuousAt.eventually_lt_const (by linarith)
    filter_upwards [h1, h2] with s hs1 hs2
    show K'.curve s 0 = 1 * x s + -(η / 2)
    have key : ∀ r, a ≤ |r| → |r| ≤ 1 / 2 → K'.curve r 0 = 1 * x r + -(η / 2) := fun r hr hr' => by
      rw [hx' r hr', bump_eq_zero (by rw [abs_div, abs_of_pos ha, le_div_iff₀ ha]; linarith)]
      ring
    rcases le_or_gt |s| (1 / 2) with h | h
    · exact key s hs1.le h
    · rcases le_or_gt 0 s with hs0 | hs0
      · rw [abs_of_nonneg hs0] at h hs2
        simp only [x]
        rw [← K'.periodic_curve.sub_eq s, ← K.periodic_curve.sub_eq s]
        exact key _ (by rw [abs_of_neg (by linarith)]; linarith)
          (by rw [abs_of_neg (by linarith)]; linarith)
      · rw [abs_of_neg hs0] at h hs2
        simp only [x]
        rw [← K'.periodic_curve s, ← K.periodic_curve s]
        exact key _ (by rw [abs_of_pos (by linarith)]; linarith)
          (by rw [abs_of_pos (by linarith)]; linarith)

/-- A knot whose first coordinate has simple critical points is isotopic to a capped knot with no
more peaks of that coordinate. -/
theorem exists_isCapped_ncard_peaks_le (K : Knot)
    (hM : HasSimpleCriticalPoints fun t => K.curve t 0) :
    ∃ A : Knot, K.1.IsIsotopic A.1 ∧ A.IsCapped ∧
      HasSimpleCriticalPoints (fun t => A.curve t 0) ∧
      (peaks fun t => A.curve t 0).ncard ≤ (peaks fun t => K.curve t 0).ncard := by
  obtain ⟨K₀, h₀, h00, hy₀, hle, hM₀, hP₀⟩ := exists_highest_at_origin K hM
  obtain ⟨K₁, h₁, h10, hy₁, hx₁, hM₁, hP₁⟩ := exists_strictly_highest K₀ h00 hy₀ hle hM₀
  obtain ⟨A, hA, hAc, hpk⟩ := K₁.exists_isCapped_of_pointed h10 hy₁ hx₁
  exact ⟨A, (h₀.trans h₁).trans hA, hAc, (hpk hM₁).1, (hpk hM₁).2.trans (hP₁.trans hP₀.le)⟩

/-- Every knot is isotopic to a capped knot whose first coordinate has at most as many peaks as
the bridge number. -/
theorem exists_isCapped_peaks_le_bridgeNumber (K : Knot) :
    ∃ A : Knot, K.1.IsIsotopic A.1 ∧ A.IsCapped ∧
      HasSimpleCriticalPoints (fun t => A.curve t 0) ∧
      (peaks fun t => A.curve t 0).ncard ≤ K.bridgeNumber := by
  obtain ⟨M, hiso, hMorse, hnum⟩ : ∃ M : Knot, K.1.IsIsotopic M.1 ∧ M.1.IsMorse ∧
      M.numMaxima = K.bridgeNumber := by
    obtain ⟨L, hL, hLM⟩ := K.exists_isMorse
    exact Nat.sInf_mem (⟨L.numMaxima, L, hL, hLM, rfl⟩ :
      {n | ∃ L : Knot, K.1.IsIsotopic L.1 ∧ L.1.IsMorse ∧ L.numMaxima = n}.Nonempty)
  have e : (fun t => (M.move (rollY (π / 2))).curve t 0) = fun t => M.curve t 2 :=
    funext (curve_zero_rollY_quarter M)
  obtain ⟨A, hA, hAc, hAM, hAP⟩ := exists_isCapped_ncard_peaks_le (M.move (rollY (π / 2)))
    (e ▸ (isMorse_iff M).1 hMorse)
  refine ⟨A, (hiso.trans (Knot.isIsotopic_move _ _)).trans hA, hAc, hAM, hAP.trans ?_⟩
  rw [e, ← numMaxima_eq_ncard_peaks, hnum]

end Canon.Knot

end
