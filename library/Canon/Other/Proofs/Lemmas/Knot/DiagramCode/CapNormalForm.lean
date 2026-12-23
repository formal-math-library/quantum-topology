import Canon.Other.Proofs.Lemmas.Analysis.PeriodicPeaks
import Canon.Other.Proofs.Lemmas.Knot.CapMoves
import Canon.Other.Proofs.Lemmas.Knot.Circle
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The cap normal form of a knot

Every knot is isotopic to one that follows the round unit circle on the parameters
`[-1/3, 1/3]` and stays in `x < -1/2` for the other parameters. The point of largest first
coordinate is brought to the origin and the knot is bent there, a tiny planar cap is substituted
near it and the cap is then stretched and rounded.
-/

noncomputable section

open scoped ContDiff Topology
open Set Real Function

namespace Canon.Knot

open CapMoves

/-- The knot follows the round circle on `[-1/3, 1/3]` and is in `x < -1/2` on the parameters
strictly between `1/3` and `2/3`. -/
def IsCapped (K : Knot) : Prop :=
  (∀ t, |t| ≤ 1 / 3 → K.curve t = unknot.curve t) ∧
    ∀ t ∈ Ioo (1 / 3 : ℝ) (2 / 3), K.curve t 0 < -(1 / 2)

lemma exists_pointed (K : Knot) :
    ∃ K₁ : Knot, K.1.IsIsotopic K₁.1 ∧ (∀ j, K₁.curve 0 j = 0) ∧
      deriv K₁.curve 0 0 = 0 ∧ 0 < deriv K₁.curve 0 1 ∧
      ∀ t, |t| ≤ 1 / 2 → t ≠ 0 → K₁.curve t 0 < 0 := by
  obtain ⟨m, -, hm⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    (nonempty_Icc.2 zero_le_one) (K.contDiff_curve_apply 0).continuous.continuousOn
  have hmax : ∀ u, K.curve u 0 ≤ K.curve m 0 := fun u => by
    obtain ⟨v, hv, huv⟩ := K.periodic_curve.exists_mem_Ico₀ one_pos u
    rw [huv]; exact hm (Ico_subset_Icc_self hv)
  have hd0 : deriv K.curve m 0 = 0 := by
    rw [← (K.hasDerivAt_curve_apply m 0).deriv]
    exact IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall hmax)
  set w : ℂ := ⟨deriv K.curve m 1, deriv K.curve m 2⟩ with hw
  have hw0 : w ≠ 0 := fun h => K.deriv_curve_ne_zero m <| by
    ext j
    fin_cases j
    · simpa using hd0
    · simpa [hw] using congrArg Complex.re h
    · simpa [hw] using congrArg Complex.im h
  set φ := -w.arg
  have hcos : cos φ = deriv K.curve m 1 / ‖w‖ := by
    simp only [φ, cos_neg, Complex.cos_arg hw0]; rfl
  have hsin : sin φ = -(deriv K.curve m 2 / ‖w‖) := by
    simp only [φ, sin_neg, Complex.sin_arg]; rfl
  set K₁ := (((K.reparam (CircleReparam.shift m)).move (translate (-K.curve m))).move (rotate φ)).move bend
    with hK₁
  set p : Fin 3 → ℝ → ℝ := fun j t => K.curve (t + m) j - K.curve m j
  set Y : ℝ → ℝ := fun t => cos φ * p 1 t - sin φ * p 2 t
  set Z : ℝ → ℝ := fun t => sin φ * p 1 t + cos φ * p 2 t
  have hcur : ∀ t, K₁.curve t = !₂[p 0 t - (Y t ^ 2 + Z t ^ 2), Y t, Z t] := fun t => by
    simp [hK₁, move_curve_apply, reparam_curve, translate_apply, rotate_apply, bend_apply, CircleReparam.shift,
      p, Y, Z, sub_eq_add_neg]
  refine ⟨K₁, (((K.isIsotopic_reparam _).trans (Knot.isIsotopic_move _ _)).trans
    (Knot.isIsotopic_move _ _)).trans (Knot.isIsotopic_move _ _), ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> simp [hcur, p, Y, Z]
  · have hp : ∀ j, HasDerivAt (p j) (deriv K.curve m j) 0 := fun j => by
      have h := HasDerivAt.comp_add_const 0 m
        (show HasDerivAt (fun s => K.curve s j) (deriv K.curve m j) (0 + m) by
          rw [zero_add]; exact K.hasDerivAt_curve_apply m j)
      exact h.sub_const _
    have hY := ((hp 1).const_mul (cos φ)).fun_sub ((hp 2).const_mul (sin φ))
    have hZ := ((hp 1).const_mul (sin φ)).fun_add ((hp 2).const_mul (cos φ))
    have hX := (hp 0).fun_sub ((hY.fun_pow 2).fun_add (hZ.fun_pow 2))
    refine (K₁.hasDerivAt_curve_apply 0 0).unique ?_
    simpa [hcur, Y, Z, p, hd0] using hX
  · have hp : ∀ j, HasDerivAt (p j) (deriv K.curve m j) 0 := fun j => by
      have h := HasDerivAt.comp_add_const 0 m
        (show HasDerivAt (fun s => K.curve s j) (deriv K.curve m j) (0 + m) by
          rw [zero_add]; exact K.hasDerivAt_curve_apply m j)
      exact h.sub_const _
    have hY := ((hp 1).const_mul (cos φ)).fun_sub ((hp 2).const_mul (sin φ))
    have e : deriv K₁.curve 0 1 = cos φ * deriv K.curve m 1 - sin φ * deriv K.curve m 2 :=
      (K₁.hasDerivAt_curve_apply 0 1).unique (by simpa [hcur, Y] using hY)
    have hn : (deriv K.curve m 1) ^ 2 + (deriv K.curve m 2) ^ 2 = ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hw]; ring
    have hpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    rw [e, hcos, hsin]
    have : deriv K.curve m 1 / ‖w‖ * deriv K.curve m 1
        - -(deriv K.curve m 2 / ‖w‖) * deriv K.curve m 2 = ‖w‖ := by
      field_simp
      linarith
    linarith
  · intro t ht ht0
    simp only [hcur]
    simp only [Matrix.cons_val_zero]
    by_contra hge
    push Not at hge
    have hp0 : p 0 t ≤ 0 := sub_nonpos.2 (hmax _)
    have hY0 : Y t = 0 := by nlinarith [sq_nonneg (Y t), sq_nonneg (Z t)]
    have hZ0 : Z t = 0 := by nlinarith [sq_nonneg (Y t), sq_nonneg (Z t)]
    have hp0' : p 0 t = 0 := by nlinarith [sq_nonneg (Y t), sq_nonneg (Z t)]
    have h1 : p 1 t = 0 := by
      have : cos φ * Y t + sin φ * Z t = (cos φ ^ 2 + sin φ ^ 2) * p 1 t := by
        simp only [Y, Z]; ring
      rw [hY0, hZ0, cos_sq_add_sin_sq] at this; linarith
    have h2 : p 2 t = 0 := by
      have : cos φ * Z t - sin φ * Y t = (cos φ ^ 2 + sin φ ^ 2) * p 2 t := by
        simp only [Y, Z]; ring
      rw [hY0, hZ0, cos_sq_add_sin_sq] at this; linarith
    have heq : K.curve (t + m) = K.curve m := by
      ext j
      fin_cases j
      · exact sub_eq_zero.1 hp0'
      · exact sub_eq_zero.1 h1
      · exact sub_eq_zero.1 h2
    obtain ⟨-, k, hk⟩ := K.1.eq_imp _ _ _ _ heq
    have hkt : (k : ℝ) = -t := by linarith
    have hk0 : k = 0 := by
      rcases lt_trichotomy k 0 with h | h | h
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
        linarith [(abs_le.1 ht).2]
      · exact h
      · have : (1 : ℝ) ≤ k := by exact_mod_cast h
        linarith [(abs_le.1 ht).1]
    subst hk0
    simp at hkt
    exact ht0 hkt

/-- A knot whose first coordinate has its strict maximum `0` at the origin gets a tiny cap
there. Where the critical points of that coordinate are simple, no new peak appears. -/
lemma exists_tinyCap (K : Knot) (h0 : ∀ j, K.curve 0 j = 0) (hy : 0 < deriv K.curve 0 1)
    (hx : ∀ t, |t| ≤ 1 / 2 → t ≠ 0 → K.curve t 0 < 0) :
    ∃ K₂ : Knot, K.1.IsIsotopic K₂.1 ∧ ∃ b ε v : ℝ, 0 < b ∧ b ≤ 1 / 4 ∧ 0 < ε ∧ 0 < v ∧
      (∀ t, |t| ≤ 2 * b / 5 → K₂.curve t = !₂[ε * cos (2 * π * (t / b)), v * t, 0]) ∧
      (∀ t, 2 * b / 5 ≤ |t| → |t| ≤ 1 / 2 → K₂.curve t 0 ≤ ε * cos (4 * π / 5)) ∧
      (HasSimpleCriticalPoints (fun t => K.curve t 0) →
        HasSimpleCriticalPoints (fun t => K₂.curve t 0) ∧
          peaks (fun t => K₂.curve t 0) ⊆ peaks (fun t => K.curve t 0)) := by
  set v := deriv K.curve 0 1
  set y : ℝ → ℝ := fun s => K.curve s 1
  set y' : ℝ → ℝ := fun s => deriv K.curve s 1
  have hy' : ∀ s, HasDerivAt y (y' s) s := fun s => K.hasDerivAt_curve_apply s 1
  have hy'c : Continuous y' := by
    have h := ((contDiff_infty_iff_deriv.1 (K.contDiff_curve_apply 1)).2).continuous
    rwa [show deriv (fun s => K.curve s 1) = y' from funext fun s => (hy' s).deriv] at h
  obtain ⟨C, hC0, hC⟩ := exists_deriv_bump_le
  set δ := v / (3 * (1 + C))
  have hδ : 0 < δ := by positivity
  obtain ⟨ρ, hρ, hball⟩ := Metric.continuousAt_iff.1 (hy'c.continuousAt (x := 0)) δ hδ
  set a := min (ρ / 2) (1 / 4)
  have ha : 0 < a := lt_min (by linarith) (by norm_num)
  have ha4 : a ≤ 1 / 4 := min_le_right _ _
  have hya : ∀ s, |s| ≤ a → |y' s - v| ≤ δ := fun s hs => by
    have := hball (show dist s 0 < ρ by
      rw [dist_zero_right, Real.norm_eq_abs]
      linarith [min_le_left (ρ / 2) (1 / 4 : ℝ)])
    exact (Real.dist_eq (y' s) (y' 0) ▸ this).le
  have hneg : ∀ c : ℝ, 0 < c → c ≤ 1 / 2 →
      ∃ η, 0 < η ∧ ∀ t, c ≤ |t| → |t| ≤ 1 / 2 → K.curve t 0 ≤ -η := by
    intro c hc hc2
    set S : Set ℝ := Icc (-(1 / 2)) (-c) ∪ Icc c (1 / 2)
    have hSc : IsCompact S := isCompact_Icc.union isCompact_Icc
    obtain ⟨t₀, ht₀, hle⟩ := hSc.exists_isMaxOn ⟨c, Or.inr ⟨le_rfl, hc2⟩⟩
      (K.contDiff_curve_apply 0).continuous.continuousOn
    have h1 : |t₀| ≤ 1 / 2 ∧ t₀ ≠ 0 := by
      rcases ht₀ with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact ⟨abs_le.2 ⟨h, by linarith⟩, by linarith⟩
      · exact ⟨abs_le.2 ⟨by linarith, h'⟩, by linarith⟩
    refine ⟨-K.curve t₀ 0, by linarith [hx t₀ h1.1 h1.2], fun t ht ht' => ?_⟩
    rw [neg_neg]
    refine hle ?_
    have := abs_le.1 ht'
    rcases le_or_gt 0 t with h | h
    · exact Or.inr ⟨by rwa [abs_of_nonneg h] at ht, this.2⟩
    · exact Or.inl ⟨this.1, by rw [abs_of_neg h] at ht; linarith⟩
  obtain ⟨η, hη, hηx⟩ := hneg a ha (by linarith)
  obtain ⟨ρ', hρ', hball'⟩ := Metric.continuousAt_iff.1
    ((K.contDiff_curve_apply 0).continuous.continuousAt (x := 0)) (η / 2) (by linarith)
  have hmax : IsLocalMax (fun t => K.curve t 0) 0 := by
    filter_upwards [(continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually
      (eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with t ht
    rcases eq_or_ne t 0 with rfl | ht0
    · rfl
    · rw [h0 0]; exact (hx t ht ht0).le
  obtain ⟨c, hc0, hc⟩ : ∃ c, 0 < c ∧ (HasSimpleCriticalPoints (fun t => K.curve t 0) →
      ∀ t, |t| ≤ c → t ≠ 0 → deriv K.curve t 0 * t < 0) := by
    by_cases hM : HasSimpleCriticalPoints (fun t => K.curve t 0)
    · obtain ⟨hd, hdd⟩ := (hM.isLocalMax_iff (K.contDiff_curve_apply 0).continuous).1 hmax
      obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 (eventually_deriv_sign hdd hd)
      refine ⟨r / 2, by positivity, fun _ t ht ht0 => ?_⟩
      have h := hr' (show dist t 0 < r by
        rw [dist_zero_right, Real.norm_eq_abs]; linarith)
      rw [← (K.hasDerivAt_curve_apply t 0).deriv]
      rcases ht0.lt_or_gt with h' | h'
      · exact mul_neg_of_pos_of_neg (h.2 h') h'
      · exact mul_neg_of_neg_of_pos (h.1 h') h'
    · exact ⟨1, one_pos, fun h => absurd h hM⟩
  set b := min (ρ' / 2) (min a c)
  have hb : 0 < b := lt_min (by linarith) (lt_min ha hc0)
  have hba : b ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have hbc : b ≤ c := (min_le_right _ _).trans (min_le_right _ _)
  have hxb : ∀ s, |s| ≤ b → -(η / 2) < K.curve s 0 := fun s hs => by
    have h := hball' (show dist s 0 < ρ' by
      rw [dist_zero_right, Real.norm_eq_abs]
      linarith [min_le_left (ρ' / 2) (min a c)])
    rw [Real.dist_eq, h0 0, sub_zero] at h
    exact (abs_lt.1 h).1
  obtain ⟨μ, hμ, hμx⟩ := hneg (b / 2) (by linarith) (by linarith)
  set ε := min (μ / 2) (η / 4)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hTb : ∀ s, |s| ≤ b → -2 ≤ capTarget (s / b) := fun s hs =>
    neg_two_le_capTarget (by rw [abs_div, abs_of_pos hb, div_le_one hb]; exact hs)
  set d : ℝ → EuclideanSpace ℝ (Fin 3) := fun t =>
    bump (t / b) • (!₂[ε * capTarget (t / b), v * t, 0] - K.curve t) with hd
  have hdz : ∀ t, b ≤ |t| → d t = 0 := fun t ht => by
    rw [hd]
    simp [bump_eq_zero (s := t / b) (by rw [abs_div, abs_of_pos hb, le_div_iff₀ hb]; linarith)]
  have hds : ContDiff ℝ ∞ d := by
    refine (contDiff_bump.comp (contDiff_id.div_const b)).smul
      (ContDiff.sub (contDiff_euclidean.2 fun j => ?_) K.contDiff_curve)
    fin_cases j
    · simpa using contDiff_const.mul (contDiff_capTarget.comp (contDiff_id.div_const b))
    · simpa using contDiff_const.mul contDiff_id
    · simpa using contDiff_const
  -- the second coordinate of the intermediate curves increases on `[-a, a]`
  set g : ℝ → ℝ → ℝ := fun u t => y t + u * (bump (t / b) * (v * t - y t))
  set g' : ℝ → ℝ → ℝ := fun u t =>
    y' t + u * (deriv bump (t / b) / b * (v * t - y t) + bump (t / b) * (v - y' t))
  have hg : ∀ u t, HasDerivAt (g u) (g' u t) t := fun u t => by
    have hbd : HasDerivAt (fun s => bump (s / b)) (deriv bump (t / b) / b) t := by
      have h := ((contDiff_bump.differentiable (by simp) (t / b)).hasDerivAt).comp t
        ((hasDerivAt_id t).div_const b)
      simpa [comp_def, div_eq_mul_inv] using h
    have hl : HasDerivAt (fun s => v * s - y s) (v - y' t) t := by
      simpa using ((hasDerivAt_id t).const_mul v).fun_sub (hy' t)
    simpa [g, g'] using (hy' t).fun_add ((hbd.fun_mul hl).const_mul u)
  have hgpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, |t| ≤ a → 0 < g' u t := by
    intro u hu t ht
    have h1 : |deriv bump (t / b) / b * (v * t - y t)| ≤ C * δ := by
      rcases le_or_gt b |t| with hbt | hbt
      · rw [deriv_bump_eq_zero (by rw [abs_div, abs_of_pos hb, le_div_iff₀ hb]; linarith)]
        simp; positivity
      · have hl : |v * t - y t| ≤ δ * |t| := by
          have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => v * s - y s)
            (f' := fun s => v - y' s) (s := Icc (-a) a) (x := 0) (y := t) (C := δ)
            (fun s _ => ((show HasDerivAt (fun s => v * s - y s) (v - y' s) s by
              simpa using ((hasDerivAt_id s).const_mul v).fun_sub (hy' s))).hasDerivWithinAt)
            (fun s hs => by
              rw [Real.norm_eq_abs, abs_sub_comm]; exact hya s (abs_le.2 hs))
            (convex_Icc _ _) ⟨by linarith, ha.le⟩ (abs_le.1 ht)
          simpa [y, h0 1, Real.norm_eq_abs] using this
        rw [abs_mul, abs_div, abs_of_pos hb]
        calc |deriv bump (t / b)| / b * |v * t - y t| ≤ C / b * (δ * b) :=
              mul_le_mul (div_le_div_of_nonneg_right (hC _) hb.le)
                (hl.trans (mul_le_mul_of_nonneg_left hbt.le hδ.le)) (abs_nonneg _) (by positivity)
          _ = C * δ := by field_simp
    have h2 : |bump (t / b) * (v - y' t)| ≤ δ := by
      rw [abs_mul, abs_of_nonneg (bump_nonneg _), abs_sub_comm]
      calc bump (t / b) * |y' t - v| ≤ 1 * δ :=
            mul_le_mul (bump_le_one _) (hya t ht) (abs_nonneg _) zero_le_one
        _ = δ := one_mul _
    have hy1 := (abs_le.1 (hya t ht)).1
    have hv : 3 * (1 + C) * δ = v := by simp only [δ]; field_simp
    have hE := abs_le.1 ((abs_add_le _ _).trans (add_le_add h1 h2))
    simp only [g']
    nlinarith [hE.1, hu.1, hu.2]
  have hgmono : ∀ u ∈ Icc (0 : ℝ) 1, StrictMonoOn (g u) (Icc (-a) a) := fun u hu =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t _ => (hg u t).continuousAt.continuousWithinAt)
      fun t ht => by
        rw [(hg u t).deriv]
        exact hgpos u hu t (abs_le.2 (interior_subset (s := Icc (-a) a) ht))
  have hcoord : ∀ u t, (K.curve t + u • d t) 1 = g u t := fun u t => by
    simp [hd, g, y]
  have hcoord0 : ∀ u t, (K.curve t + u • d t) 0 =
      K.curve t 0 + u * (bump (t / b) * (ε * capTarget (t / b) - K.curve t 0)) := fun u t => by
    simp [hd]
  obtain ⟨K₂, hiso, hcur⟩ := K.exists_isIsotopic_window (b := b) (by linarith) hds hdz
    (fun u hu t ht h => by
      have hD : HasDerivAt (fun s => K.curve s + u • d s) (deriv K.curve t + u • deriv d t) t :=
        ((K.contDiff_curve.differentiable (by simp) t).hasDerivAt).fun_add
          (((hds.differentiable (by simp) t).hasDerivAt).const_smul u)
      have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hD
      rw [h, map_zero] at h1
      have h2 : HasDerivAt (g u) 0 t := by
        refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
        simpa using (hcoord u s).symm
      linarith [(hg u t).unique h2, hgpos u hu t (ht.trans hba)])
    (fun u hu s t hs ht h => by
      rcases le_or_gt |t| a with hta | hta
      · exact (hgmono u hu).injOn (abs_le.1 (hs.le.trans hba)) (abs_le.1 hta)
          (by rw [← hcoord, ← hcoord, h])
      · exfalso
        rw [hdz t (hba.trans hta.le), smul_zero, add_zero] at h
        have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
        simp only [hcoord0] at h1
        have h2 := hηx t hta.le ht
        have h3 := hxb s hs.le
        have h4 : -(η / 2) ≤ ε * capTarget (s / b) := by
          nlinarith [hTb s hs.le, min_le_right (μ / 2) (η / 4)]
        nlinarith [bump_nonneg (s / b), bump_le_one (s / b), hu.1, hu.2,
          mul_nonneg hu.1 (bump_nonneg (s / b)),
          mul_le_one₀ hu.2 (bump_nonneg (s / b)) (bump_le_one (s / b))])
  refine ⟨K₂, hiso, b, ε, v, hb, hba.trans ha4, hε, hy, fun t ht => ?_, fun t ht ht' => ?_, ?_⟩
  · have h1 : |t / b| ≤ 2 / 5 := by rw [abs_div, abs_of_pos hb, div_le_iff₀ hb]; linarith
    rw [hcur t (by linarith), hd]
    simp only [bump_eq_one (h1.trans (by norm_num)), capTarget_eq_cos h1, one_smul,
      add_sub_cancel]
  · have h1 : 2 / 5 ≤ |t / b| := by rw [abs_div, abs_of_pos hb, le_div_iff₀ hb]; linarith
    rw [hcur t ht']
    have e := hcoord0 1 t
    rw [one_smul, one_mul] at e
    rw [e]
    have hT : ε * capTarget (t / b) ≤ ε * cos (4 * π / 5) :=
      mul_le_mul_of_nonneg_left (capTarget_le h1) hε.le
    rcases le_or_gt |t| (b / 2) with hb2 | hb2
    · rw [bump_eq_one (by rw [abs_div, abs_of_pos hb, div_le_iff₀ hb]; linarith)]
      linarith
    · have hxle : K.curve t 0 ≤ ε * cos (4 * π / 5) := by
        have := hμx t hb2.le ht'
        nlinarith [neg_one_le_cos (4 * π / 5), min_le_left (μ / 2) (η / 4)]
      nlinarith [bump_nonneg (t / b), bump_le_one (t / b)]
  · intro hM
    set x : ℝ → ℝ := fun t => K.curve t 0
    set G : ℝ → ℝ := fun t => x t + bump (t / b) * (ε * capTarget (t / b) - x t)
    set G' : ℝ → ℝ := fun t => deriv K.curve t 0 +
      (deriv bump (t / b) / b * (ε * capTarget (t / b) - x t) +
        bump (t / b) * (ε * (deriv capTarget (t / b) / b) - deriv K.curve t 0))
    have hdiv : ∀ {F : ℝ → ℝ}, ContDiff ℝ ∞ F → ∀ t : ℝ,
        HasDerivAt (fun u => F (u / b)) (deriv F (t / b) / b) t := fun {F} hF t => by
      have h := ((hF.differentiable (by simp) (t / b)).hasDerivAt).comp t
        ((hasDerivAt_id t).div_const b)
      simpa [comp_def, div_eq_mul_inv] using h
    have hG : ∀ t, HasDerivAt G (G' t) t := fun t =>
      (K.hasDerivAt_curve_apply t 0).fun_add ((hdiv contDiff_bump t).fun_mul
        (((hdiv contDiff_capTarget t).const_mul ε).fun_sub (K.hasDerivAt_curve_apply t 0)))
    have hev : ∀ t, |t| < 1 / 2 → (fun s => K₂.curve s 0) =ᶠ[𝓝 t] G := fun t ht => by
      filter_upwards [continuous_abs.continuousAt.eventually_lt_const ht] with s hs
      rw [hcur s hs.le, ← one_smul ℝ (d s), hcoord0, one_mul]
    refine hM.window hmax (K₂.periodic_curve.comp fun p => p 0) (b := b) ?_ (fun t ht ht0 => ?_)
      (fun t ht ht' => ?_)
    · have he : (fun s => K₂.curve s 0) =ᶠ[𝓝 0] fun s => ε * cos (2 * π * (s / b)) := by
        have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), |s| < 2 * b / 5 :=
          continuous_abs.continuousAt.eventually_lt_const (by rw [abs_zero]; positivity)
        filter_upwards [hev 0 (by norm_num), h2] with s hs hs'
        have h1 : |s / b| ≤ 2 / 5 := by rw [abs_div, abs_of_pos hb, div_le_iff₀ hb]; linarith
        rw [hs]
        simp only [G, bump_eq_one (h1.trans (by norm_num)), capTarget_eq_cos h1]
        ring
      set w := 2 * π / b
      have hw : 0 < w := by positivity
      have hd1 : deriv (fun s => ε * cos (2 * π * (s / b))) = fun s => -(ε * w) * sin (w * s) := by
        funext s
        have := (((hasDerivAt_id s).const_mul w).cos.const_mul ε).deriv
        simp only [id_eq, mul_one] at this
        rw [show (fun s => ε * cos (2 * π * (s / b))) = fun s => ε * cos (w * s) from
          funext fun u => by rw [show 2 * π * (u / b) = w * u by simp only [w]; ring], this]
        ring
      rw [he.deriv.deriv_eq, hd1]
      have := ((((hasDerivAt_id (0 : ℝ)).const_mul w).sin).const_mul (-(ε * w))).deriv
      simp only [id_eq, mul_one, mul_zero, cos_zero, one_mul] at this
      rw [this]
      exact (mul_neg_of_neg_of_pos (by have := mul_pos hε hw; linarith) hw).ne
    · have htb : |t| < 1 / 2 := by linarith
      rw [(hev t htb).deriv_eq, (hG t).deriv]
      suffices G' t * t < 0 from fun h => by simp [h] at this
      have hA := hc hM t (ht.trans hbc) ht0
      have hβ0 := bump_nonneg (t / b)
      have hβ1 := bump_le_one (t / b)
      have hT := deriv_capTarget_mul_neg (s := t / b) (div_ne_zero ht0 hb.ne')
      have hT' : deriv capTarget (t / b) / b * t < 0 := by
        rw [show deriv capTarget (t / b) / b * t = deriv capTarget (t / b) * (t / b) by ring]
        exact hT
      have hB : deriv bump (t / b) / b * (ε * capTarget (t / b) - x t) * t ≤ 0 := by
        rcases le_or_gt |t / b| (1 / 2) with h2 | h2
        · simp [deriv_bump_eq_zero_of_le h2]
        · rw [abs_div, abs_of_pos hb, lt_div_iff₀ hb] at h2
          have h3 : 0 ≤ ε * capTarget (t / b) - x t := by
            have := hμx t (by linarith) htb.le
            nlinarith [hTb t ht, min_le_left (μ / 2) (η / 4)]
          calc deriv bump (t / b) / b * (ε * capTarget (t / b) - x t) * t
              = deriv bump (t / b) * (t / b) * (ε * capTarget (t / b) - x t) := by ring
            _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (deriv_bump_mul_nonpos _) h3
      have hmain : (1 - bump (t / b)) * (deriv K.curve t 0 * t) +
          bump (t / b) * (ε * (deriv capTarget (t / b) / b * t)) < 0 := by
        rcases hβ1.eq_or_lt with e | e
        · rw [e]; simpa using mul_neg_of_pos_of_neg hε hT'
        · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (by linarith) hA)
            (mul_nonpos_of_nonneg_of_nonpos hβ0 (mul_neg_of_pos_of_neg hε hT').le)
      calc G' t * t = (1 - bump (t / b)) * (deriv K.curve t 0 * t) +
            bump (t / b) * (ε * (deriv capTarget (t / b) / b * t)) +
            deriv bump (t / b) / b * (ε * capTarget (t / b) - x t) * t := by
            simp only [G']; ring
        _ < 0 := add_neg_of_neg_of_nonpos hmain hB
    · have h1 : ∀ᶠ s in 𝓝 t, b < |s| :=
        continuousAt_const.eventually_lt continuous_abs.continuousAt ht
      have h2 : ∀ᶠ s in 𝓝 t, |s| < 1 - b :=
        continuous_abs.continuousAt.eventually_lt_const (by linarith)
      filter_upwards [h1, h2] with s hs1 hs2
      show K₂.curve s 0 = K.curve s 0
      have key : ∀ r, b ≤ |r| → |r| ≤ 1 / 2 → K₂.curve r 0 = K.curve r 0 := fun r hr hr' => by
        rw [hcur r hr', hdz r hr, add_zero]
      rcases le_or_gt |s| (1 / 2) with h | h
      · exact key s hs1.le h
      · rcases le_or_gt 0 s with hs0 | hs0
        · rw [abs_of_nonneg hs0] at h hs2
          rw [← K₂.periodic_curve.sub_eq s, ← K.periodic_curve.sub_eq s]
          exact key _ (by rw [abs_of_neg (by linarith)]; linarith)
            (by rw [abs_of_neg (by linarith)]; linarith)
        · rw [abs_of_neg hs0] at h hs2
          rw [← K₂.periodic_curve s, ← K.periodic_curve s]
          exact key _ (by rw [abs_of_pos (by linarith)]; linarith)
            (by rw [abs_of_pos (by linarith)]; linarith)

lemma cos_four_pi_div_five_lt : cos (4 * π / 5) < -(1 / 2) := by
  have h : cos (2 * π / 3) = -(1 / 2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  rw [← h]
  exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
    (by linarith [pi_pos])

lemma exists_isCapped_of_planarCap (K : Knot)
    (hcap : ∀ t, |t| ≤ 2 / 5 → K.curve t = !₂[cos (2 * π * t), t, 0])
    (hout : ∀ t ∈ Icc (2 / 5 : ℝ) (3 / 5), K.curve t 0 ≤ cos (4 * π / 5)) :
    ∃ K' : Knot, K.1.IsIsotopic K'.1 ∧ K'.IsCapped ∧ ∀ t, K'.curve t 0 = K.curve t 0 := by
  set χ : ℝ → ℝ := fun t => 1 - smoothTransition ((t ^ 2 - 1 / 9) * 40)
  have hχs : ContDiff ℝ ∞ χ :=
    contDiff_const.sub (smoothTransition.contDiff.comp (by fun_prop))
  have hχ0 : ∀ t, (37 / 100 : ℝ) ≤ |t| → χ t = 0 := fun t ht => by
    have : (37 / 100 : ℝ) ^ 2 ≤ t ^ 2 := by nlinarith [sq_abs t]
    simp only [χ]
    rw [smoothTransition.one_of_one_le (by nlinarith), sub_self]
  have hχ1 : ∀ t, |t| ≤ 1 / 3 → χ t = 1 := fun t ht => by
    have : t ^ 2 ≤ 1 / 9 := by nlinarith [sq_abs t, abs_nonneg t]
    simp only [χ]
    rw [smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  have hχb : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1 := fun t =>
    ⟨sub_nonneg.2 (smoothTransition.le_one _), sub_le_self _ (smoothTransition.nonneg _)⟩
  set d : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => !₂[0, χ t * (sin (2 * π * t) - t), 0]
    with hd
  have hdz : ∀ t, (37 / 100 : ℝ) ≤ |t| → d t = 0 := fun t ht => by
    ext j; fin_cases j <;> simp [hd, hχ0 t ht]
  have hds : ContDiff ℝ ∞ d := contDiff_euclidean.2 fun j => by
    fin_cases j
    · simpa [hd] using contDiff_const
    · simp only [hd]
      simpa using hχs.mul (((contDiff_const.mul contDiff_id).sin).sub contDiff_id)
    · simpa [hd] using contDiff_const
  set g : ℝ → ℝ → ℝ := fun u t => t + u * (χ t * (sin (2 * π * t) - t))
  have hyc : ∀ u t, |t| ≤ 2 / 5 → (K.curve t + u • d t) 1 = g u t := fun u t ht => by
    simp [hd, g, hcap t ht]
  have hgodd : ∀ u t, g u (-t) = -g u t := fun u t => by
    simp only [g, χ, neg_sq, mul_neg, sin_neg]; ring
  have hgpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, 0 < t → t ≤ 2 / 5 → 0 < g u t := by
    intro u hu t ht ht'
    have hs : 0 < sin (2 * π * t) :=
      sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
    have h1 : 0 ≤ u * χ t := mul_nonneg hu.1 (hχb t).1
    have h2 : u * χ t ≤ 1 := mul_le_one₀ hu.2 (hχb t).1 (hχb t).2
    simp only [g]
    rcases h1.eq_or_lt with h | h
    · nlinarith
    · nlinarith [mul_pos h hs, mul_nonneg (sub_nonneg.2 h2) ht.le]
  have hcosgt : ∀ s, |s| < 2 / 5 → cos (4 * π / 5) < cos (2 * π * s) := fun s hs => by
    rw [← cos_abs (2 * π * s)]
    refine cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) ?_
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    nlinarith [pi_pos]
  obtain ⟨K', hiso, hcur⟩ := K.exists_isIsotopic_window (b := 37 / 100) (by norm_num) hds hdz
    (fun u hu t ht h => by
      have hD : HasDerivAt (fun s => K.curve s + u • d s) (deriv K.curve t + u • deriv d t) t :=
        ((K.contDiff_curve.differentiable (by simp) t).hasDerivAt).fun_add
          (((hds.differentiable (by simp) t).hasDerivAt).const_smul u)
      rw [h] at hD
      have hj : ∀ j : Fin 3, HasDerivAt (fun s => (K.curve s + u • d s) j) 0 t := fun j => by
        have := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hD
        rw [map_zero] at this
        exact this
      have hnear : ∀ᶠ s in 𝓝 t, |s| ≤ 2 / 5 :=
        (continuous_abs.continuousAt.eventually_lt_const (show |t| < 2 / 5 by linarith)).mono
          fun s hs => hs.le
      have ha : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * π)
      have h0 : HasDerivAt (fun s => cos (2 * π * s)) 0 t := by
        refine (hj 0).congr_of_eventuallyEq ?_
        filter_upwards [hnear] with s hs
        simp [hd, hcap s hs]
      have hsin : sin (2 * π * t) = 0 := by simpa [pi_ne_zero] using ha.cos.unique h0
      have ht0 : t = 0 := by
        have hb := abs_le.1 ht
        obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 hsin
        have e : (k : ℝ) = 2 * t := mul_right_cancel₀ pi_ne_zero (by linarith)
        have hk0 : k = 0 := by
          rcases lt_trichotomy k 0 with h | h | h
          · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
            linarith
          · exact h
          · have : (1 : ℝ) ≤ k := by exact_mod_cast h
            linarith
        subst hk0
        simp at e
        linarith
      subst ht0
      have h1 : HasDerivAt (g u) 0 0 := by
        refine (hj 1).congr_of_eventuallyEq ?_
        filter_upwards [hnear] with s hs
        exact (hyc u s hs).symm
      have h1' : HasDerivAt (g u) (1 + u * (2 * π - 1)) 0 := by
        have ha' : HasDerivAt (fun s : ℝ => sin (2 * π * s) - s) (2 * π - 1) 0 := by
          simpa using ha.sin.fun_sub (hasDerivAt_id (0 : ℝ))
        have hev : g u =ᶠ[𝓝 0] fun s => s + u * (sin (2 * π * s) - s) := by
          have : ∀ᶠ s : ℝ in 𝓝 0, |s| < 1 / 3 :=
            continuous_abs.continuousAt.eventually_lt_const (by simp)
          filter_upwards [this] with s hs
          simp [g, hχ1 s hs.le]
        refine HasDerivAt.congr_of_eventuallyEq ?_ hev
        simpa using (hasDerivAt_id (0 : ℝ)).fun_add (ha'.const_mul u)
      have := h1.unique h1'
      nlinarith [hu.1, hu.2, pi_gt_three])
    (fun u hu s t hs ht h => by
      have hx : ∀ r, |r| ≤ 1 / 2 → (K.curve r + u • d r) 0 = K.curve r 0 := fun r _ => by
        simp [hd]
      have h0 : K.curve s 0 = K.curve t 0 := by
        rw [← hx s (by linarith), ← hx t ht, h]
      rw [hcap s (by linarith)] at h0
      rcases le_or_gt |t| (2 / 5) with hta | hta
      swap
      · exfalso
        have hle : K.curve t 0 ≤ cos (4 * π / 5) := by
          have := abs_le.1 ht
          rcases le_or_gt 0 t with hp | hp
          · rw [abs_of_nonneg hp] at hta
            exact hout t ⟨hta.le, by linarith⟩
          · rw [abs_of_neg hp] at hta
            rw [← K.periodic_curve t]
            exact hout (t + 1) ⟨by linarith, by linarith⟩
        simp at h0
        linarith [hcosgt s (by linarith)]
      rw [hcap t hta] at h0
      simp at h0
      have hab : |s| = |t| := by
        have e : cos (2 * π * |s|) = cos (2 * π * |t|) := by
          have e1 : ∀ r : ℝ, cos (2 * π * |r|) = cos (2 * π * r) := fun r => by
            rw [← cos_abs (2 * π * r), abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
          rw [e1, e1]; exact h0
        have := injOn_cos (show 2 * π * |s| ∈ Icc 0 π from
          ⟨by positivity, by nlinarith [pi_pos]⟩) (show 2 * π * |t| ∈ Icc 0 π from
          ⟨by positivity, by nlinarith [pi_pos]⟩) e
        exact mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) this
      rcases abs_eq_abs.1 hab with he | he
      · exact he
      · have h1 : g u s = g u t := by
          rw [← hyc u s (by linarith), ← hyc u t hta, h]
        rw [he, hgodd] at h1
        rcases lt_trichotomy t 0 with ht0 | ht0 | ht0
        · have := hgpos u hu (-t) (by linarith) (by linarith [(abs_le.1 hta).1])
          rw [hgodd] at this
          linarith
        · simp [he, ht0]
        · linarith [hgpos u hu t ht0 (abs_le.1 hta).2])
  refine ⟨K', hiso, ⟨fun t ht => ?_, fun t ht => ?_⟩, fun t => ?_⟩
  · rw [hcur t (by linarith), hcap t (by linarith), unknot_curve]
    ext j; fin_cases j <;> simp [hd, hχ1 t ht]
  · have key : ∀ r, |r| ≤ 1 / 2 → K'.curve r 0 = K.curve r 0 := fun r hr => by
      simp [hcur r hr, hd]
    have hm : ∀ r, 1 / 3 < |r| → |r| ≤ 2 / 5 → K.curve r 0 < -(1 / 2) := fun r hr hr' => by
      rw [hcap r hr']
      simp only [Matrix.cons_val_zero]
      rw [show -(1 / 2 : ℝ) = cos (2 * π / 3) by
        rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three],
        ← cos_abs (2 * π * r), abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
        (by nlinarith [pi_pos])
    rcases le_or_gt t (1 / 2) with h2 | h2
    · rw [key t (abs_le.2 ⟨by linarith [ht.1], h2⟩)]
      rcases le_or_gt t (2 / 5) with h5 | h5
      · exact hm t (by rw [abs_of_pos (by linarith [ht.1])]; exact ht.1)
          (abs_le.2 ⟨by linarith [ht.1], h5⟩)
      · linarith [hout t ⟨h5.le, by linarith⟩, cos_four_pi_div_five_lt]
    · rw [← K'.periodic_curve.sub_eq t,
        key (t - 1) (abs_le.2 ⟨by linarith, by linarith [ht.2]⟩)]
      rcases le_or_gt (3 / 5) t with h5 | h5
      · exact hm (t - 1) (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2])
          (abs_le.2 ⟨by linarith, by linarith [ht.2]⟩)
      · rw [K.periodic_curve.sub_eq]
        linarith [hout t ⟨by linarith, h5.le⟩, cos_four_pi_div_five_lt]
  · rw [← sub_add_cancel t (round t : ℝ)]
    have hpK : ∀ (J : Knot) (u : ℝ), J.curve (u + round t) = J.curve u := fun J u => by
      simpa using J.periodic_curve.int_mul (round t) u
    rw [hpK, hpK, hcur _ (abs_sub_round t)]
    simp [hd]

/-- A knot whose first coordinate has its strict maximum `0` at the origin is isotopic to a
capped one, with no more peaks of that coordinate when its critical points are simple. -/
theorem exists_isCapped_of_pointed (K₁ : Knot) (h0 : ∀ j, K₁.curve 0 j = 0)
    (hy : 0 < deriv K₁.curve 0 1) (hx : ∀ t, |t| ≤ 1 / 2 → t ≠ 0 → K₁.curve t 0 < 0) :
    ∃ K' : Knot, K₁.1.IsIsotopic K'.1 ∧ K'.IsCapped ∧
      (HasSimpleCriticalPoints (fun t => K₁.curve t 0) →
        HasSimpleCriticalPoints (fun t => K'.curve t 0) ∧
          (peaks fun t => K'.curve t 0).ncard ≤ (peaks fun t => K₁.curve t 0).ncard) := by
  obtain ⟨K₂, h₂, b, ε, v, hb, hb4, hε, hv, hcap, hout, hpk⟩ := K₁.exists_tinyCap h0 hy hx
  have hb1 : b ≤ 1 := by linarith
  set K₃ := (K₂.reparam (squeeze b hb hb1)).move (stretch (1 / ε) (1 / (v * b))) with hK₃
  have hvb : 0 < 1 / (v * b) := by positivity
  have hεi : 0 < 1 / ε := by positivity
  have hcur : ∀ t, K₃.curve t =
      !₂[1 / ε * K₂.curve ((squeeze b hb hb1).toFun t) 0,
        1 / (v * b) * K₂.curve ((squeeze b hb hb1).toFun t) 1,
        K₂.curve ((squeeze b hb hb1).toFun t) 2] := fun t => by
    rw [hK₃, move_curve_apply, reparam_curve, stretch_apply hεi hvb]
  have h₃ : K₁.1.IsIsotopic K₃.1 :=
    (h₂.trans (K₂.isIsotopic_reparam _)).trans (Knot.isIsotopic_move _ _)
  obtain ⟨K', h', hK', hK'x⟩ := K₃.exists_isCapped_of_planarCap (fun t ht => by
    have h1 : |b * t| ≤ 2 * b / 5 := by rw [abs_mul, abs_of_pos hb]; nlinarith
    rw [hcur, squeeze_apply hb hb1 ht, hcap _ h1]
    ext j
    fin_cases j <;> simp [mul_div_cancel_left₀ t hb.ne'] <;> field_simp) (fun t ht => by
    have hm := squeeze_mem hb hb1 ht
    rw [hcur]
    simp only [Matrix.cons_val_zero]
    rw [one_div, inv_mul_le_iff₀ hε]
    rcases le_or_gt ((squeeze b hb hb1).toFun t) (1 / 2) with h | h
    · refine hout _ ?_ (abs_le.2 ⟨by linarith [hm.1], h⟩)
      rw [abs_of_pos (by linarith [hm.1])]; exact hm.1
    · rw [← K₂.periodic_curve.sub_eq ((squeeze b hb hb1).toFun t)]
      refine hout _ ?_ (abs_le.2 ⟨by linarith, by linarith [hm.2]⟩)
      rw [abs_of_neg (by linarith [hm.2])]; linarith [hm.2])
  refine ⟨K', h₃.trans h', hK', fun hM => ?_⟩
  obtain ⟨hM₂, hP₂⟩ := hpk hM
  set φ := squeeze b hb hb1
  have hf₂ : ContDiff ℝ ∞ fun t => K₂.curve t 0 := K₂.contDiff_curve_apply 0
  have hper₂ : Periodic (fun t => K₂.curve t 0) 1 := K₂.periodic_curve.comp fun p => p 0
  have e : (fun t => K'.curve t 0) =
      fun t => 1 / ε * ((fun s => K₂.curve s 0) ∘ φ.toOrderIso) t + 0 := funext fun t => by
    rw [hK'x, hcur, add_zero]; rfl
  obtain ⟨hM', hP'⟩ :=
    (hM₂.comp hf₂ φ.smooth φ.deriv_pos).const_mul_add hεi 0
  refine ⟨e ▸ hM', ?_⟩
  rw [e]
  refine le_of_eq_of_le ((congrArg ncard hP').trans
    (ncard_peaks_comp hper₂ φ.toOrderIso φ.map_add_one))
    (ncard_le_ncard hP₂ (hM.finite_peaks (K₁.contDiff_curve_apply 0)
      (K₁.periodic_curve.comp fun p => p 0)))

/-- Every knot is isotopic to a capped one. -/
theorem exists_isCapped (K : Knot) : ∃ K' : Knot, K.1.IsIsotopic K'.1 ∧ K'.IsCapped := by
  obtain ⟨K₁, h₁, h0, -, hy, hx⟩ := K.exists_pointed
  obtain ⟨K', h', hK', -⟩ := K₁.exists_isCapped_of_pointed h0 hy hx
  exact ⟨K', h₁.trans h', hK'⟩

end Canon.Knot

end
