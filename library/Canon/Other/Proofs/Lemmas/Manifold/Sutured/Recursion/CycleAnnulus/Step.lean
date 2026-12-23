import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.DiscClasses
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.DiscSheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Sheet

/-!
# Disjoint sheets as one sheet

A map of the circle that turns once inside an arc about one makes disjoint sheets, each taken with
either sign, one sheet with the product class.

## Main definitions

* `Canon.Sutured.arcStep`

## Main results

* `Canon.Sutured.Piece.exists_unionSheet`
-/

noncomputable section

open Set Filter Topology Function Complex
open scoped Manifold ContDiff Real

namespace Canon.Sutured

/-- A map of the plane that on the circle turns once in the arc of points of height at most `δ`
about one, the other way round for negative `δ`. -/
def arcStep (δ : ℝ) (z : ℂ) : ℂ :=
  Real.smoothTransition (4 * z.re - 1) •
    (Complex.exp ((π * turnStep (z.im / δ) : ℝ) * I) + 1) - 1

theorem contDiff_arcStep (δ : ℝ) : ContDiff ℝ ∞ (arcStep δ) := by
  refine ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul Complex.reCLM.contDiff).sub contDiff_const)).smul
    (ContDiff.add ?_ contDiff_const)).sub contDiff_const
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
    (contDiff_turnStep.comp (Complex.imCLM.contDiff.div_const δ)))).mul contDiff_const).cexp

theorem arcStep_eq_exp {δ : ℝ} {z : ℂ} (hz : 1 / 2 ≤ z.re) :
    arcStep δ z = Complex.exp ((π * turnStep (z.im / δ) : ℝ) * I) := by
  simp [arcStep, Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * z.re - 1 by linarith)]

theorem arcStep_eq_neg_one {δ : ℝ} (hδ : δ ≠ 0) {z : ℂ} (hz : |δ| ≤ |z.im|) :
    arcStep δ z = -1 := by
  have h : Complex.exp ((π * turnStep (z.im / δ) : ℝ) * I) = -1 := exp_turnStep_eq_neg_one (by
    rwa [abs_div, le_div_iff₀ (abs_pos.2 hδ), one_mul])
  rw [arcStep, h]
  simp

theorem arcStep_neg (δ : ℝ) (z : ℂ) : arcStep (-δ) z = starRingEnd ℂ (arcStep δ z) := by
  simp only [arcStep, div_neg, turnStep_neg, mul_neg, Complex.ofReal_neg, neg_mul,
    Complex.real_smul, map_sub, map_mul, map_add, map_one, Complex.conj_ofReal,
    ← Complex.exp_conj, Complex.conj_I]

theorem norm_arcStep {δ : ℝ} (hδ : δ ≠ 0) {z : ℂ} (hz : 1 / 2 < z.re ∨ |δ| < |z.im|) :
    ‖arcStep δ z‖ = 1 := by
  rcases hz with hz | hz
  · rw [arcStep_eq_exp hz.le]
    exact norm_exp_ofReal_mul_I _
  · rw [arcStep_eq_neg_one hδ hz.le, norm_neg, norm_one]

/-- On the circle, outside the half of it about one the imaginary part is large. -/
theorem lt_abs_im_of_re_le {z : ℂ} (hz : ‖z‖ = 1) (hre : |z.re| ≤ 1 / 2) : 1 / 2 < |z.im| := by
  have h : z.re * z.re + z.im * z.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hz, one_pow]
  by_contra! hi
  nlinarith [mul_self_le_mul_self (abs_nonneg z.re) hre, mul_self_le_mul_self (abs_nonneg z.im) hi,
    abs_mul_abs_self z.re, abs_mul_abs_self z.im]

theorem mem_arcStep_domain {δ : ℝ} (hδ : |δ| ≤ 1 / 2) {z : ℂ} (hz : ‖z‖ = 1) :
    1 / 2 < z.re ∨ |δ| < |z.im| ∨ z.re < -(1 / 2) := by
  by_cases h : |z.re| ≤ 1 / 2
  · exact .inr (.inl (hδ.trans_lt (lt_abs_im_of_re_le hz h)))
  · rcases lt_abs.1 (not_le.1 h) with h | h
    exacts [.inl h, .inr (.inr (by linarith))]

/-- Where the real part is below a quarter the step is minus one. -/
theorem arcStep_eq_neg_one_of_re {δ : ℝ} {z : ℂ} (hz : z.re ≤ 1 / 4) : arcStep δ z = -1 := by
  simp [arcStep, Real.smoothTransition.zero_of_nonpos (show 4 * z.re - 1 ≤ 0 by linarith)]

/-- Times the inverse of the identity the step has an angle on the circle. -/
theorem exists_arcStep_angle {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    ∃ w : ℂ → ℝ, ContinuousOn w {z | ‖z‖ = 1} ∧
      ∀ z : ℂ, ‖z‖ = 1 → arcStep δ z = z * (Circle.exp (w z) : ℂ) := by
  classical
  set w : ℂ → ℝ := fun z => if 0 ≤ z.re then π * turnStep (z.im / δ) - arg z else -arg (-z)
  have hpolar : ∀ z : ℂ, ‖z‖ = 1 → z * (Circle.exp (-arg z) : ℂ) = 1 := fun z hz => by
    have h1 := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at h1
    rw [Circle.coe_exp]
    nth_rw 1 [← h1]
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_neg_cancel, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero]
  refine ⟨w, ?_, fun z hz => ?_⟩
  · refine ContinuousOn.if (fun z hz => ?_) ?_ ?_
    · have hre : z.re = 0 := (frontier_le_subset_eq continuous_const continuous_re hz.2).symm
      have him : z.im = 1 ∨ z.im = -1 := by
        have h : z.re * z.re + z.im * z.im = 1 := by
          rw [← normSq_apply, normSq_eq_norm_sq, show ‖z‖ = 1 from hz.1, one_pow]
        rw [hre, mul_zero, zero_add] at h
        exact mul_self_eq_one_iff.1 h
      have h1 : turnStep δ⁻¹ = 1 := by
        rw [← one_div]
        have h2 : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
        rcases abs_turnStep_eq_one (le_trans h2 (le_abs_self _)) with h | h
        · exact h
        · linarith [(turnStep_pos (lt_of_lt_of_le one_pos h2)).1]
      rcases him with him | him
      · rw [show z = I from Complex.ext hre him, Complex.arg_I, Complex.arg_neg_I]
        simp [h1]
        ring
      · rw [show z = -I from Complex.ext (by simpa using hre) (by simpa using him), neg_neg,
          Complex.arg_I, Complex.arg_neg_I]
        simp [neg_div, turnStep_neg, h1]
        ring
    · refine fun z hz => (ContinuousAt.sub ?_ (Complex.continuousAt_arg ?_)).continuousWithinAt
      · exact (continuous_const.mul (contDiff_turnStep.continuous.comp
          (continuous_im.div_const δ))).continuousAt
      · have hre : 0 ≤ z.re :=
          (isClosed_le continuous_const continuous_re).closure_eq.le hz.2
        rw [Complex.mem_slitPlane_iff]
        by_contra! h
        have hz1 := hz.1
        rw [mem_ofPred, show z = 0 from Complex.ext (le_antisymm h.1 hre) h.2, norm_zero] at hz1
        exact zero_ne_one hz1
    · refine fun z hz => (((Complex.continuousAt_arg ?_).comp
        continuous_neg.continuousAt).neg).continuousWithinAt
      have hre : z.re ≤ 0 := closure_minimal (t := {y : ℂ | y.re ≤ 0})
        (fun _ hy => (not_le.1 hy).le) (isClosed_le continuous_re continuous_const) hz.2
      rw [Complex.mem_slitPlane_iff, neg_re, neg_im, neg_pos, neg_ne_zero]
      by_contra! h
      have hz1 := hz.1
      rw [mem_ofPred, show z = 0 from Complex.ext (le_antisymm hre h.1) h.2, norm_zero] at hz1
      exact zero_ne_one hz1
  · by_cases hre : 0 ≤ z.re
    · rw [show w z = π * turnStep (z.im / δ) + -arg z by simp [w, if_pos hre, sub_eq_add_neg],
        Circle.exp_add, Circle.coe_mul, mul_left_comm, hpolar z hz, mul_one, Circle.coe_exp]
      by_cases h : 1 / 2 ≤ z.re
      · exact arcStep_eq_exp h
      · have him : δ ≤ |z.im| := hδ'.trans (lt_abs_im_of_re_le hz (by
          rw [abs_of_nonneg hre]; linarith)).le
        rw [arcStep_eq_neg_one hδ.ne' (by rwa [abs_of_pos hδ])]
        exact (exp_turnStep_eq_neg_one (by
          rwa [abs_div, abs_of_pos hδ, le_div_iff₀ hδ, one_mul])).symm
    · rw [show w z = -arg (-z) from if_neg hre,
        arcStep_eq_neg_one_of_re (by linarith [not_le.1 hre])]
      have h := hpolar (-z) (by rwa [norm_neg])
      rw [neg_mul] at h
      exact (eq_neg_iff_add_eq_zero.2 (by linear_combination -h)).symm

namespace Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {ι : Type*}

/-- Disjoint sheets are, with chosen signs, one sheet of the piece without filled sutures; it has
values on the circle near the piece and the product class. -/
theorem exists_unionSheet [Fintype ι] [Nonempty ι] (ψ : ι → N → ℂ) (n : ι → ℤ)
    (hn : ∀ i, n i = 1 ∨ n i = -1)
    (hψ : ∀ i, ∃ Q : Piece N, Q.height = P.height ∧ Q.sign = P.sign ∧ Q.IsSheet (ψ i))
    (hd : ∀ i j, i ≠ j → Disjoint (P.sheet (ψ i)) (P.sheet (ψ j))) :
    ∃ (Q : Piece N) (φ : N → ℂ), Q.height = P.height ∧ Q.sign = P.sign ∧ Q.IsSheet φ ∧
      P.sheet φ = ⋃ i, P.sheet (ψ i) ∧
      HasLiftOn (fun x => sheetClass φ x * (∏ i, sheetClass (ψ i) x ^ n i)⁻¹) P.side ∧
      ∃ U, IsOpen U ∧ P.side ⊆ U ∧ ∀ x ∈ U, ‖φ x‖ = 1 := by
  classical
  choose R hRh hRs hR using hψ
  have hn1 : ∀ i, ∀ x ∈ P.side, ‖ψ i x‖ = 1 := fun i x hx =>
    (hR i).norm_eq_one x (show 0 ≤ (R i).height x by rw [hRh i]; exact hx)
  have hcont : ∀ i, Continuous (ψ i) := fun i => (hR i).contMDiff.continuous
  -- a width for which the arcs are disjoint on the piece
  obtain ⟨δ, hδ, hδ', hsep⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ x ∈ P.side, ∀ i j, i ≠ j →
      1 / 2 ≤ (ψ i x).re → |(ψ i x).im| ≤ δ → 1 / 2 ≤ (ψ j x).re → δ < |(ψ j x).im| := by
    let K : ι × ι → Set N := fun p => if p.1 = p.2 then ∅ else
      P.side ∩ {x | 1 / 2 ≤ (ψ p.1 x).re} ∩ {x | 1 / 2 ≤ (ψ p.2 x).re}
    let m : ι × ι → N → ℝ := fun p x => max |(ψ p.1 x).im| |(ψ p.2 x).im|
    have hm : ∀ p, Continuous (m p) := fun p =>
      (continuous_im.comp (hcont _)).abs.max (continuous_im.comp (hcont _)).abs
    have hb : ∀ p, ∃ c > (0 : ℝ), ∀ x ∈ K p, c ≤ m p x := fun p => by
      rcases (K p).eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, by simp [he]⟩
      have hp : p.1 ≠ p.2 := fun h => by simp [K, h] at hne
      have hKp : K p = P.side ∩ {x | 1 / 2 ≤ (ψ p.1 x).re} ∩ {x | 1 / 2 ≤ (ψ p.2 x).re} :=
        if_neg hp
      obtain ⟨x, hx, hmin⟩ := (hKp ▸ (P.isCompact_side.inter_right
        (isClosed_le continuous_const (continuous_re.comp (hcont _)))).inter_right
        (isClosed_le continuous_const (continuous_re.comp (hcont _))) : IsCompact (K p)
          ).exists_isMinOn hne (hm p).continuousOn
      refine ⟨m p x, lt_of_le_of_ne ((abs_nonneg _).trans (le_max_left _ _)) fun h0 => ?_,
        fun y hy => hmin hy⟩
      rw [hKp] at hx
      have hz : ∀ i, |(ψ i x).im| ≤ 0 → 1 / 2 ≤ (ψ i x).re → x ∈ P.sheet (ψ i) :=
        fun i hi hre => ⟨hx.1.1, (hR i).eq_one_of_im_eq_zero
          (show 0 ≤ (R i).height x by rw [hRh i]; exact hx.1.1) (abs_nonpos_iff.1 hi)
          (le_trans (by norm_num) hre)⟩
      exact disjoint_left.1 (hd _ _ hp) (hz _ (h0 ▸ le_max_left _ _) hx.1.2)
        (hz _ (h0 ▸ le_max_right _ _) hx.2)
    choose c hc hcK using hb
    obtain ⟨p, -, hmin⟩ := Finset.univ.exists_min_image c Finset.univ_nonempty
    refine ⟨min (c p / 2) (1 / 2), lt_min (half_pos (hc p)) one_half_pos, min_le_right _ _,
      fun x hx i j hij hi hi' hj => lt_of_not_ge fun hj' => ?_⟩
    have h := hcK (i, j) x (by simp only [K, if_neg hij]; exact ⟨⟨hx, hi⟩, hj⟩)
    have h' : m (i, j) x ≤ c p / 2 :=
      max_le (hi'.trans (min_le_left _ _)) (hj'.trans (min_le_left _ _))
    linarith [hmin (i, j) (Finset.mem_univ _), hc p]
  let d : ι → ℝ := fun i => (n i : ℝ) * δ
  have hd0 : ∀ i, |d i| = δ := fun i => by
    rcases hn i with h | h <;> simp [d, h, abs_of_pos hδ]
  have hdne : ∀ i, d i ≠ 0 := fun i h => hδ.ne' (by rw [← hd0 i, h, abs_zero])
  let s : ι → N → ℂ := fun i x => arcStep (d i) (ψ i x)
  let φ : N → ℂ := fun x => -∏ i, -s i x
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ :=
    (contDiff_prod fun i _ =>
        ((contDiff_arcStep (d i)).comp (contDiff_apply ℝ ℂ i)).neg).neg.contMDiff.comp
      (contMDiff_pi_space.2 fun i => (hR i).contMDiff)
  set U : Set N := ⋂ i, ψ i ⁻¹' {z | 1 / 2 < z.re ∨ δ < |z.im| ∨ z.re < -(1 / 2)}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    ((isOpen_lt continuous_const continuous_re).union ((isOpen_lt continuous_const
      continuous_im.abs).union (isOpen_lt continuous_re continuous_const))).preimage (hcont i)
  have hsU : P.side ⊆ U := fun x hx => mem_iInter.2 fun i => by
    have := mem_arcStep_domain (δ := d i) (by rw [hd0]; exact hδ') (hn1 i x hx)
    rwa [hd0] at this
  have hnorm : ∀ x ∈ U, ∀ i, ‖s i x‖ = 1 := fun x hx i => by
    rcases mem_iInter.1 hx i with h | h | h
    · exact norm_arcStep (hdne i) (.inl h)
    · exact norm_arcStep (hdne i) (.inr (by rwa [hd0]))
    · simp [s, arcStep_eq_neg_one_of_re (show (ψ i x).re ≤ 1 / 4 by linarith [h])]
  have hnφ : ∀ x ∈ U, ‖φ x‖ = 1 := fun x hx => by simp [φ, hnorm x hx]
  -- near each point of the piece one factor is left
  have hone : ∀ x ∈ P.side, ∃ i, φ =ᶠ[𝓝 x] s i ∧
      ∀ j, j ≠ i → x ∉ P.sheet (ψ j) := fun x hx => by
    obtain ⟨i, hi⟩ : ∃ i, ∀ j, j ≠ i →
        δ < |(ψ j x).im| ∨ (ψ j x).re < 1 / 4 := by
      by_cases h : ∃ i, 1 / 4 ≤ (ψ i x).re ∧ |(ψ i x).im| ≤ δ
      · obtain ⟨i, hi, hi'⟩ := h
        have big : ∀ k, 1 / 4 ≤ (ψ k x).re → |(ψ k x).im| ≤ δ → 1 / 2 ≤ (ψ k x).re :=
          fun k hk hk' => by
            by_contra! h
            have := lt_abs_im_of_re_le (hn1 k x hx) (by
              rw [abs_of_nonneg (by linarith)]; exact h.le)
            linarith
        refine ⟨i, fun j hj => ?_⟩
        by_contra! hc
        exact hc.1.not_gt (hsep x hx i j hj.symm (big i hi hi') hi' (big j hc.2 hc.1))
      · push Not at h
        exact ⟨Classical.arbitrary ι, fun j _ => (lt_or_ge (ψ j x).re (1 / 4)).symm.imp_left (h j)⟩
    refine ⟨i, ?_, fun j hj hxj => ?_⟩
    · have hev : ∀ j, j ≠ i → ∀ᶠ y in 𝓝 x, s j y = -1 := fun j hj => by
        rcases hi j hj with h | h
        · exact Eventually.mono
            ((isOpen_lt continuous_const (continuous_im.comp (hcont j)).abs).mem_nhds h)
            fun y hy => arcStep_eq_neg_one (hdne j) (by rw [hd0]; exact le_of_lt hy)
        · exact Eventually.mono
            ((isOpen_lt (continuous_re.comp (hcont j)) continuous_const).mem_nhds h)
            fun y hy => arcStep_eq_neg_one_of_re (le_of_lt hy)
      filter_upwards [eventually_all.2 fun j => (em (j = i)).elim
        (fun h => Eventually.of_forall fun y (h' : j ≠ i) => absurd h h')
        (fun h => (hev j h).mono fun y hy _ => hy)] with y hy
      show -∏ j, -s j y = s i y
      rw [Finset.prod_eq_single i (fun j _ hj => by rw [hy j hj, neg_neg])
        (fun h => absurd (Finset.mem_univ i) h), neg_neg]
    · rcases hi j hj with h | h <;> rw [hxj.2] at h <;> norm_num at h
      linarith
  have hss : ∀ i, ∀ x ∈ P.side, (s i x = 1 ↔ x ∈ P.sheet (ψ i)) := fun i x hx => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_cases hre : 1 / 2 ≤ (ψ i x).re
      · rw [show s i x = _ from arcStep_eq_exp hre, exp_turnStep_eq_one_iff, div_eq_zero_iff] at h
        exact ⟨hx, (hR i).eq_one_of_im_eq_zero (show 0 ≤ (R i).height x by rw [hRh i]; exact hx)
          (h.resolve_right (hdne i)) (le_trans (by norm_num) hre)⟩
      · have h' : s i x = -1 := by
          rcases le_or_gt (ψ i x).re (1 / 4) with h1 | h1
          · exact arcStep_eq_neg_one_of_re h1
          · refine arcStep_eq_neg_one (hdne i) ?_
            rw [hd0]
            exact hδ'.trans (lt_abs_im_of_re_le (hn1 i x hx) (by
              rw [abs_of_pos (by linarith)]; exact (not_le.1 hre).le)).le
        rw [h'] at h
        norm_num at h
    · show arcStep _ _ = 1
      rw [h.2, arcStep_eq_exp (by norm_num), exp_turnStep_eq_one_iff]
      simp
  have hsheet : P.sheet φ = ⋃ i, P.sheet (ψ i) := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun i x hx => ?_)
    · obtain ⟨i, hev, -⟩ := hone x hx.1
      exact mem_iUnion.2 ⟨i, (hss i x hx.1).1 (hev.self_of_nhds.symm.trans hx.2)⟩
    · obtain ⟨j, hev, hoff⟩ := hone x hx.1
      obtain rfl : i = j := by_contra fun h => hoff i h hx
      exact ⟨hx.1, hev.self_of_nhds.trans ((hss i x hx.1).2 hx)⟩
  -- on the sheet the imaginary part is that of one factor read through the step
  have hat : ∀ x, 0 ≤ P.height x → φ x = 1 → ∃ i, x ∈ P.sheet (ψ i) ∧
      ∃ g : ℝ → ℝ, ∃ c : ℝ, c ≠ 0 ∧ HasDerivAt g c (ψ i x).im ∧
        (fun y => (φ y).im) =ᶠ[𝓝 x] g ∘ fun y => (ψ i y).im := fun x hx h1 => by
    obtain ⟨i, hev, -⟩ := hone x hx
    have hxi := (hss i x hx).1 (hev.self_of_nhds.symm.trans h1)
    obtain ⟨c, hc, hder⟩ := exists_hasDerivAt_sin_turnStep hδ
    have him : (ψ i x).im = 0 := by simp [hxi.2]
    refine ⟨i, hxi, fun t => (n i : ℝ) * Real.sin (π * turnStep (t / δ)), (n i : ℝ) * c,
      mul_ne_zero (by rcases hn i with h | h <;> simp [h]) hc,
      by rw [him]; exact hder.const_mul _, ?_⟩
    filter_upwards [hev, (isOpen_lt continuous_const (continuous_re.comp (hcont i))).mem_nhds
      (show (1 / 2 : ℝ) < (ψ i x).re by rw [hxi.2]; norm_num)] with y hy hre
    show (φ y).im = _
    rw [hy, show s i y = _ from arcStep_eq_exp (le_of_lt hre),
      Complex.exp_ofReal_mul_I_im]
    rcases hn i with h | h <;> simp [d, h, div_neg, turnStep_neg]
  have hmd : ∀ i x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ i y).im) x := fun i x =>
    ((hR i).contMDiff_im x).mdifferentiableAt (by simp)
  have hsurj : ∀ c : ℝ, c ≠ 0 → Surjective (ContinuousLinearMap.toSpanSingleton ℝ c) :=
    fun c hc y => ⟨y / c, by simp [div_mul_cancel₀ y hc]⟩
  refine ⟨{ P with
      filled := ∅
      filled_subset := empty_subset _
      filled_components := fun x hx => hx.elim }, φ, rfl, rfl,
    ⟨hφ, fun x hx => hnφ x (hsU hx), fun x hx h1 h0 => ?_, fun x hx h1 => ?_,
      fun x hx hx' h1 => ?_, fun x hx => hx.elim⟩, hsheet, ?_, U, hU, hsU, hnφ⟩
  · obtain ⟨i, hxi, g, c, hc, hg, hev⟩ := hat x hx h1
    have hgu := (hg.hasFDerivAt.hasMFDerivAt.comp x (hmd i x).hasMFDerivAt
      ).congr_of_eventuallyEq hev
    refine (hR i).regular x (show 0 ≤ (R i).height x by rw [hRh i]; exact hx) hxi.2
      (ContinuousLinearMap.ext fun v => ?_)
    have h := DFunLike.congr_fun (hgu.mfderiv.symm.trans h0) v
    have hv : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ i y).im) x v) * c = 0 := h
    exact (mul_eq_zero.1 hv).resolve_right hc
  · obtain ⟨i, hxi, g, c, hc, hg, hev⟩ := hat x (le_of_eq hx.symm) h1
    refine surjective_mfderiv_postcomp
      (H := fun y => (P.height y, (ψ i y).im)) (Φ := Prod.map id g)
      ((P.isCompactSide.contMDiff x).mdifferentiableAt (by simp) |>.prodMk_space (hmd i x))
      ((hasFDerivAt_id _).prodMap _ hg.hasFDerivAt) (surjective_id.prodMap (hsurj c hc)) ?_ ?_
    · filter_upwards [hev] with y hy using Prod.ext rfl hy
    · have h := (hR i).transverse x (by rw [hRh i]; exact hx) hxi.2
      rwa [hRh i] at h
  · obtain ⟨i, hxi, g, c, hc, hg, hev⟩ := hat x (le_of_eq hx.symm) h1
    refine surjective_mfderiv_postcomp
      (H := fun y => (P.height y, P.sign y, (ψ i y).im))
      (Φ := Prod.map id (Prod.map id g))
      ((P.isCompactSide.contMDiff x).mdifferentiableAt (by simp) |>.prodMk_space
        (((P.contMDiff_sign x).mdifferentiableAt (by simp)).prodMk_space (hmd i x)))
      ((hasFDerivAt_id _).prodMap _ ((hasFDerivAt_id _).prodMap _ hg.hasFDerivAt))
      (surjective_id.prodMap (surjective_id.prodMap (hsurj c hc))) ?_ ?_
    · filter_upwards [hev] with y hy using Prod.ext rfl (Prod.ext rfl hy)
    · have h := (hR i).transverse_sutures x (by rw [hRh i]; exact hx)
        (by rw [hRs i]; exact hx') hxi.2
      rwa [hRh i, hRs i] at h
  -- the classes
  obtain ⟨w, hw, hwe⟩ := exists_arcStep_angle hδ hδ'
  have hfac : ∀ i, ∀ x ∈ P.side,
      sheetClass (s i) x = Circle.exp ((n i : ℝ) * w (ψ i x)) * sheetClass (ψ i) x ^ n i := by
    intro i x hx
    have hz := hn1 i x hx
    have key : arcStep δ (ψ i x) =
        ((Circle.exp (w (ψ i x)) * sheetClass (ψ i) x : Circle) : ℂ) := by
      rw [Circle.coe_mul, coe_sheetClass hz, hwe _ hz, mul_comm]
    refine Circle.ext ?_
    rw [coe_sheetClass (hnorm x (hsU hx) i)]
    rcases hn i with h | h
    · simp only [s, d, h, Int.cast_one, one_mul, zpow_one]
      exact key
    · simp only [s, d, h, Int.cast_neg, Int.cast_one, neg_mul, one_mul, zpow_neg, zpow_one,
        Circle.exp_neg, arcStep_neg, key, ← Circle.coe_inv_eq_conj, mul_inv]
  have hsum : ∀ f : ι → ℝ, Circle.exp (∑ i, f i) = ∏ i, Circle.exp (f i) := fun f =>
    map_sum Circle.expHom f Finset.univ
  refine ⟨fun x => ∑ i, ((n i : ℝ) * w (ψ i x) + π) + π, ?_, fun x hx => ?_⟩
  · refine (continuousOn_finsetSum _ fun i _ => ContinuousOn.add
      (ContinuousOn.mul continuousOn_const
      (hw.comp (hcont i).continuousOn fun x hx => hn1 i x hx)) continuousOn_const).add
      continuousOn_const
  · show Circle.exp _ = sheetClass φ x * _
    rw [eq_mul_inv_iff_mul_eq, Circle.exp_add, Circle.ext_iff,
      coe_sheetClass (hnφ x (hsU hx)), hsum]
    simp only [φ, Circle.coe_mul, Circle.coe_exp π, Complex.exp_pi_mul_I]
    rw [mul_neg_one, neg_mul, neg_inj, ← Circle.coe_mul, ← Finset.prod_mul_distrib]
    refine (map_prod Circle.coeHom _ _).trans ?_
    refine Finset.prod_congr rfl fun i _ => ?_
    show ((_ : Circle) : ℂ) = _
    rw [Circle.coe_mul, Circle.exp_add, Circle.coe_mul, Circle.coe_exp π, Complex.exp_pi_mul_I,
      ← coe_sheetClass (hnorm x (hsU hx) i), hfac i x hx, Circle.coe_mul]
    ring

end Piece

end Canon.Sutured

end
