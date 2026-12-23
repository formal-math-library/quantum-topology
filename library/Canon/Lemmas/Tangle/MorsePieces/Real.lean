/-
Smooth functions of one real variable near a regular point and near a non-degenerate critical
point.
-/
import Canon.Lemmas.Analysis.MorseReparam
import Canon.Lemmas.Analysis.NondegenerateCritical

/-!
# Local inverses and Morse coordinates of a function of one variable

The facts about a smooth function `h` of one real variable that cut a Morse tangle into pieces.

## Main results

* `MorsePieces.exists_localInverse`, `MorsePieces.exists_localInverse_slab`: near a point with
  `deriv h s₀ ≠ 0` the function has a local inverse that is a smooth function on the whole line.
* `MorsePieces.exists_isIncrDiffeo_sq`: the Morse lemma: near a non-degenerate critical point
  `s₀`, `h (φ u) = h s₀ ± u ^ 2` for an increasing diffeomorphism `φ` of the line with `φ 0 = s₀`.
* `MorsePieces.exists_window`: both local pictures, on a window of the point in the line.
-/

open Set Filter
open scoped ContDiff Topology

namespace MorsePieces

/-- A finite family of positive numbers has a positive lower bound. -/
theorem exists_pos_forall_le {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ δ > 0, ∀ i, δ ≤ f i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
    exact ⟨f i₀, hf i₀, hi₀⟩

variable {h : ℝ → ℝ}

/-- A smooth function with positive derivative at `s₀` has, on a closed interval `[p, q]` around
`s₀` contained in any given neighbourhood `(s₀ - r, s₀ + r)`, an inverse `σ` that is an increasing
diffeomorphism of the line. -/
theorem exists_localInverse_of_pos (hh : ContDiff ℝ ∞ h) {s₀ : ℝ} (h0 : 0 < deriv h s₀) {r : ℝ}
    (hr : 0 < r) :
    ∃ (σ : ℝ → ℝ) (p q : ℝ), TangleB.IsIncrDiffeo σ ∧ s₀ - r < p ∧ p < s₀ ∧ s₀ < q ∧ q < s₀ + r ∧
      (∀ s ∈ Icc p q, σ (h s) = s) ∧ (∀ t, σ t ∈ Icc p q → h (σ t) = t) ∧
      ∀ s ∈ Icc p q, 0 < deriv h s := by
  have hcont : Continuous (deriv h) := hh.continuous_deriv (by simp)
  have hopen : IsOpen {s | 0 < deriv h s} := isOpen_lt continuous_const hcont
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen s₀ h0
  have hρ : 0 < min ε r / 2 := half_pos (lt_min hε hr)
  have hρε : min ε r / 2 < ε := lt_of_lt_of_le (half_lt_self (lt_min hε hr)) (min_le_left _ _)
  have hρr : min ε r / 2 < r := lt_of_lt_of_le (half_lt_self (lt_min hε hr)) (min_le_right _ _)
  have hpos : ∀ s ∈ Icc (s₀ - min ε r / 2) (s₀ + min ε r / 2), 0 < deriv h s := by
    intro s hs
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1], (sub_le_iff_le_add'.2 hs.2).trans_lt hρε⟩
  obtain ⟨G, hG, hGh⟩ := TangleB.IsIncrDiffeo.exists_extension
    (a := s₀ - min ε r / 2) (b := s₀ + min ε r / 2) (by linarith) isOpen_univ (subset_univ _)
    hh.contDiffOn hpos
  refine ⟨Function.invFun G, s₀ - min ε r / 2, s₀ + min ε r / 2, hG.invFun, by linarith,
    by linarith, lt_add_of_pos_right _ hρ, by linarith, fun s hs => ?_, fun t ht => ?_, hpos⟩
  · rw [← hGh hs, hG.invFun_apply]
  · rw [← hGh ht, hG.apply_invFun]

/-- A smooth function has, near a point `s₀` at which its derivative does not vanish, a local
inverse `σ` that is a smooth function on the whole line: `σ (h s) = s` on a closed interval
`[p, q]` around `s₀`, contained in any given neighbourhood `(s₀ - r, s₀ + r)`, and `h (σ t) = t`
whenever `σ t` lies in `[p, q]`.  The derivative of `h` keeps its sign on `[p, q]`, and `σ` is
strictly increasing or strictly decreasing on the line according to this sign. -/
theorem exists_localInverse (hh : ContDiff ℝ ∞ h) {s₀ : ℝ} (h0 : deriv h s₀ ≠ 0) {r : ℝ}
    (hr : 0 < r) :
    ∃ (σ : ℝ → ℝ) (p q : ℝ), ContDiff ℝ ∞ σ ∧ s₀ - r < p ∧ p < s₀ ∧ s₀ < q ∧ q < s₀ + r ∧
      (∀ s ∈ Icc p q, σ (h s) = s) ∧ (∀ t, σ t ∈ Icc p q → h (σ t) = t) ∧
      (∀ s ∈ Icc p q, 0 < deriv h s₀ * deriv h s) ∧
      (0 < deriv h s₀ → StrictMono σ) ∧ (deriv h s₀ < 0 → StrictAnti σ) := by
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · have hd : deriv (fun s => -h s) = fun s => -deriv h s := funext fun s => deriv.fun_neg
    obtain ⟨σ, p, q, hσ, hp, hps, hsq, hq, h1, h2, h3⟩ :=
      exists_localInverse_of_pos (h := fun s => -h s) hh.neg (s₀ := s₀)
        (by rw [hd]; exact neg_pos.2 hneg) hr
    refine ⟨fun t => σ (-t), p, q, hσ.contDiff.comp contDiff_neg, hp, hps, hsq, hq,
      fun s hs => h1 s hs, fun t ht => ?_, fun s hs => ?_, fun h' => absurd h' (not_lt.2 hneg.le),
      fun _ x y hxy => hσ.strictMono (neg_lt_neg hxy)⟩
    · have := h2 (-t) ht
      linarith
    · have := h3 s hs
      rw [hd] at this
      exact mul_pos_of_neg_of_neg hneg (by linarith)
  · obtain ⟨σ, p, q, hσ, hp, hps, hsq, hq, h1, h2, h3⟩ := exists_localInverse_of_pos hh hpos hr
    exact ⟨σ, p, q, hσ.contDiff, hp, hps, hsq, hq, h1, h2, fun s hs => mul_pos hpos (h3 s hs),
      fun _ => hσ.strictMono, fun h' => absurd h' (not_lt.2 hpos.le)⟩

/-- The derivative of a differentiable right inverse `σ` of `h` near `t`, at a point where the
derivative of `h` does not vanish, is the inverse of the derivative of `h`. -/
theorem hasDerivAt_of_eventually_comp_eq {σ : ℝ → ℝ} {t : ℝ} (hh : DifferentiableAt ℝ h (σ t))
    (hσ : DifferentiableAt ℝ σ t) (he : ∀ᶠ x in 𝓝 t, h (σ x) = x) :
    HasDerivAt σ (deriv h (σ t))⁻¹ t := by
  have h1 : HasDerivAt (fun x => h (σ x)) (deriv h (σ t) * deriv σ t) t :=
    hh.hasDerivAt.comp t hσ.hasDerivAt
  have h2 : HasDerivAt (fun x => h (σ x)) 1 t :=
    (hasDerivAt_id t).congr_of_eventuallyEq (he.mono fun x hx => hx)
  have h3 : deriv h (σ t) * deriv σ t = 1 := h1.unique h2
  have h4 : deriv σ t = (deriv h (σ t))⁻¹ := eq_inv_of_mul_eq_one_right h3
  rw [← h4]
  exact hσ.hasDerivAt

/-- **The branch of a function through a regular point.**  A smooth function `h` has, near a
point `s₀` at which its derivative does not vanish, a local inverse `σ` that is a smooth function
on the whole line, with `σ (h s₀) = s₀`: on a closed interval `[p, q]` around `s₀`, contained in
any given neighbourhood `(s₀ - r, s₀ + r)`, `σ (h s) = s` and the derivative of `h` keeps its
sign; for `t` within `δ` of `h s₀` the point `σ t` lies in `(p, q)`, `h (σ t) = t`, and the
derivative of `σ` at `t` is the inverse of the derivative of `h` at `σ t`.  On the line, `σ` is
strictly increasing or strictly decreasing according to the sign of the derivative of `h` at
`s₀`. -/
theorem exists_localInverse_slab (hh : ContDiff ℝ ∞ h) {s₀ : ℝ} (h0 : deriv h s₀ ≠ 0) {r : ℝ}
    (hr : 0 < r) :
    ∃ (σ : ℝ → ℝ) (p q δ : ℝ), ContDiff ℝ ∞ σ ∧ s₀ - r < p ∧ p < s₀ ∧ s₀ < q ∧ q < s₀ + r ∧
      0 < δ ∧ σ (h s₀) = s₀ ∧
      (∀ s ∈ Icc p q, σ (h s) = s ∧ 0 < deriv h s₀ * deriv h s) ∧
      (∀ t, |t - h s₀| < δ → σ t ∈ Ioo p q ∧ h (σ t) = t ∧
        HasDerivAt σ (deriv h (σ t))⁻¹ t) ∧
      (0 < deriv h s₀ → StrictMono σ) ∧ (deriv h s₀ < 0 → StrictAnti σ) := by
  obtain ⟨σ, p, q, hσ, hp, hps, hsq, hq, h1, h2, h3, h4, h5⟩ := exists_localInverse hh h0 hr
  have hσ0 : σ (h s₀) = s₀ := h1 s₀ ⟨hps.le, hsq.le⟩
  have hev : ∀ᶠ t in 𝓝 (h s₀), σ t ∈ Ioo p q :=
    hσ.continuous.continuousAt.eventually (by rw [hσ0]; exact Ioo_mem_nhds hps hsq)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨σ, p, q, δ, hσ, hp, hps, hsq, hq, hδ, hσ0, fun s hs => ⟨h1 s hs, h3 s hs⟩,
    fun t ht => ?_, h4, h5⟩
  have hmem : σ t ∈ Ioo p q := hball (by rwa [Real.dist_eq])
  refine ⟨hmem, h2 t (Ioo_subset_Icc_self hmem), ?_⟩
  refine hasDerivAt_of_eventually_comp_eq (hh.differentiable (by simp) _)
    (hσ.differentiable (by simp) _) ?_
  have hopen : IsOpen {x : ℝ | |x - h s₀| < δ} :=
    isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  filter_upwards [hopen.mem_nhds ht] with x hx
  exact h2 x (Ioo_subset_Icc_self (hball (by rwa [Real.dist_eq])))

/-- **The Morse lemma in one variable.**  Near a non-degenerate critical point `s₀`, a smooth
function is its critical value plus or minus the square of a coordinate: there is an increasing
diffeomorphism `φ` of the line with `φ 0 = s₀` such that `h (φ u) = h s₀ ± u ^ 2` for `|u| ≤ δ`,
the sign being that of the second derivative at `s₀`. -/
theorem exists_isIncrDiffeo_sq (hh : ContDiff ℝ ∞ h) {s₀ : ℝ} (hc : deriv h s₀ = 0)
    (h2 : deriv (deriv h) s₀ ≠ 0) :
    ∃ (φ : ℝ → ℝ) (δ : ℝ), TangleB.IsIncrDiffeo φ ∧ φ 0 = s₀ ∧ 0 < δ ∧
      ∀ u ∈ Icc (-δ) δ, h (φ u) = h s₀ + SignType.sign (deriv (deriv h) s₀) * u ^ 2 := by
  -- the sign of the derivative on both sides of the critical point
  have key : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → deriv g s₀ = 0 → deriv (deriv g) s₀ < 0 →
      ∃ p q, p < s₀ ∧ s₀ < q ∧ (∀ t ∈ Ico p s₀, 0 < deriv g t) ∧
        ∀ t ∈ Ioc s₀ q, deriv g t < 0 := by
    intro g hg hgc hg2
    have hgd : Differentiable ℝ (deriv g) :=
      ((contDiff_infty_iff_deriv.1 hg).2).differentiable (by simp)
    have hs := hasDerivAt_iff_tendsto_slope.1 (hgd s₀).hasDerivAt
    have hev : ∀ᶠ s in 𝓝[≠] s₀, slope (deriv g) s₀ s < 0 := hs.eventually (gt_mem_nhds hg2)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hball⟩ := hev
    refine ⟨s₀ - ε / 2, s₀ + ε / 2, by linarith, lt_add_of_pos_right _ (div_pos hε zero_lt_two),
        fun t ht => ?_, fun t ht => ?_⟩
    · have hne : t ≠ s₀ := ne_of_lt ht.2
      have h1 := hball (y := t)
        (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
        hne
      rw [slope_def_field, hgc, sub_zero] at h1
      have h3 : t - s₀ < 0 := sub_neg.2 ht.2
      by_contra hcon
      rw [not_lt] at hcon
      exact not_le.2 h1 (div_nonneg_of_nonpos hcon h3.le)
    · have hne : t ≠ s₀ := ne_of_gt ht.1
      have h1 := hball (y := t)
        (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
        hne
      rw [slope_def_field, hgc, sub_zero] at h1
      have h3 : 0 < t - s₀ := sub_pos.2 ht.1
      by_contra hcon
      rw [not_lt] at hcon
      exact not_le.2 h1 (div_nonneg hcon h3.le)
  rcases lt_or_gt_of_ne h2 with hneg | hpos
  · obtain ⟨p, q, hp, hq, hl, hr⟩ := key hh hc hneg
    obtain ⟨a, ha, ha0, hfa⟩ := MorseReparam.exists_isIncrDiffeo_sq_of_max hh hp hq hc hneg hl hr
    have hap : a p < 0 := ha0 ▸ ha.strictMono hp
    have haq : 0 < a q := ha0 ▸ ha.strictMono hq
    refine ⟨Function.invFun a, min (-a p) (a q), ha.invFun, by rw [← ha0, ha.invFun_apply],
      lt_min (by linarith) haq, fun u hu => ?_⟩
    have h1 : a p ≤ u := (le_neg.2 (min_le_left (-a p) (a q))).trans hu.1
    have h2' : u ≤ a q := by linarith [hu.2, min_le_right (-a p) (a q)]
    have hmem : Function.invFun a u ∈ Icc p q := by
      constructor
      · have := ha.invFun.strictMono.monotone h1
        rwa [ha.invFun_apply] at this
      · have := ha.invFun.strictMono.monotone h2'
        rwa [ha.invFun_apply] at this
    rw [hfa _ hmem, ha.apply_invFun, sign_neg hneg]
    simp
    exact rfl
  · have hdn : deriv (fun t => -h t) = fun t => -deriv h t := funext fun t => deriv.fun_neg
    have hddn : deriv (deriv fun t => -h t) s₀ = -deriv (deriv h) s₀ := by
      rw [hdn]
      exact deriv.fun_neg
    obtain ⟨p, q, hp, hq, hl, hr⟩ := key (g := fun t => -h t) hh.neg (by rw [hdn]; simp [hc])
      (by rw [hddn]; exact neg_lt_zero.2 hpos)
    obtain ⟨a, ha, ha0, hfa⟩ := MorseReparam.exists_isIncrDiffeo_sq_of_min hh hp hq hc hpos
      (fun t ht => by have := hl t ht; rw [hdn] at this; linarith)
      (fun t ht => by have := hr t ht; rw [hdn] at this; linarith)
    have hap : a p < 0 := ha0 ▸ ha.strictMono hp
    have haq : 0 < a q := ha0 ▸ ha.strictMono hq
    refine ⟨Function.invFun a, min (-a p) (a q), ha.invFun, by rw [← ha0, ha.invFun_apply],
      lt_min (neg_pos.2 hap) haq, fun u hu => ?_⟩
    have h1 : a p ≤ u := (le_neg.2 (min_le_left (-a p) (a q))).trans hu.1
    have h2' : u ≤ a q := hu.2.trans (min_le_right (-a p) (a q))
    have hmem : Function.invFun a u ∈ Icc p q := by
      constructor
      · have := ha.invFun.strictMono.monotone h1
        rwa [ha.invFun_apply] at this
      · have := ha.invFun.strictMono.monotone h2'
        rwa [ha.invFun_apply] at this
    rw [hfa _ hmem, ha.apply_invFun, sign_pos hpos]
    simp

/-- **The window of a point in its level.**  Let `s₀` be a regular point or a non-degenerate
critical point of the smooth function `h`.  Then `s₀` has a window `(p, q)`, inside any given
neighbourhood `(s₀ - r, s₀ + r)`, and there is a `δ > 0`, such that:

* if `s₀` is a regular point, the window carries a branch: a smooth function `σ` on the line
  with `σ (h s) = s` on `[p, q]`, where the derivative of `h` keeps its sign, and with
  `σ t` in the window and `h (σ t) = t` for `t` within `δ` of `h s₀`;
* if `s₀` is a critical point, the window is the image of `(-η, η)` under an increasing
  diffeomorphism `φ` of the line with `φ 0 = s₀` and `h (φ u) = h s₀ ± u ^ 2` for `|u| ≤ η`, the
  sign being that of the second derivative at `s₀`, and `δ ≤ η ^ 2`. -/
theorem exists_window (hh : ContDiff ℝ ∞ h) {s₀ : ℝ}
    (hM : deriv h s₀ = 0 → deriv (deriv h) s₀ ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ p q δ : ℝ, s₀ - r < p ∧ p < s₀ ∧ s₀ < q ∧ q < s₀ + r ∧ 0 < δ ∧
      (deriv h s₀ ≠ 0 → ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ σ (h s₀) = s₀ ∧
        (∀ s ∈ Icc p q, σ (h s) = s ∧ 0 < deriv h s₀ * deriv h s) ∧
        (∀ t, |t - h s₀| < δ → σ t ∈ Ioo p q ∧ h (σ t) = t ∧
          HasDerivAt σ (deriv h (σ t))⁻¹ t) ∧
        (0 < deriv h s₀ → StrictMono σ) ∧ (deriv h s₀ < 0 → StrictAnti σ)) ∧
      (deriv h s₀ = 0 → ∃ (φ : ℝ → ℝ) (η : ℝ), TangleB.IsIncrDiffeo φ ∧ 0 < η ∧ δ ≤ η ^ 2 ∧
        φ 0 = s₀ ∧ φ (-η) = p ∧ φ η = q ∧
        ∀ u ∈ Icc (-η) η, h (φ u) = h s₀ + SignType.sign (deriv (deriv h) s₀) * u ^ 2) := by
  by_cases hc : deriv h s₀ = 0
  · obtain ⟨φ, δc, hφ, hφ0, hδc, hsq⟩ := exists_isIncrDiffeo_sq hh hc (hM hc)
    obtain ⟨η', hη', hcont⟩ := Metric.continuousAt_iff.1 hφ.contDiff.continuous.continuousAt r hr
    have hη : 0 < min δc (η' / 2) := lt_min hδc (half_pos hη')
    have hηη' : min δc (η' / 2) < η' := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη')
    have h1 : |φ (-min δc (η' / 2)) - s₀| < r := by
      have := hcont (x := -min δc (η' / 2)) (by
        rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hη]
        exact hηη')
      rwa [Real.dist_eq, hφ0] at this
    have h2 : |φ (min δc (η' / 2)) - s₀| < r := by
      have := hcont (x := min δc (η' / 2)) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hη]
        exact hηη')
      rwa [Real.dist_eq, hφ0] at this
    have h3 : φ (-min δc (η' / 2)) < s₀ := hφ0 ▸ hφ.strictMono (neg_lt_zero.2 hη)
    have h4 : s₀ < φ (min δc (η' / 2)) := hφ0 ▸ hφ.strictMono hη
    refine ⟨φ (-min δc (η' / 2)), φ (min δc (η' / 2)), min δc (η' / 2) ^ 2,
      by linarith [(abs_lt.1 h1).1], h3, h4, by linarith [(abs_lt.1 h2).2], pow_pos hη 2,
      fun hne => absurd hc hne, fun _ => ⟨φ, min δc (η' / 2), hφ, hη, le_rfl, hφ0, rfl, rfl,
        fun u hu => hsq u ⟨?_, ?_⟩⟩⟩
    · exact (neg_le_neg (min_le_left δc (η' / 2))).trans hu.1
    · linarith [hu.2, min_le_left δc (η' / 2)]
  · obtain ⟨σ, p, q, δ, hσ, hp, hps, hsq, hq, hδ, hσ0, h1, h2, h3, h4⟩ :=
      exists_localInverse_slab hh hc hr
    exact ⟨p, q, δ, hp, hps, hsq, hq, hδ, fun _ => ⟨σ, hσ, hσ0, h1, h2, h3, h4⟩,
      fun h0 => absurd h0 hc⟩

/-! ### Intervals without critical point -/

/-- On an interval without critical point the derivative of a smooth function keeps its sign. -/
theorem forall_deriv_pos_or_forall_deriv_neg (hh : ContDiff ℝ ∞ h) {a b : ℝ}
    (hreg : ∀ x ∈ Ioo a b, deriv h x ≠ 0) :
    (∀ x ∈ Ioo a b, 0 < deriv h x) ∨ (∀ x ∈ Ioo a b, deriv h x < 0) := by
  have hcont : Continuous (deriv h) := hh.continuous_deriv (by simp)
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  push Not at h1 h2
  obtain ⟨x, hx, hx0⟩ := h1
  obtain ⟨y, hy, hy0⟩ := h2
  have hsub : uIcc x y ⊆ Ioo a b := ordConnected_Ioo.uIcc_subset hx hy
  have h0 : (0 : ℝ) ∈ uIcc (deriv h x) (deriv h y) := mem_uIcc.2 (Or.inl ⟨hx0, hy0⟩)
  obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc hcont.continuousOn h0
  exact hreg z (hsub hz) hz0

/-- A smooth function without critical point inside an interval is strictly monotone on the
closed interval. -/
theorem strictMonoOn_or_strictAntiOn (hh : ContDiff ℝ ∞ h) {a b : ℝ}
    (hreg : ∀ x ∈ Ioo a b, deriv h x ≠ 0) :
    StrictMonoOn h (Icc a b) ∨ StrictAntiOn h (Icc a b) := by
  rcases forall_deriv_pos_or_forall_deriv_neg hh hreg with hpos | hneg
  · exact Or.inl (strictMonoOn_of_deriv_pos (convex_Icc a b) hh.continuous.continuousOn
      fun x hx => hpos x (by rwa [interior_Icc] at hx))
  · exact Or.inr (strictAntiOn_of_deriv_neg (convex_Icc a b) hh.continuous.continuousOn
      fun x hx => hneg x (by rwa [interior_Icc] at hx))

/-- A smooth function without critical point inside an interval is injective on the closed
interval. -/
theorem injOn_Icc (hh : ContDiff ℝ ∞ h) {a b : ℝ} (hreg : ∀ x ∈ Ioo a b, deriv h x ≠ 0) :
    InjOn h (Icc a b) := by
  rcases strictMonoOn_or_strictAntiOn hh hreg with hm | hm
  · exact hm.injOn
  · exact hm.injOn

/-- A smooth function without critical point inside an interval maps the open interval into the
open interval between its values at the ends. -/
theorem mem_Ioo_min_max (hh : ContDiff ℝ ∞ h) {a b : ℝ} (hreg : ∀ x ∈ Ioo a b, deriv h x ≠ 0)
    {x : ℝ} (hx : x ∈ Ioo a b) : h x ∈ Ioo (min (h a) (h b)) (max (h a) (h b)) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, (hx.1.trans hx.2).le⟩
  have hb : b ∈ Icc a b := ⟨(hx.1.trans hx.2).le, le_rfl⟩
  have hxI : x ∈ Icc a b := Ioo_subset_Icc_self hx
  rcases strictMonoOn_or_strictAntiOn hh hreg with hm | hm
  · have h1 := hm ha hxI hx.1
    have h2 := hm hxI hb hx.2
    rw [min_eq_left (h1.trans h2).le, max_eq_right (h1.trans h2).le]
    exact ⟨h1, h2⟩
  · have h1 := hm ha hxI hx.1
    have h2 := hm hxI hb hx.2
    rw [min_eq_right (h2.trans h1).le, max_eq_left (h2.trans h1).le]
    exact ⟨h2, h1⟩

/-- A smooth function without critical point inside an interval takes every value strictly
between its values at the ends at a point of the open interval. -/
theorem exists_mem_Ioo_eq (hh : ContDiff ℝ ∞ h) {a b : ℝ} (hab : a < b)
    (hreg : ∀ x ∈ Ioo a b, deriv h x ≠ 0) {t : ℝ}
    (ht : t ∈ Ioo (min (h a) (h b)) (max (h a) (h b))) : ∃ x ∈ Ioo a b, h x = t := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  rcases strictMonoOn_or_strictAntiOn hh hreg with hm | hm
  · have h1 := hm ha hb hab
    rw [min_eq_left h1.le, max_eq_right h1.le] at ht
    exact intermediate_value_Ioo hab.le hh.continuous.continuousOn ht
  · have h1 := hm ha hb hab
    rw [min_eq_right h1.le, max_eq_left h1.le] at ht
    exact intermediate_value_Ioo' hab.le hh.continuous.continuousOn ht

/-- The inverse on an open interval without critical point of a smooth function is a left
inverse there. -/
theorem invFunOn_apply (hh : ContDiff ℝ ∞ h) {a b : ℝ} (hreg : ∀ x ∈ Ioo a b, deriv h x ≠ 0)
    {x : ℝ} (hx : x ∈ Ioo a b) : Function.invFunOn h (Ioo a b) (h x) = x := by
  have hex : ∃ y ∈ Ioo a b, h y = h x := ⟨x, hx, rfl⟩
  exact injOn_Icc hh hreg (Ioo_subset_Icc_self (Function.invFunOn_mem hex))
    (Ioo_subset_Icc_self hx) (Function.invFunOn_eq hex)

/-- The inverse on an open interval without critical point of a smooth function is smooth on the
open interval between the values of the function at the ends. -/
theorem contDiffOn_invFunOn (hh : ContDiff ℝ ∞ h) {a b : ℝ} (hab : a < b)
    (hreg : ∀ x ∈ Ioo a b, deriv h x ≠ 0) :
    ContDiffOn ℝ ∞ (Function.invFunOn h (Ioo a b)) (Ioo (min (h a) (h b)) (max (h a) (h b))) := by
  intro t ht
  obtain ⟨x, hx, rfl⟩ := exists_mem_Ioo_eq hh hab hreg ht
  obtain ⟨σ, p, q, δ, hσ, hp, hps, hsq, hq, hδ, hσ0, h1, h2, -, -⟩ :=
    exists_localInverse_slab hh (hreg x hx) (r := min (x - a) (b - x))
      (lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2))
  have hev : ∀ᶠ t' in 𝓝 (h x), Function.invFunOn h (Ioo a b) t' = σ t' := by
    have hopen : IsOpen {t' : ℝ | |t' - h x| < δ} :=
      isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
    filter_upwards [hopen.mem_nhds (by simpa using hδ)] with t' ht'
    obtain ⟨hm, he, -⟩ := h2 t' ht'
    have hm' : σ t' ∈ Ioo a b :=
      ⟨((le_sub_comm.1 (min_le_left (x - a) (b - x))).trans hp.le).trans_lt hm.1,
        by linarith [hm.2, min_le_right (x - a) (b - x)]⟩
    have := invFunOn_apply hh hreg hm'
    rwa [he] at this
  exact (hσ.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt

end MorsePieces
