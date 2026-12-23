/-
Slides of attaching links which are given in a chart of the level.
-/
import Canon.Lemmas.Kirby.BandSumChart
import Canon.Lemmas.Links5.Proofs.Cerf.WrapBand
import Canon.Published5.Cerf.HandleMove

/-!
# Slides in a chart

In a chart of the level one solid torus of an attaching link runs over the line `y = -3` and another
one round the unit circle, both framed by the height.  If in another attaching link the first of
these runs over the arc `wrapArc`, then it has been slid over the second one.

## Main results

* `Links5.Cerf.isSlide_of_chart`.
-/

open Set Filter Function Metric Manifold HandleCalculus HandleCalculus.Cerf
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {N₁ N₂ : Published5.Cerf.AttachingLink M} {Φ : ℂ × ℝ → M}

/-- The domain of a slide is open. -/
theorem isOpen_slideDomain : IsOpen slideDomain := by
  have hre : Continuous fun p : ℂ × ℝ => |p.1.re| := by fun_prop
  have him : Continuous fun p : ℂ × ℝ => |p.1.im| := by fun_prop
  have hn : Continuous fun p : ℂ × ℝ => ‖p.1‖ := by fun_prop
  have hq : Continuous fun p : ℂ × ℝ => |p.2| := by fun_prop
  exact (isOpen_lt continuous_const hn).inter ((isOpen_lt hre continuous_const).inter
    ((isOpen_lt him continuous_const).inter (isOpen_lt hq continuous_const)))

/-- The heights of the parallels. -/
theorem abs_div_lt_one {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : |u / 64| < 1 := by
  rw [abs_lt]
  constructor <;> linarith [hu.1, hu.2]

/-- The parallels over the line lie in the domain of a slide. -/
theorem line_mem_slideDomain {x u : ℝ} (hx : |x| < 8) (hu : u ∈ Icc (0 : ℝ) 1) :
    ((⟨x, -3⟩ : ℂ), u / 64) ∈ slideDomain :=
  ⟨lt_of_lt_of_le (by norm_num) (Complex.abs_im_le_norm _), hx, by norm_num, abs_div_lt_one hu⟩

/-- The solid torus about the circle lies in the domain of a slide. -/
theorem circle_mem_slideDomain (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (((1 - 3 * w.im / 64 : ℝ) : ℂ) * Circle.exp t, (3 * w.re - 2) / 64) ∈ slideDomain := by
  have h1 := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have h2 := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  have hn : ‖((1 - 3 * w.im / 64 : ℝ) : ℂ) * Circle.exp t‖ = 1 - 3 * w.im / 64 := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
  have h3 := (Complex.abs_re_le_norm (((1 - 3 * w.im / 64 : ℝ) : ℂ) * Circle.exp t)).trans_eq hn
  have h4 := (Complex.abs_im_le_norm (((1 - 3 * w.im / 64 : ℝ) : ℂ) * Circle.exp t)).trans_eq hn
  refine ⟨hn.symm ▸ by linarith, h3.trans_lt (by linarith), h4.trans_lt (by linarith), ?_⟩
  show |(3 * w.re - 2) / 64| < 1
  rw [abs_lt]
  constructor <;> linarith

/-- **A slide in a chart.**  In the chart `Φ` the solid torus `i` runs over the line `y = -3` and
the solid torus `j` round the unit circle.  In the second attaching link the solid torus `i` runs in
the chart over `wrapArc`, and the others are thinner at most. -/
theorem isSlide_of_chart {e : Fin N₁.numTubes ≃ Fin N₂.numTubes} {i j : Fin N₁.numTubes}
    (hij : i ≠ j) (hcut : N₂.cut = N₁.cut)
    (htube : ∀ k, k ≠ i → ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
      N₂.tube (e k) (t, w) = N₁.tube k (t, r * w))
    (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 4) ∞ Φ slideDomain) (hinj : InjOn Φ slideDomain)
    (himm : ∀ p ∈ slideDomain, Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) Φ p))
    (hlev : ∀ p ∈ slideDomain, N₁.cut (Φ p) = 0)
    (hwin : ∀ t : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, N₁.tube i (t, u) ∈ Φ '' slideDomain →
      ∃ (x : ℝ) (n : ℤ), |x| < 8 ∧ t = x / 16 + n * (2 * π))
    (hline : ∀ x : ℝ, |x| < 8 → ∀ u ∈ Icc (0 : ℝ) 1,
      N₁.tube i ((x / 16 : ℝ), u) = Φ (⟨x, -3⟩, u / 64))
    (hcirc : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → N₁.tube j (t, w) =
      Φ (((1 - 3 * w.im / 64 : ℝ) : ℂ) * Circle.exp t, (3 * w.re - 2) / 64))
    (hmiss : ∀ k, k ≠ i → k ≠ j → ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → N₁.tube k (t, w) ∉ Φ '' slideDomain)
    (hwrap : ∀ x : ℝ, |x| < 15 / 2 → ∀ u ∈ Icc (0 : ℝ) 1,
      N₂.tube (e i) ((x / 16 : ℝ), u) = Φ (wrapArc x, u / 64))
    (hkeep : ∀ t : ℝ, ∀ u ∈ Icc (0 : ℝ) 1,
      (¬ ∃ (x : ℝ) (n : ℤ), |x| < 15 / 2 ∧ t = x / 16 + n * (2 * π)) →
        N₂.tube (e i) (t, u) = N₁.tube i (t, u)) : N₁.IsSlide N₂ := by
  obtain ⟨G, hG, hGm, hGd, hG1⟩ := exists_thick_band
  have hπ := Real.pi_pos
  set b : ℝ × ℝ × ℝ → M := fun p => Φ (G p) with hbdef
  have hop := isOpen_slideDomain
  have hb : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) ∞ b := hΦ.comp_contMDiff hG.contMDiff hGm
  have hbd : ∀ p, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) b p) := fun p => by
    rw [show b = Φ ∘ G from rfl, mfderiv_comp p ((hΦ.contMDiffAt
      (hop.mem_nhds (hGm p))).mdifferentiableAt (by simp)) (hG.contMDiff.mdifferentiableAt
        (n := ∞) (by simp)), mfderiv_eq_fderiv]
    exact (himm _ (hGm p)).comp (hGd p)
  have hτ : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → |2 * t - 1| ≤ 1 := fun {t} ht => by
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2]
  have hbi : InjOn b (Icc 0 1) := fun p hp q hq h => by
    have h1 := hinj (hGm p) (hGm q) h
    rw [hG1 p hp, hG1 q hq, Prod.mk.injEq] at h1
    obtain ⟨h2, h3⟩ := wrapBand_injective (hτ ⟨hp.1.2.2, hp.2.2.2⟩) (hτ ⟨hq.1.2.2, hq.2.2.2⟩) h1.1
    exact Prod.ext (by linarith [h1.2]) (Prod.ext h2 (by linarith))
  -- the points of the chart
  have hdl : ∀ {x u : ℝ}, |x| < 8 → u ∈ Icc (0 : ℝ) 1 → ((⟨x, -3⟩ : ℂ), u / 64) ∈ slideDomain :=
    fun {x u} => line_mem_slideDomain
  have hdc : ∀ (t : ℝ) {w : ℂ}, ‖w‖ ≤ 1 →
      (((1 - 3 * w.im / 64 : ℝ) : ℂ) * Circle.exp t, (3 * w.re - 2) / 64) ∈ slideDomain :=
    fun t {w} => circle_mem_slideDomain t
  have hdw : ∀ {x u : ℝ}, |x| < 15 / 2 → u ∈ Icc (0 : ℝ) 1 →
      (wrapArc x, u / 64) ∈ slideDomain := fun {x u} hx hu => by
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    rw [← pullArc_one]
    exact ⟨half_lt_norm_pullArc h1 x, (abs_re_pullArc_le h1 x).trans_lt
      (max_lt (by norm_num) (by linarith)), (abs_im_pullArc_le h1 x).trans_lt (by norm_num),
      abs_div_lt_one hu⟩
  -- the parallels of the circle
  have hpar : ∀ t : ℝ, ∀ u ∈ Icc (0 : ℝ) 1,
      N₁.tube j (t, ((2 + u) / 3 : ℝ)) = Φ (Circle.exp t, u / 64) := fun t u hu => by
    rw [hcirc t _ (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hu.1, hu.2])]
    have e : 3 * ((2 + u) / 3) - 2 = u := by ring
    simp [e]
  have hper : ∀ (N : Published5.Cerf.AttachingLink M) k (t : ℝ) (w : ℂ) (n : ℤ),
      N.tube k (t + n * (2 * π), w) = N.tube k (t, w) := fun N k t w n =>
    apply_add_int (N.isTubeFamily.periodic k) n t w
  refine ⟨e, i, j, b, ?_⟩
  refine ⟨hij, hcut, htube, hb, hbi, fun p _ => hbd p, fun p _ => hlev _ (hGm p), ?_, ?_, ?_, ?_⟩
  · intro p hp k hk t w hw h
    rcases eq_or_ne k j with rfl | hkj
    · rw [hcirc t w (by linarith)] at h
      have h1 := congrArg Prod.snd (hinj (hGm p) (hdc t (by linarith)) h)
      rw [hG1 p hp] at h1
      have h2 := (abs_le.1 (Complex.abs_re_le_norm w)).2
      have h3 : p.1 = 3 * w.re - 2 := by linarith
      linarith [hp.1.1, show (0 : ℝ × ℝ × ℝ).1 = 0 from rfl]
    · exact hmiss k hk hkj t w (by linarith) (h ▸ ⟨G p, hGm p, rfl⟩)
  · intro p hp t u hu h
    obtain ⟨x, n, hx, rfl⟩ := hwin t u hu (h ▸ ⟨G p, hGm p, rfl⟩)
    rw [hper, hline x hx u hu] at h
    have h1 := congrArg Prod.fst (hinj (hGm p) (hdl hx hu) h)
    rw [hG1 p hp] at h1
    exact wrapBand_im_eq_iff.1 (congrArg Complex.im h1)
  · intro p hp t u hu h
    rw [hcirc t u (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hu.1, hu.2])] at h
    have h1 := congrArg Prod.fst (hinj (hGm p) (hdc t (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hu.1, hu.2])) h)
    rw [hG1 p hp] at h1
    refine eq_one_of_norm_wrapBand hp.2.2.1 (hτ ⟨hp.1.2.2, hp.2.2.2⟩) ?_
    rw [show wrapBand p.2.1 (2 * p.2.2 - 1) = _ from h1]
    simp
  · intro u w w' hu0 hw hw'
    have hu : u ∈ Icc (0 : ℝ) 1 := ⟨hu0, by
      have h := mem_closedBall_zero_iff.1 w.2
      rw [hw, Complex.norm_real, Real.norm_eq_abs] at h
      exact (le_abs_self u).trans h⟩
    have hk₁ : (N₁.parallel i w).carrier = range fun t : ℝ => N₁.tube i (t, u) := by
      rw [Kirby.carrier_knot, ← hw]
      rfl
    have hk₂ : (N₁.parallel j w').carrier = range fun t : ℝ => Φ (Circle.exp t, u / 64) := by
      rw [Kirby.carrier_knot]
      refine congrArg range (funext fun t => ?_)
      rw [← hpar t u hu]
      show N₁.tube j (t, w') = _
      rw [hw']
      push_cast
      rfl
    have hk : (N₂.parallel (e i) w).carrier = range fun t : ℝ => N₂.tube (e i) (t, u) := by
      rw [Kirby.carrier_knot, ← hw]
      rfl
    -- the slice of the thickened band
    have hmem : ∀ {p : ℝ × ℝ}, p ∈ Icc (0 : ℝ × ℝ) 1 → (u, p) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
      fun {p} hp => ⟨⟨hu.1, hp.1⟩, hu.2, hp.2⟩
    have hbu : ∀ {p : ℝ × ℝ}, p ∈ Icc (0 : ℝ × ℝ) 1 →
        G (u, p) = (wrapBand p.1 (2 * p.2 - 1), u / 64) := fun {p} hp => hG1 _ (hmem hp)
    have hdc' : ∀ t : ℝ, ((Circle.exp t : ℂ), u / 64) ∈ slideDomain := fun t => by
      have h1 : |((2 + u) / 3 : ℝ)| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hu.1, hu.2]
      have h := hdc t (w := ((2 + u) / 3 : ℝ)) (by rwa [Complex.norm_real, Real.norm_eq_abs])
      have e : 3 * ((2 + u) / 3) - 2 = u := by ring
      simpa [e] using h
    have hpt : ∀ {s τ : ℝ}, s ∈ Icc (0 : ℝ) 1 → |τ| < 1 → (s, (τ + 1) / 2) ∈ Icc (0 : ℝ × ℝ) 1 ∧
        (τ + 1) / 2 ∈ Ioo (0 : ℝ) 1 ∧ b (u, s, (τ + 1) / 2) = Φ (wrapBand s τ, u / 64) :=
      fun {s τ} hs hτ' => by
        obtain ⟨h1, h2⟩ := abs_lt.1 hτ'
        have h3 : (τ + 1) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have hp : (s, (τ + 1) / 2) ∈ Icc (0 : ℝ × ℝ) 1 := ⟨⟨hs.1, h3.1.le⟩, hs.2, h3.2.le⟩
        refine ⟨hp, h3, ?_⟩
        show Φ (G (u, _)) = _
        rw [hbu hp, show 2 * ((τ + 1) / 2) - 1 = τ by ring]
    have hι : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun p : ℝ × ℝ => (u, p) :=
      (contDiff_const.prodMk contDiff_id).contMDiff
    rw [Kirby.IsBandSum, Kirby.IsBand, hk₁, hk₂, hk]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · exact hb.comp hι
    · exact fun p hp q hq h => congrArg Prod.snd (hbi (hmem hp) (hmem hq) h)
    · intro p _
      rw [show (fun p => b (u, p)) = b ∘ fun p : ℝ × ℝ => (u, p) from rfl,
        mfderiv_comp p (hb.mdifferentiable (by simp) _) (hι.mdifferentiable (by simp) p),
        mfderiv_eq_fderiv]
      refine (hbd (u, p)).comp ?_
      show Injective (fderiv ℝ (fun p : ℝ × ℝ => (u, p)) p)
      rw [(hasFDerivAt_prodMk_right u p).fderiv]
      exact fun v v' h => congrArg Prod.snd h
    · refine fun p hp => ⟨fun ⟨t, h⟩ => ?_, fun h0 => ?_⟩
      · obtain ⟨x, n, hx, rfl⟩ := hwin t u hu ⟨G (u, p), hGm _, h.symm⟩
        have h : N₁.tube i (x / 16 + n * (2 * π), u) = Φ (G (u, p)) := h
        rw [hper, hline x hx u hu, hbu hp] at h
        have h1 := congrArg Prod.fst (hinj (hdl hx hu) (hbu hp ▸ hGm (u, p)) h)
        exact wrapBand_im_eq_iff.1 (congrArg Complex.im h1).symm
      · refine ⟨Real.sin (π * (2 * p.2 - 1) / 6) / 16, ?_⟩
        show N₁.tube i _ = Φ (G (u, p))
        rw [hline _ ((Real.abs_sin_le_one _).trans_lt (by norm_num)) u hu, hbu hp, h0]
        simp [wrapBand]
    · refine fun p hp => ⟨fun ⟨t, h⟩ => ?_, fun h1 => ?_⟩
      · have h : Φ (Circle.exp t, u / 64) = Φ (G (u, p)) := h
        rw [hbu hp] at h
        have h1 := congrArg Prod.fst (hinj (hdc' t) (hbu hp ▸ hGm (u, p)) h)
        refine eq_one_of_norm_wrapBand hp.2.1 (hτ ⟨hp.1.2, hp.2.2⟩) ?_
        rw [show wrapBand p.1 (2 * p.2 - 1) = Circle.exp t from h1.symm, Circle.norm_coe]
      · refine ⟨π * (2 * p.2 - 1) / 6 - π / 2, ?_⟩
        show Φ _ = Φ (G (u, p))
        rw [hbu hp, h1, wrapBand_one, Circle.coe_exp]
        refine congrArg Φ (Prod.ext (Complex.ext ?_ ?_) rfl)
        · rw [Complex.exp_ofReal_mul_I_re, Real.cos_sub_pi_div_two]
        · rw [Complex.exp_ofReal_mul_I_im, Real.sin_sub_pi_div_two]
    · rw [Set.disjoint_left]
      rintro _ ⟨t, rfl⟩ ⟨t', h⟩
      have h : Φ (Circle.exp t', u / 64) = N₁.tube i (t, u) := h
      rw [← hpar t' u hu] at h
      refine hij (N₁.isTubeFamily.injective j i _ _ _ _ ?_ ?_ h).1.symm <;>
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le] <;> constructor <;> linarith [hu.1, hu.2]
    · rintro _ ⟨t, rfl⟩
      by_cases ht : ∃ (x : ℝ) (n : ℤ), |x| < 15 / 2 ∧ t = x / 16 + n * (2 * π)
      swap
      · exact .inl (.inl ⟨t, (hkeep t u hu ht).symm⟩)
      obtain ⟨x, n, hx, rfl⟩ := ht
      have e1 : N₂.tube (e i) (x / 16 + n * (2 * π), u) = Φ (wrapArc x, u / 64) := by
        rw [hper, hwrap x hx u hu]
      show N₂.tube (e i) (x / 16 + n * (2 * π), u) ∈ _
      rw [e1]
      rcases le_or_gt |x| 5 with h5 | h5
      · refine .inr ⟨π / 2 - π * x / 6, congrArg (fun z => Φ (z, u / 64)) ?_⟩
        rw [wrapArc_of_le_five h5, Circle.coe_exp]
        refine Complex.ext ?_ ?_
        · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two_sub]
        · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two_sub]
      rcases lt_or_ge |x| 6 with h6 | h6
      · obtain ⟨s, hs, τ, hτ', e2⟩ := exists_wrapBand_eq h5 h6
        obtain ⟨hp, -, h⟩ := hpt ⟨hs.1.le, hs.2.le⟩ hτ'
        exact .inl (.inr ⟨_, hp, h.trans (e2 ▸ rfl)⟩)
      · refine .inl (.inl ⟨wrapLine x / 16, ?_⟩)
        show N₁.tube i _ = _
        rw [hline _ ((abs_wrapLine_le x).trans_lt (by linarith)) u hu, wrapArc_of_six_le h6]
    · rintro _ ⟨⟨t, rfl⟩, ht⟩
      by_cases hx : ∃ (x : ℝ) (n : ℤ), |x| < 15 / 2 ∧ t = x / 16 + n * (2 * π)
      swap
      · exact ⟨t, hkeep t u hu hx⟩
      obtain ⟨x, n, hx, rfl⟩ := hx
      have e1 : N₁.tube i (x / 16 + n * (2 * π), u) = Φ (⟨x, -3⟩, u / 64) := by
        rw [hper, hline x (by linarith) u hu]
      rcases lt_or_ge |x| (1 / 2) with h2 | h2
      · obtain ⟨τ, hτ', e2⟩ := exists_wrapBand_zero_eq h2
        obtain ⟨-, hp, h⟩ := hpt (left_mem_Icc.2 zero_le_one) hτ'
        rw [e2] at h
        exact absurd ⟨_, ⟨rfl, hp⟩, h.trans e1.symm⟩ ht
      · obtain ⟨y, h6, h7, rfl⟩ := exists_wrapLine_eq h2
        refine ⟨y / 16, ?_⟩
        show N₂.tube (e i) _ = N₁.tube i _
        rw [e1, hwrap y (h7.trans_lt (max_lt (by norm_num) hx)) u hu, wrapArc_of_six_le h6]
    · rintro _ ⟨⟨t, rfl⟩, ht⟩
      rcases wrapArc_eq_or_wrapBand_eq t with ⟨x, hx, h⟩ | ⟨τ, hτ', h⟩
      · refine ⟨x / 16, ?_⟩
        show N₂.tube (e i) _ = Φ _
        rw [hwrap x (by linarith) u hu, h]
      · obtain ⟨-, hp, h'⟩ := hpt (right_mem_Icc.2 zero_le_one) hτ'
        exact absurd ⟨_, ⟨rfl, hp⟩, h'.trans (h ▸ rfl)⟩ ht
    · rw [Set.disjoint_left]
      rintro _ ⟨t, rfl⟩ ⟨p, ⟨hp, hp2⟩, h⟩
      have hp1 : p ∈ Icc (0 : ℝ × ℝ) 1 := by
        rcases hp with hp | hp
        · exact ⟨⟨hp.ge, hp2.1.le⟩, hp.trans_le zero_le_one, hp2.2.le⟩
        · exact ⟨⟨zero_le_one.trans hp.ge, hp2.1.le⟩, hp.le, hp2.2.le⟩
      have hp3 : |2 * p.2 - 1| < 1 := by
        rw [abs_lt]
        constructor <;> linarith [hp2.1, hp2.2]
      have h : Φ (G (u, p)) = N₂.tube (e i) (t, u) := h
      have hG2 := hbu hp1 ▸ hGm (u, p)
      by_cases hx : ∃ (x : ℝ) (n : ℤ), |x| < 15 / 2 ∧ t = x / 16 + n * (2 * π)
      · obtain ⟨x, n, hx, rfl⟩ := hx
        rw [hper, hwrap x hx u hu, hbu hp1] at h
        have h1 := (congrArg Prod.fst (hinj hG2 (hdw hx hu) h)).symm
        rcases hp with hp | hp
        · exact wrapArc_ne_wrapBand_zero hp3 (hp ▸ h1)
        · exact wrapArc_ne_wrapBand_one hp3 (hp ▸ h1)
      · rw [hkeep t u hu hx] at h
        obtain ⟨x, n, hx8, rfl⟩ := hwin t u hu ⟨G (u, p), hGm _, h⟩
        rw [hper, hline x hx8 u hu, hbu hp1] at h
        have h1 := congrArg Complex.re (congrArg Prod.fst (hinj hG2 (hdl hx8 hu) h))
        have h2 : Real.sin (π * (2 * p.2 - 1) / 6) = x := h1
        exact hx ⟨x, n, h2 ▸ (Real.abs_sin_le_one _).trans_lt (by norm_num), rfl⟩

end Links5.Cerf
