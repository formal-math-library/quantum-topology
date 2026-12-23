/-
The one-form of a guide from an edge to a handle tends to that of a constant edge.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideFront
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideLimit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideVector

/-!
# The ends of a guide

If the edge of a holomorphic disc tends to a point, then the one-form that turns the lines tends to
that of the constant edge, exponentially and with all derivatives. Near the page and at the end of
the neck the lines are not turned.

## Main result

* `SeibergWitten.HeegaardPlug.IsSqueeze.exists_norm_cutForm_sub_le`
-/

open Complex Filter Manifold MeasureTheory Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {w δ σ κ ℓ : ℝ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {P : ℂ → S}
  {ν : ℂ × ℝ → ℂ} {C : ℕ → ℝ} {f : ℝ × ℝ → ℂ} {μ d D : ℝ} {h : ℝ → ℝ}

/-- Near the page the curve is holomorphic. -/
theorem IsSqueeze.fderiv_edgeGuide_curve (hν : IsSqueeze w δ P ν)
    (hP : ∀ z : ℂ, |z.im| < δ → Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z))
    (hf : IsEdge σ κ ℓ C ν f) (hμ : 0 < μ) {x : ℝ × ℝ} (h0 : μ - ℓ < x.2) (h1 : x.2 < μ / 16)
    (hx : |(f (x.1, μ - x.2)).im| < δ) :
    let E := edgeGuide w σ μ d D ν h f
    E.curve x = f (x.1, μ - x.2) ∧ 0 < (E.turn (E.curve x, x.2)).im ∧
      fderiv ℝ E.curve x (0, 1) =
        -σ * quarterTurn (E.turn (E.curve x, x.2)) (fderiv ℝ E.curve x (1, 0)) := by
  intro E
  have h2 : E.curve =ᶠ[𝓝 x] fun y => f (y.1, μ - y.2) :=
    ((continuous_snd.continuousAt (x := x)).eventually_lt continuousAt_const h1).mono
      fun y hy => edgeCurve_eq_of_le hμ hy.le
  have h3 : E.curve x = f (x.1, μ - x.2) := h2.self_of_nhds
  have h4 : μ - x.2 ∈ Ico 0 ℓ := ⟨by linarith, by linarith⟩
  have h5 : HasFDerivAt f (fderiv ℝ f (x.1, μ - x.2)) (x.1, μ - x.2) :=
    ((hf.contDiffOn.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      ⟨mem_univ _, by linarith [h4.1, h4.2], h4.2⟩)).differentiableAt (by simp)).hasFDerivAt
  have h6 := (h5.comp x (hasFDerivAt_fst.prodMk
    (hasFDerivAt_snd.const_sub μ))).congr_of_eventuallyEq h2
  have h7 : E.turn (E.curve x, x.2) = ν (f (x.1, μ - x.2), 0) := by
    rw [h3]
    refine (if_pos (by dsimp only; linarith)).trans (hν.eq_of_le hP hx ?_)
    rw [div_le_iff₀ hμ]
    linarith
  have h8 (v : ℝ × ℝ) : fderiv ℝ E.curve x v = fderiv ℝ f (x.1, μ - x.2) (v.1, -v.2) := by
    rw [h6.fderiv]
    rfl
  have h9 : fderiv ℝ f (x.1, μ - x.2) (0, -1) = -fderiv ℝ f (x.1, μ - x.2) (0, 1) := by
    rw [← map_neg, Prod.neg_mk, neg_zero]
  refine ⟨h3, ?_, ?_⟩
  · rw [h7]
    exact hν.im_pos _ _ hx
  · simp only [h7, h8, h9, neg_zero, hf.fderiv_apply _ _ h4, neg_mul]

/-- Near the page the lines need not be turned. -/
theorem IsSqueeze.vector_edgeGuide_eq (hν : IsSqueeze w δ P ν)
    (hP : ∀ z : ℂ, |z.im| < δ → Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z))
    (hσ : σ = 1 ∨ σ = -1) (hf : IsEdge σ κ ℓ C ν f) (hμ : 0 < μ) (hμℓ : μ < ℓ) {x : ℝ × ℝ}
    (h0 : 0 < x.2) (h1 : x.2 < μ / 16) (hx : |((edgeGuide w σ μ d D ν h f).curve x).im| < δ) :
    (edgeGuide w σ μ d D ν h f).vector x = (0, 1) := by
  rw [show (edgeGuide w σ μ d D ν h f).curve x = f (x.1, μ - x.2) from
    edgeCurve_eq_of_le hμ h1.le] at hx
  obtain ⟨-, h2, h3⟩ := hν.fderiv_edgeGuide_curve (d := d) (D := D) (h := h) hP hf hμ
    (by linarith) h1 hx
  refine Guide.vector_eq ?_ h2 h3
  show σ ^ 2 = 1
  rcases hσ with rfl | rfl <;> norm_num

/-- The curve tends to that of a constant edge. -/
theorem IsEdge.tendsto_edgeCurve {ε y t : ℝ} {ν' : ℂ × ℝ → ℂ} (hf : IsEdge σ κ ℓ C ν f)
    (hκ : 0 < κ) (hε : ε = 1 ∨ ε = -1) (hν' : ContinuousOn ν' ({z | z.im = 0} ×ˢ univ))
    (hμ : 0 < μ) (hμℓ : μ < ℓ) (ht : t ∈ Ico 0 D)
    (hy : Tendsto (fun s => f (ε * s, 0)) atTop (𝓝 (y : ℂ))) :
    Tendsto (fun s => edgeCurve σ μ d D ν' f (ε * s, t)) atTop
      (𝓝 (edgeCurve σ μ d D ν' (fun _ => y) (0, t))) := by
  have hlim (M : ℝ) : Tendsto (fun s => M * Real.exp (-κ * |ε * s|)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s => M * Real.exp (-(κ * s))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hκ)).const_mul M
    refine h1.congr' ((eventually_ge_atTop 0).mono fun s hs => ?_)
    dsimp only
    rw [abs_mul, abs_of_nonneg hs, show |ε| = 1 by rcases hε with rfl | rfl <;> norm_num, one_mul,
      neg_mul]
  have h1 (s r : ℝ) (hr : r ∈ Ioo (-ℓ) ℓ) : HasFDerivAt f (fderiv ℝ f (s, r)) (s, r) :=
    ((hf.contDiffOn.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      ⟨mem_univ _, hr⟩)).differentiableAt (by simp)).hasFDerivAt
  have h2 (s r : ℝ) (hr : r ∈ Ioo (-ℓ) ℓ) :
      ‖fderiv ℝ f (s, r)‖ ≤ C 1 * Real.exp (-κ * |s|) := by
    rw [← norm_iteratedFDeriv_one]
    exact hf.norm_iteratedFDeriv_le 0 s r hr
  have hℓ : (0 : ℝ) ∈ Ioo (-ℓ) ℓ := ⟨by linarith, by linarith⟩
  have h3 (r : ℝ) (hr : r ∈ Ioo (-ℓ) ℓ) : Tendsto (fun s => f (ε * s, r)) atTop (𝓝 (y : ℂ)) := by
    have h4 : Tendsto (fun s => f (ε * s, r) - f (ε * s, 0)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun s => ?_) (hlim (C 1 * |r|))
      refine ((convex_singleton (ε * s)).prod (convex_Ioo (-ℓ) ℓ)
        |>.norm_image_sub_le_of_norm_hasFDerivWithin_le (x := (ε * s, 0)) (y := (ε * s, r))
          (C := C 1 * Real.exp (-κ * |ε * s|)) (fun x hx => (h1 x.1 x.2 hx.2).hasFDerivWithinAt)
            (fun x hx => by simpa [mem_singleton_iff.1 hx.1] using h2 x.1 x.2 hx.2) ⟨rfl, hℓ⟩
              ⟨rfl, hr⟩).trans_eq ?_
      rw [Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_mk, norm_zero, Real.norm_eq_abs,
        max_eq_right (abs_nonneg r), mul_right_comm]
    simpa using h4.add hy
  have h4 (s : ℝ) : ((f (s, 0)).re : ℂ) = f (s, 0) :=
    Complex.ext (ofReal_re _) ((ofReal_im _).trans (hf.im_eq_zero s).symm)
  have h5 : Tendsto (fun s => σ * ((deriv (fun s => (f (s, 0)).re) (ε * s) : ℝ) : ℂ) *
      ∫ τ in t..D, (Real.smoothTransition (((D - τ) / μ - 1) / (d - 2)) : ℂ) *
        ν' ((f (ε * s, 0)).re, τ)) atTop (𝓝 0) := by
    obtain ⟨M, hM⟩ := ((isCompact_Icc (a := -C 0) (b := C 0)).prod
      (isCompact_Icc (a := t) (b := D))).exists_bound_of_continuousOn (f := fun p : ℝ × ℝ =>
        (Real.smoothTransition (((D - p.2) / μ - 1) / (d - 2)) : ℂ) * ν' (p.1, p.2)) (by
          refine Continuous.continuousOn ?_ |>.mul (hν'.comp (by fun_prop)
            fun p _ => ⟨ofReal_im _, mem_univ _⟩)
          exact continuous_ofReal.comp (Real.smoothTransition.continuous.comp (by fun_prop)))
    refine squeeze_zero_norm (fun s => ?_) (hlim (|σ| * C 1 * (M * |D - t|)))
    have h7 : |deriv (fun s => (f (s, 0)).re) (ε * s)| ≤ C 1 * Real.exp (-κ * |ε * s|) :=
      hf.abs_deriv_le (by linarith) (ε * s) 0
    have h8 := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := D) (C := M)
      (f := fun τ => (Real.smoothTransition (((D - τ) / μ - 1) / (d - 2)) : ℂ) *
        ν' ((f (ε * s, 0)).re, τ)) fun τ hτ => hM ((f (ε * s, 0)).re, τ) ⟨?_, ?_⟩
    · rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left h7 (abs_nonneg σ)) h8 (norm_nonneg _)
        (mul_nonneg (abs_nonneg σ) ((abs_nonneg _).trans h7))).trans_eq ?_
      ring
    · exact abs_le.1 ((abs_re_le_norm _).trans (hf.norm_le _ _ hℓ))
    · exact Ioc_subset_Icc_self (uIoc_of_le ht.2.le ▸ hτ)
  have h6 := ((hy.congr fun s => (h4 (ε * s)).symm).const_mul
    (Real.smoothTransition (((D - t) / μ - 1) / (d - 2)) : ℂ)).add h5
  have h7 : edgeCurve σ μ d D ν' (fun _ => y) (0, t) =
      (Real.smoothTransition (((D - t) / μ - 1) / (d - 2)) : ℂ) * y + 0 +
        (Real.smoothTransition (2 - 16 * t / μ) : ℂ) *
          (y - ((Real.smoothTransition (((D - t) / μ - 1) / (d - 2)) : ℂ) * y + 0)) := by
    simp [edgeCurve]
  rw [h7]
  rcases lt_or_ge t (μ / 8) with h8 | h8
  · exact h6.add (((h3 (μ - t) ⟨by linarith [ht.1], by linarith [ht.1]⟩).sub h6).const_mul
      (Real.smoothTransition (2 - 16 * t / μ) : ℂ))
  · have h9 : Real.smoothTransition (2 - 16 * t / μ) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, le_div_iff₀ hμ]; linarith)
    simpa [edgeCurve, h9] using h6

/-- **The ends of a guide**: its one-form tends to that of a constant edge. -/
theorem IsSqueeze.exists_norm_cutForm_sub_le (hν : IsSqueeze w δ P ν) (hw : 0 < w) (hδ : 0 < δ)
    (hP : ∀ z : ℂ, |z.im| < δ → Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z))
    (hσ : σ = 1 ∨ σ = -1) (hκ : 0 < κ) (hℓ : 0 < ℓ) (C : ℕ → ℝ) {d : ℝ} (hd : 2 < d)
    (H : Handle w d) : ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ η ∈ Ioc 0 η₁, ∀ᶠ μ in 𝓝[>] 0, ∀ D f,
      IsEdge σ κ ℓ C ν f → IsNeck H μ D ν →
      let h := neckHeight H.stretch μ D
      let φ f := (edgeGuide w σ μ d D ν h f).cutForm fun t => η * h t / 2
      (∀ s, ∀ p ∈ guideStrip η D h, p.2 ≤ μ / 16 ∨ D - μ ≤ p.2 → φ f (s, p) = 0) ∧
      ∀ (y : ℝ) (k : ℕ), ∃ C', (Tendsto (fun s => f (s, 0)) atTop (𝓝 (y : ℂ)) →
        ∀ s ≥ 0, ∀ p ∈ guideStrip η D h,
          ‖iteratedFDeriv ℝ k (φ f - φ fun _ => y) (s, p)‖ ≤ C' * Real.exp (-κ * s)) ∧
        (Tendsto (fun s => f (s, 0)) atBot (𝓝 (y : ℂ)) → ∀ s ≤ 0, ∀ p ∈ guideStrip η D h,
          ‖iteratedFDeriv ℝ k (φ f - φ fun _ => y) (s, p)‖ ≤ C' * Real.exp (κ * s)) := by
  obtain ⟨K, hK⟩ := hν.exists_edgeCurve_le hw hδ hP hσ hκ hℓ C hd H
  obtain ⟨_, η₁, hη₁, hE⟩ := hν.exists_stripNorm_le_of_ge hw hδ hP hσ hκ hℓ C hd H
  obtain ⟨r, hr, -, hkh⟩ := hν.exists_neckHeight_eq hδ H
  refine ⟨η₁, hη₁, fun η hη => ?_⟩
  obtain ⟨_, hE⟩ := hE η hη
  have h1 : ∀ᶠ μ : ℝ in 𝓝[>] 0, K * μ * max r 1 < δ := by
    have h2 : Tendsto (fun μ : ℝ => K * μ * max r 1) (𝓝 0) (𝓝 (K * 0 * max r 1)) :=
      (tendsto_id.const_mul K).mul_const _
    exact (h2.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by simpa using hδ))
  filter_upwards [hK, hE, hν.eventually_contDiffOn_stripTurn hδ H, hkh 0 1 one_pos,
    eventually_edgeGuide_vector_pos hσ hκ.le hℓ C ν hd H, h1, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hℓ)] with μ hK hE hT hkh hE' h1 hμ hμℓ
      D f hf hN
  replace hμ : 0 < μ := hμ
  intro h φ
  obtain ⟨hT, hT'⟩ := hT D hN
  obtain ⟨-, hkh, hkh'⟩ := hkh D hN
  have hU : IsOpen ({z : ℂ | |z.im| < δ} ×ˢ (univ : Set ℝ)) :=
    (isOpen_lt (continuous_abs.comp continuous_im) continuous_const).prod isOpen_univ
  have hh : ContDiff ℝ ∞ h := contDiff_neckHeight H.contDiff_stretch
  have hh0 (t : ℝ) : 0 < h t := neckHeight_pos H.stretch_pos hμ.ne' t
  have hh1 (t : ℝ) (ht : 0 ≤ t) : h t ≤ max r 1 := by
    rcases le_total t (D - μ * (d + 1)) with h2 | h2
    · refine (hkh t h2).trans_le (le_max_of_le_left (mul_le_of_le_one_right hr.le ?_))
      exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) hμ.le)
    · exact le_max_of_le_right (hkh' t h2)
  have hreg {f : ℝ × ℝ → ℂ} (hf : IsEdge σ κ ℓ C ν f) :
      (edgeGuide w σ μ d D ν h f).IsRegular ({z | |z.im| < δ} ×ˢ univ) D := by
    obtain ⟨h2, -, -, h3⟩ := hK D f hf hN
    have h4 := (hE D f hf hN).2.2.2
    have h5 := hE' D f hf
    refine ⟨h2.mono (prod_mono_right (Ioo_subset_Ioo_left (by linarith))), fun x hx => ?_,
      fun x hx => ?_, fun x hx => ?_⟩
    · have h6 := (h3 x.1 x.2 ⟨hx.1.le, hx.2⟩).1
      have h7 : 0 ≤ K * μ := nonneg_of_mul_nonneg_left
        ((add_nonneg (abs_nonneg _) (abs_nonneg _)).trans h6) (hh0 x.2)
      exact ⟨((le_add_of_nonneg_right (abs_nonneg _)).trans (h6.trans
        (mul_le_mul_of_nonneg_left (hh1 x.2 hx.1.le) h7))).trans_lt h1, mem_univ _⟩
    · rcases le_or_gt x.2 μ with h6 | h6
      · exact (h4 x.1 x.2 ⟨hx.1, h6⟩).1
      · exact (h5 x.1 x.2 ⟨h6, hx.2⟩).1
    · rcases le_or_gt x.2 μ with h6 | h6
      · exact (h4 x.1 x.2 ⟨hx.1, h6⟩).2
      · exact (h5 x.1 x.2 ⟨h6, hx.2⟩).2
  have hzero {f : ℝ × ℝ → ℂ} (hf : IsEdge σ κ ℓ C ν f) (s : ℝ) (p : ℂ × ℝ)
      (hp : p ∈ guideStrip η D h) (hp' : p.2 ≤ μ / 16 ∨ D - μ ≤ p.2) : φ f (s, p) = 0 := by
    set E := edgeGuide w σ μ d D ν h f
    have h2 := hreg hf
    have h3 (s : ℝ) (z : ℂ) (t : ℝ) (ht : t ∈ Ioo 0 D) (ht' : t < μ / 16 ∨ D - μ < t) :
        E.form (s, z, t) = 0 := by
      refine Guide.form_eq_zero ?_
      have h4 : ∀ᶠ x : ℝ × ℝ in 𝓝 (s, t), x.2 ∈ Ioo 0 D :=
        continuous_snd.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds ht)
      rcases ht' with ht' | ht'
      · filter_upwards [h4, continuous_snd.continuousAt.eventually_mem (isOpen_Iio.mem_nhds ht')]
          with x hx hx'
        exact hν.vector_edgeGuide_eq hP hσ hf hμ hμℓ hx.1 hx' (h2.mem x hx).1
      · filter_upwards [h4, continuous_snd.continuousAt.eventually_mem (isOpen_Ioi.mem_nhds ht')]
          with x hx hx'
        have h5 : E.curve =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [continuous_snd.continuousAt.eventually_mem
            (isOpen_Ioo.mem_nhds ⟨hx', hx.2⟩)] with y hy
          exact (hK D f hf hN).2.1 y.1 y.2 ⟨hy.1.le, hy.2⟩
        refine Guide.vector_eq ?_ (hT' _ (h2.mem x hx).1).1 ?_
        · show σ ^ 2 = 1
          rcases hσ with rfl | rfl <;> norm_num
        · simp [h5.fderiv_eq, quarterTurn]
    have h4 (s : ℝ) (z : ℂ) (t : ℝ) (ht : t ∈ Ioo 0 D) : ContinuousAt E.form (s, z, t) := by
      have hx : (s, t).2 ∈ Ioo 0 D := ht
      have h5 := h2.mem _ hx
      exact (Guide.contDiffAt_form (h2.contDiffOn.contDiffAt
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hx⟩))
        (hT.contDiffAt (hU.mem_nhds h5)) (hT' _ h5.1).1 (h2.vector_pos _ hx)
        (h2.pairing_ne_zero _ hx) z).continuousAt
    have h5 : E.form (s, p) = 0 := by
      have h6 : Tendsto (fun t => E.form (s, p.1, t)) (𝓝 p.2) (𝓝 (E.form (s, p))) :=
        (h4 s p.1 p.2 hp.1).tendsto.comp
          (by fun_prop : Continuous fun t => (s, p.1, t)).continuousAt
      rcases hp' with h7 | h7
      · refine tendsto_nhds_unique (h6.mono_left (nhdsWithin_le_nhds (s := Iio p.2)))
          (tendsto_const_nhds.congr' ?_)
        filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hp.1), self_mem_nhdsWithin]
          with t ht ht'
        exact (h3 s p.1 t ht (.inl (lt_of_lt_of_le ht' h7))).symm
      · refine tendsto_nhds_unique (h6.mono_left (nhdsWithin_le_nhds (s := Ioi p.2)))
          (tendsto_const_nhds.congr' ?_)
        filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hp.1), self_mem_nhdsWithin]
          with t ht ht'
        exact (h3 s p.1 t ht (.inr (lt_of_le_of_lt h7 ht'))).symm
    show Real.smoothTransition _ • E.form (s, p) = 0
    rw [h5, smul_zero]
  refine ⟨hzero hf, fun y k => ?_⟩
  have key (ε : ℝ) (hε : ε = 1 ∨ ε = -1) : ∃ C', Tendsto (fun s => f (ε * s, 0)) atTop (𝓝 (y : ℂ)) →
      ∀ s, 0 ≤ ε * s → ∀ p ∈ guideStrip η D h,
        ‖iteratedFDeriv ℝ k (φ f - φ fun _ => y) (s, p)‖ ≤ C' * Real.exp (-(κ * (ε * s))) := by
    by_cases hy : Tendsto (fun s => f (ε * s, 0)) atTop (𝓝 (y : ℂ))
    swap
    · exact ⟨0, fun hy' => absurd hy' hy⟩
    have hy0 : |y| ≤ C 0 := by
      rw [← Real.norm_eq_abs, ← norm_real]
      exact le_of_tendsto hy.norm (.of_forall fun s => hf.norm_le _ _ ⟨by linarith, hℓ⟩)
    have hf₀ : IsEdge σ κ ℓ C ν fun _ => y := isEdge_const hy0 (hf.nonneg hℓ)
    have h2 := hreg hf
    have h₀ := hreg hf₀
    have hJD : Icc (μ / 16) (D - μ) ⊆ Ioo 0 D :=
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hc : HasExpLimit κ ε (Ioo 0 D) (Icc (μ / 16) (D - μ)) (edgeGuide w σ μ d D ν h f).curve
        (edgeGuide w σ μ d D ν h fun _ => y).curve := by
      refine .of_tendsto isOpen_Ioo hJD hκ hε h2.contDiffOn h₀.contDiffOn
        (fun s x => by simp [edgeGuide, edgeCurve]) (fun N => ⟨fun k _ => ?_⟩)
        fun t ht => hf.tendsto_edgeCurve hκ hε (hT.continuousOn.mono ?_) hμ hμℓ
          (Ioo_subset_Ico_self ht) hy
      · obtain ⟨C', hC'⟩ := (hK D f hf hN).2.2.1 k
        refine ⟨C', fun x hx => (hC' x.1 x.2 ⟨by linarith [hx.2.1], hx.2.2⟩).trans_eq ?_⟩
        have h3 : |x.1| = ε * x.1 := by
          rw [← abs_of_nonneg hx.1, abs_mul, show |ε| = 1 by rcases hε with rfl | rfl <;> norm_num,
            one_mul]
        rw [h3, neg_mul]
      · refine prod_mono_left fun z (hz : z.im = 0) => ?_
        rwa [mem_ofPred_eq, hz, abs_zero]
    have hv := h2.hasExpLimit_vector h₀ rfl rfl hU hT (fun p hp => (hT' p hp.1).1) hκ hε
      isCompact_Icc hJD hc
    have ht := h2.hasExpLimit_tilt h₀ rfl hU hT (fun p hp => (hT' p hp.1).1) hκ hε
      isCompact_Icc hJD hc hv
    have hb := Guide.derivBoundOn_cutForm hw rfl rfl (ρ := fun t => η * h t / 2)
      ((contDiff_const.mul hh).div_const 2) (fun t => by have := hh0 t; have := hη.1; positivity)
      hκ hε isCompact_Icc (convex_Icc _ _) hJD hc hv ht (η * max r 1) k
    have hG : IsOpen (guideStrip η D h) := (isOpen_Ioo.preimage continuous_snd).inter
      (isOpen_lt (continuous_abs.comp (continuous_im.comp continuous_fst))
        (continuous_const.mul (hh.continuous.comp continuous_snd)))
    have hz (x : ℝ × ℂ × ℝ) (hx : 0 ≤ ε * x.1 ∧ x.2 ∈ guideStrip η D h)
        (hx' : x ∉ {x : ℝ × ℂ × ℝ | 0 ≤ ε * x.1 ∧ |x.2.1.im| ≤ η * max r 1 ∧
          x.2.2 ∈ Icc (μ / 16) (D - μ)}) : (φ f - φ fun _ => y) =ᶠ[𝓝 x] 0 := by
      have h3 : x.2.2 < μ / 16 ∨ D - μ < x.2.2 := by
        by_contra! h3
        exact hx' ⟨hx.1, hx.2.2.le.trans
          (mul_le_mul_of_nonneg_left (hh1 _ hx.2.1.1.le) hη.1.le), h3⟩
      filter_upwards [continuous_snd.continuousAt.eventually_mem (hG.mem_nhds hx.2),
        ((isOpen_Iio.union isOpen_Ioi).preimage (continuous_snd.comp continuous_snd)).mem_nhds h3]
          with x hx hx'
      have h5 : x.2.2 ≤ μ / 16 ∨ D - μ ≤ x.2.2 := hx'.imp le_of_lt le_of_lt
      exact (congrArg₂ (· - ·) (hzero hf x.1 x.2 hx h5) (hzero hf₀ x.1 x.2 hx h5)).trans
        (sub_self 0)
    obtain ⟨C', hC'⟩ := (hb.of_eventuallyEq_zero
      (T := {x : ℝ × ℂ × ℝ | 0 ≤ ε * x.1 ∧ x.2 ∈ guideStrip η D h})
      (fun x _ => (Real.exp_pos _).le) hz).exists_bound k le_rfl
    exact ⟨C', fun _ s hs p hp => hC' (s, p) ⟨hs, hp⟩⟩
  obtain ⟨C₁, h₁⟩ := key 1 (.inl rfl)
  obtain ⟨C₂, h₂⟩ := key (-1) (.inr rfl)
  refine ⟨max C₁ C₂, fun hy s hs p hp => ?_, fun hy s hs p hp => ?_⟩
  · refine (h₁ (by simpa using hy) s (by simpa using hs) p hp).trans ?_
    rw [one_mul, neg_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · refine (h₂ (by simpa [Function.comp_def] using hy.comp tendsto_neg_atTop_atBot) s
      (by linarith) p hp).trans ?_
    rw [neg_one_mul, mul_neg, neg_neg]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end SeibergWitten.HeegaardPlug
