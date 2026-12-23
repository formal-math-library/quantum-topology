/-
Bounds for the curve from an edge to a handle, and for the field near it.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CollarBounds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearGuide

/-!
# The curve from an edge to a handle, before the neck

Before the neck the curve from an edge to a handle and the field near it are bounded in the lengths
of the strips, in the pages and behind them.

## Main result

* `SeibergWitten.HeegaardPlug.IsSqueeze.exists_edgeGuide_le`
-/

open Complex Filter Set Topology
open scoped Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- In the lengths of the strips, vectors along the circles are short. -/
theorem stripNorm_le_of_abs_im_le {R g x : ℝ} {a : ℂ} (hR : 1 ≤ R) (hg : 0 < g) (hgR : g ≤ R)
    (ha : ‖a‖ ≤ x) (ha' : |a.im| ≤ x * g) : stripNorm g (a, 0) ≤ 2 * R * x := by
  have h1 : √g ≤ R := (Real.sqrt_le_left (by linarith)).2 (hgR.trans (le_self_pow₀ hR two_ne_zero))
  have h2 : 0 < √g := Real.sqrt_pos.2 hg
  have h3 : |a.im| / √g ≤ R * x := by
    refine (div_le_div_of_nonneg_right ha' h2.le).trans ?_
    rw [mul_div_assoc, Real.div_sqrt, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 ((norm_nonneg a).trans ha)
  have h4 := mul_le_mul h1 ((abs_re_le_norm a).trans ha) (abs_nonneg _) (by linarith)
  simp only [stripNorm, abs_zero, add_zero]
  linarith

/-- The derivatives of the curve behind the pages. -/
private theorem norm_fderiv_edgeCurve_le {σ κ ℓ μ d D K R s t : ℝ} {C : ℕ → ℝ} {ν : ℂ × ℝ → ℂ}
    {f : ℝ × ℝ → ℂ} {h : ℝ → ℝ} (hf : IsEdge σ κ ℓ C ν f) (hℓ : 0 < ℓ) (hκ : 0 < κ)
    (hσ : σ = 1 ∨ σ = -1) (hμ : 0 < μ) (hh : Continuous h) (htD : t < D) (hR : 1 ≤ R) (h0 : 0 < h t)
    (h1 : t ≤ μ → 1 ≤ R * h t) :
    let ξ' := fderiv ℝ (edgeCurve σ μ d D (stripTurn μ ν h) f) (s, t)
    |(ξ' (1, 0)).im| ≤ K * μ * h t → ‖ξ' (1, 0)‖ ≤ K * Real.exp (-κ * |s|) → ‖ξ' (0, 1)‖ ≤ K →
      μ ≤ 1 → ∀ a ∈ ({(1, 0), (0, 1)} : Set (ℝ × ℝ)),
        ‖ξ' a‖ ≤ R * (|C 1| + |K|) ∧ |(ξ' a).im| ≤ R * (|C 1| + |K|) * h t := by
  intro ξ' h3 h4 h5 hμ1
  have hc := abs_nonneg (C 1)
  have hK := abs_nonneg K
  have hK1 := le_abs_self K
  have hexp : Real.exp (-κ * |s|) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg s])
  have hKR : |K| ≤ R * (|C 1| + |K|) :=
    (le_add_of_nonneg_left hc).trans (le_mul_of_one_le_left (add_nonneg hc hK) hR)
  rintro a (rfl | rfl)
  · refine ⟨h4.trans ((mul_le_mul_of_nonneg_right hK1 (Real.exp_pos _).le).trans
      ((mul_le_of_le_one_right hK hexp).trans hKR)), h3.trans (mul_le_mul_of_nonneg_right ?_ h0.le)⟩
    exact (mul_le_mul_of_nonneg_right hK1 hμ.le).trans ((mul_le_of_le_one_right hK hμ1).trans hKR)
  · refine ⟨h5.trans (hK1.trans hKR), ?_⟩
    rcases le_or_gt t μ with h9 | h9
    · have h10 : |(ξ' (0, 1)).im| ≤ |C 1| + |K| :=
        (abs_im_le_norm _).trans (h5.trans (hK1.trans (le_add_of_nonneg_left hc)))
      have h11 := mul_le_mul_of_nonneg_left (h1 h9) (add_nonneg hc hK)
      linarith
    · have h10 := (hf.fderiv_edgeCurve (d := d) hℓ hμ hh (x := (s, t)) ⟨h9, htD⟩).2
      have h12 : |deriv (fun s => (f (s, 0)).re) s| ≤ |C 1| := (hf.abs_deriv_le hℓ s 0).trans
        ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
          (mul_le_of_le_one_right hc hexp))
      have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have h14 : |(ξ' (0, 1)).im| =
          |neckCut μ d D t| * |deriv (fun s => (f (s, 0)).re) s| * h t := by
        rw [show ξ' (0, 1) = _ from h10]
        simp [abs_mul, hσ1, abs_of_pos h0]
        ring
      rw [h14]
      refine mul_le_mul_of_nonneg_right ?_ h0.le
      refine (mul_le_of_le_one_left (abs_nonneg _) (abs_neckCut_le t)).trans (h12.trans ?_)
      exact (le_add_of_nonneg_right hK).trans (le_mul_of_one_le_left (add_nonneg hc hK) hR)

variable {w δ σ κ ℓ : ℝ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {P : ℂ → S}
  {ν : ℂ × ℝ → ℂ} (hν : IsSqueeze w δ P ν)
  (hP : ∀ z : ℂ, |z.im| < δ → Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z))
  (hw : 0 < w) (hδ : 0 < δ) (hσ : σ = 1 ∨ σ = -1) (hκ : 0 < κ) (hℓ : 0 < ℓ) (C : ℕ → ℝ)

include hν hP hw hδ hσ hκ hℓ

/-- **The curve and the field near it**, before the neck. -/
theorem IsSqueeze.exists_edgeGuide_le : ∃ d₀, ∀ d ≥ d₀, ∀ H : Handle w d,
    ∃ R η₁ ℓ₁ : ℝ, 1 ≤ R ∧ 0 < η₁ ∧ 0 < ℓ₁ ∧ ∀ η ∈ Ioc 0 η₁, ∀ᶠ μ in 𝓝[>] 0, ∀ D f,
      IsEdge σ κ ℓ C ν f → IsNeck H μ D ν →
        let h := neckHeight H.stretch μ D
        let E := edgeGuide w σ μ d D ν h f
        ∀ s t, t ∈ Ioc (-ℓ₁) (D - μ * d) →
          let g := collarHeight μ h t
          let v := E.vector (s, t)
          ContDiffAt ℝ 2 E.curve (s, t) ∧ DifferentiableAt ℝ E.vector (s, t) ∧
            |(E.curve (s, t)).im| ≤ R * (μ + max (-t) 0) * g ∧ stripNorm g (v - (0, 1)) ≤ R * μ ∧
            (∀ a ∈ ({(1, 0), (0, 1)} : Set (ℝ × ℝ)),
              ‖fderiv ℝ E.curve (s, t) a‖ ≤ R ∧ |(fderiv ℝ E.curve (s, t) a).im| ≤ R * g ∧
                |(fderiv ℝ E.vector (s, t) a).2| ≤ R) ∧
            ∀ z, |z.im| < η * g / 2 → let V := E.field η μ h (s, z, t)
              stripNorm g (V - (0, 1)) ≤ R * μ ∧ ∀ u (n : ℤ), z = E.curve (s, t) + u + n * w →
                stripNorm g (V - v) ≤ R * stripNorm g (u, 0) := by
  obtain ⟨d₀, hguide⟩ := hν.exists_isGuide hP hw hδ hσ hκ hℓ C
  refine ⟨max d₀ 3, fun d hd H => ?_⟩
  have hd2 : 2 < d := by linarith [(le_max_right d₀ 3).trans hd]
  obtain ⟨K, η₂, hη₂, hguide⟩ := hguide d ((le_max_left _ _).trans hd) H
  obtain ⟨η₃, hη₃, hform⟩ := hν.exists_norm_cutForm_sub_le hw hδ hP hσ hκ hℓ C hd2 H
  obtain ⟨R₁, hR₁, hheight⟩ := hν.exists_collarHeight_le hδ hd2 H
  set c := |C 1|
  have hc : 0 ≤ c := abs_nonneg _
  set R₂ := R₁ * (c + |K|)
  have hR₂ : 0 ≤ R₂ := by positivity
  set R₃ := 2 * R₁ * R₂
  have hR₃ : 0 ≤ R₃ := by positivity
  have hR23 : R₂ ≤ R₃ := le_mul_of_one_le_left hR₂ (by linarith)
  set R := 1 + R₃ + 3 * |K| + |K| * R₃
  have hRK : 3 * |K| ≤ R := by
    have : 0 ≤ |K| * R₃ := by positivity
    linarith
  have hR3 : R₃ ≤ R := by
    have : 0 ≤ |K| * R₃ := by positivity
    linarith [abs_nonneg K]
  have hlim (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ μ in 𝓝[>] (0 : ℝ), c * μ < ε := by
    have h1 : Tendsto (fun μ : ℝ => c * μ) (𝓝 0) (𝓝 (c * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at h1
    exact (h1.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hε)
  set ℓ₁ := min (ℓ / 2) (δ / (2 * (c + 1)))
  have hℓ1 : ℓ₁ ≤ ℓ / 2 := min_le_left _ _
  have hℓ2 : c * ℓ₁ ≤ δ / 2 := by
    have h1 : ℓ₁ * (2 * (c + 1)) ≤ δ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h2 : 0 < ℓ₁ := lt_min (by positivity) (by positivity)
    linarith
  refine ⟨R, min η₂ η₃, ℓ₁, by linarith [mul_nonneg (abs_nonneg K) hR₃, abs_nonneg K],
    lt_min hη₂ hη₃, lt_min (by positivity) (by positivity), fun η hη => ?_⟩
  filter_upwards [hguide η ⟨hη.1, hη.2.trans (min_le_left _ _)⟩,
    hform η ⟨hη.1, hη.2.trans (min_le_right _ _)⟩, hheight, self_mem_nhdsWithin,
    hlim 1 (half_pos hℓ), hlim c (half_pos hδ), hlim |K| (half_pos hη.1), hlim 1 one_pos]
    with μ hguide hform hheight hμ hμℓ hμδ hμη hμ1 D f hf hN
  replace hμ : 0 < μ := hμ
  intro h E s t ht g v
  have hD : μ * (d + 2) ≤ D := hN.le
  obtain ⟨hg, hg1, hg2, -, -⟩ := hheight D hN t (by nlinarith [ht.2])
  change 0 < g at hg
  rcases lt_or_ge t (μ / 16) with h1 | h1
  · have h2 : μ - ℓ < t := by linarith [ht.1]
    have h3 : c * (μ - t) < δ := by nlinarith [ht.1]
    obtain ⟨h4, h5, h6, h7⟩ := hν.edgeGuide_of_lt (w := w) (d := d) (D := D) (h := h) hP hσ hκ hf hμ
      h2 h1 h3
    have h8 : 1 ≤ R₁ * g := hg2 (by linarith)
    have h9 : v = (0, 1) := h7.eq_of_nhds
    have h10 : HasFDerivAt E.vector (0 : ℝ × ℝ →L[ℝ] ℂ × ℝ) (s, t) :=
      (hasFDerivAt_const _ _).congr_of_eventuallyEq h7
    have h11 (z : ℂ) : E.field η μ h (s, z, t) = (0, 1) := if_pos h1.le
    have h12 : stripNorm g ((0, 1) - (0, 1)) = 0 := by simp [stripNorm]
    have h13 : 0 ≤ R * μ := mul_nonneg (hR₃.trans hR3) hμ.le
    have h14 : R₁ * c ≤ R := by
      refine le_trans ?_ (hR23.trans hR3)
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg K)) (by linarith)
    refine ⟨h4.of_le (by norm_cast), h10.differentiableAt, ?_, by rwa [h9, h12],
      fun a ha => ?_, fun z hz => ⟨by rwa [h11, h12], fun u n hu => ?_⟩⟩
    · refine h5.trans ?_
      have h15 : c ≤ R * g := by nlinarith
      have h16 : μ - t ≤ μ + max (-t) 0 := by linarith [le_max_left (-t) 0]
      calc c * (μ - t) ≤ R * g * (μ + max (-t) 0) :=
            mul_le_mul h15 h16 (by linarith) (hc.trans h15)
        _ = _ := by ring
    · have h15 : ‖a‖ = 1 := by
        rcases ha with rfl | rfl <;> simp
      have h16 := h6 a
      rw [h15, mul_one] at h16
      refine ⟨h16.trans ((le_mul_of_one_le_left hc hR₁).trans h14),
        (abs_im_le_norm _).trans (h16.trans ?_), ?_⟩
      · have h17 := mul_le_mul_of_nonneg_left h8 hc
        have h18 := mul_le_mul_of_nonneg_right h14 hg.le
        linarith
      · rw [h10.fderiv]
        simpa using hR₃.trans hR3
    · rw [h11, h9, h12]
      have := hR₃.trans hR3
      unfold stripNorm
      positivity
  · have hgt : g = h t := collarHeight_eq hμ h1
    obtain ⟨hφ, hG⟩ := hguide D f hf hN
    obtain ⟨h2, -⟩ := hform D f hf hN
    set φ := E.cutForm fun t => η * h t / 2
    have htd : t ≤ D - μ * d := ht.2
    have ht0 : 0 < t := by linarith
    have htD : t ∈ Ioo 0 D := ⟨ht0, by nlinarith⟩
    have hcont : Continuous h := (contDiff_neckHeight H.contDiff_stretch).continuous
    have hpos (t : ℝ) : 0 < h t := neckHeight_pos H.stretch_pos hμ.ne' t
    obtain ⟨h3, h4, h5⟩ := hG.norm_curve_le s t ⟨ht0.le, htD.2⟩
    rw [if_pos htd] at h5
    have h6 : |(E.curve (s, t)).im| ≤ |K| * μ * h t :=
      (le_add_of_nonneg_right (abs_nonneg _)).trans (h3.trans (by
        have := hpos t
        gcongr
        exact le_abs_self K))
    have h7 : |(E.curve (s, t)).im| < η / 2 * h t :=
      h6.trans_lt (mul_lt_mul_of_pos_right hμη (hpos t))
    obtain ⟨h8, h9, h10⟩ := E.bounds_of_isGuide hG (half_pos hℓ).le hcont hpos hη.1 s htD htd h7
    have hstrip : IsOpen (guideStrip η D h) := (isOpen_Ioo.preimage continuous_snd).inter
      (isOpen_lt (f := fun p : ℂ × ℝ => |p.1.im|) (g := fun p => η * h p.2) (by fun_prop)
        (by fun_prop))
    have h11 (z : ℂ) (hz : |z.im| < η / 2 * h t) :
        E.field η μ h (s, z, t) = curlField φ (s, z, t) := by
      rcases h1.eq_or_lt with h11 | h11
      · have h12 := (isOpen_univ.prod hstrip).mem_nhds (x := (s, z, t)) ⟨trivial, htD, hz.trans_le
          (mul_le_mul_of_nonneg_right (half_le_self hη.1.le) (hpos t).le)⟩
        refine (if_pos h11.ge).trans (curlField_eq_of_forall_le
          ((hφ.contDiffAt h12).differentiableAt (by simp)) ?_).symm
        filter_upwards [h12] with y hy hyt
        exact h2 y.1 y.2 hy.2 (.inl (hyt.trans h11.ge))
      · exact if_neg (not_le.2 h11)
    have h12 (a : ℂ) (x : ℝ) : stripNorm (h t) (a, x) = stripNorm (h t) (a, 0) + |x| := by
      simp [stripNorm]
    have hKR : K * μ ≤ R * μ := by
      gcongr
      linarith [le_abs_self K, abs_nonneg K]
    have h13 : ∀ a ∈ ({(1, 0), (0, 1)} : Set (ℝ × ℝ)), ‖fderiv ℝ E.curve (s, t) a‖ ≤ R₂ ∧
        |(fderiv ℝ E.curve (s, t) a).im| ≤ R₂ * g := by
      change t ≤ μ → 1 ≤ R₁ * g at hg2
      rw [hgt] at hg2 ⊢
      exact norm_fderiv_edgeCurve_le hf hℓ hκ hσ hμ hcont htD.2 hR₁ (hpos t) hg2
        ((le_add_of_nonneg_left (abs_nonneg _)).trans h3)
        ((le_add_of_nonneg_right (norm_nonneg _)).trans h4)
        ((le_add_of_nonneg_right (norm_nonneg _)).trans h5) (by linarith)
    have hz' (z : ℂ) (hz : |z.im| < η * g / 2) : |z.im| < η / 2 * h t := by
      rw [hgt] at hz
      linarith
    refine ⟨(hG.contDiffOn_curve.contDiffAt (x := (s, t)) ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      ⟨mem_univ _, by linarith, htD.2⟩)).of_le (by norm_cast), h8, ?_, ?_,
      fun a ha => ⟨(h13 a ha).1.trans (hR23.trans hR3), (h13 a ha).2.trans
        (mul_le_mul_of_nonneg_right (hR23.trans hR3) hg.le), ?_⟩, fun z hz => ⟨?_, fun u n hu => ?_⟩⟩
    · rw [hgt]
      refine h6.trans (mul_le_mul_of_nonneg_right ?_ (hpos t).le)
      refine mul_le_mul (by linarith [abs_nonneg K]) (le_add_of_nonneg_right (le_max_right _ _))
        hμ.le ?_
      linarith [abs_nonneg K]
    · rw [hgt, show v = _ from E.vector_eq_of_isGuide hG s htD]
      exact (hG.stripNorm_sub_le_mul s (E.curve (s, t), t) ⟨htD, h7⟩ htd).trans hKR
    · have h14 := stripNorm_le_of_abs_im_le hR₁ hg hg1 (h13 a ha).1 (h13 a ha).2
      rw [hgt] at h14
      have h15 : |a.1| ≤ 1 ∧ |a.2| ≤ 1 := by
        rcases ha with rfl | rfl <;> simp
      refine (h9 a).trans ?_
      rw [h12]
      have h16 : K * |a.1| ≤ |K| * 1 :=
        mul_le_mul (le_abs_self K) h15.1 (abs_nonneg _) (abs_nonneg _)
      have h17 : K * (stripNorm (h t) (fderiv ℝ E.curve (s, t) a, 0) + |a.2|) ≤ |K| * (R₃ + 1) := by
        refine mul_le_mul (le_abs_self K) (add_le_add h14 h15.2) ?_ (abs_nonneg _)
        unfold stripNorm
        positivity
      have h18 : |K| * 1 + |K| * (R₃ + 1) ≤ R := by
        simp only [R]
        linarith [abs_nonneg K]
      linarith
    · rw [hgt, h11 z (hz' z hz)]
      exact (hG.stripNorm_sub_le_mul s (z, t) ⟨htD, hz' z hz⟩ htd).trans hKR
    · have h14 : (E.curve (s, t) + u).im = z.im := by simp [hu]
      have h15 : E.field η μ h (s, z, t) = E.field η μ h (s, E.curve (s, t) + u, t) := by
        rw [hu]
        exact E.field_add_int_mul hw.ne' s t _ n
      have h16 := hz' z hz
      rw [← h14] at h16
      rw [hgt, h15, h11 _ h16]
      refine (h10 u h16).trans ?_
      have h17 : 0 ≤ stripNorm (h t) (u, 0) := by
        unfold stripNorm
        positivity
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) h17

end SeibergWitten.HeegaardPlug
