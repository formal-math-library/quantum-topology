import Canon.Other.Proofs.Lemmas.Analysis.HalfAngle
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Coordinates

/-!
# The equation of the sheet in a joined chart

In a chart joined from a finger and a square tube the sheet does not depend on the second
coordinate of the plane. It is the zero set of one regular function of the other two: left of the
square a set of levels, and above the top arc that arc alone.

## Main results

* `Canon.Sutured.Frame.IsJoinedChart.exists_sheetEquation`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N}

/-- The sheet in a joined chart has an equation in `(x, y)`, whose top branch is `x = a (κ y)`. -/
theorem Frame.IsJoinedChart.exists_sheetEquation {F : Frame O P} {φ : N → ℂ} (hφ : P.IsSheet φ)
    {i : Fin F.card} {M : Finset ℂ} {Lv : Finset ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N}
    (he : F.IsFingerChart φ i M Lv e) {T : ℝ} (hT : T ∈ Lv) {v : ℂ}
    {c : ℝ} (hc : T < c) (hgap : ∀ x ∈ Lv, x ≤ c → x ≤ T)
      {W D A₀ : Set N} {a : ℝ → ℝ} {c₁ η r δ τ : ℝ}
    {C : Finset ℝ} {f' : OpenPartialHomeomorph (ℂ × ℝ) N}
    (hsq : F.IsSquareTube φ e v T c W D A₀ a c₁ η r δ τ C f') {Λ : ℝ} (hΛ : 4 ≤ Λ)
    {p : ℂ → ℂ} {κ ψ : ℝ → ℝ} {cap : ℝ → ℝ → ℝ}
    (hcapc : ContDiff ℝ ∞ (uncurry cap))
    (hcap : ∀ m, 0 < m → (∀ x, 0 < deriv (cap m) x) ∧
      (∀ x, (0 < cap m x ↔ 0 < x) ∧ (cap m x = 0 ↔ x = 0)) ∧
      (∀ x ∈ Icc 0 m, cap m x = x) ∧ ∀ x, m < x → m < cap m x)
    {f : OpenPartialHomeomorph (ℂ × ℝ) N}
    (hf : F.IsJoinedChart φ v T c a η r δ e f' Λ p κ ψ cap f) :
    ∃ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧
      (∀ q ∈ slideBox Λ, 0 ≤ q.2 → (φ (f q) = 1 ↔ g (q.2, q.1.re) = 0)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-Λ) Λ, g (x, y) = 0 → fderiv ℝ g (x, y) ≠ 0) ∧
      (∀ y ∈ Icc (-Λ) Λ, g (0, y) = 0 → deriv (fun y => g (0, y)) y ≠ 0) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-Λ) 1, g (x, y) = 0 ↔
        x ∈ (Lv.filter (· ≤ T)).image (· / c)) ∧
      (∃ s : ℝ → ℝ, ∀ q ∈ slideBox Λ, q.1.re ≤ 1 → q.2 ∈ (Lv.filter (· ≤ T)).image (· / c) →
        0 < s q.2 * deriv (fun x => (φ (f (q.1, x))).im) q.2) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-Λ) Λ, a (κ y) ≤ x → (g (x, y) = 0 ↔ x = a (κ y)) := by
  have hδ := hsq.small.1
  have hT0 : 0 < T := (he.levels hT).1
  have hc0 : 0 < c := hT0.trans hc
  set m₀ := T / c + δ / 2 with hm₀def
  have hm₀ : 0 < m₀ := add_pos (div_pos hT0 hc0) (half_pos hδ)
  obtain ⟨hcapd, -, hcapid, hcapgt⟩ := hcap m₀ hm₀
  have hnn : ∀ {m : ℝ}, 0 < m → ∀ x : ℝ, 0 ≤ x → 0 ≤ cap m x := fun hm x hx => by
    rcases hx.eq_or_lt with h | h
    · exact (((hcap _ hm).2.1 x).2.2 h.symm).ge
    · exact (((hcap _ hm).2.1 x).1.2 h).le
  have habs : ∀ q ∈ slideBox Λ, |q.1.re| < Λ + 1 ∧ |q.1.im| < 4 := fun q hq =>
    ⟨by linarith [hq.1], by linarith [hq.2.1]⟩
  have haxis : ∀ y ∈ Icc (-Λ) Λ, ∀ x ∈ Icc (0 : ℝ) 1, (((y : ℂ), x) : ℂ × ℝ) ∈ slideBox Λ :=
    fun y hy x hx => ⟨by simpa using abs_le.2 hy, by simp,
      abs_le.2 ⟨by linarith [hx.1], hx.2⟩⟩
  -- left of the square the levels
  have hfinger : ∀ q : ℂ × ℝ, |q.1.re| < Λ + 1 → |q.1.im| < 4 → q.1.re < 3 / 2 → 0 ≤ q.2 →
      (φ (f q) = 1 ↔ c * cap m₀ q.2 ∈ Lv) := fun q h1 h2 h3 h4 => by
    rw [hf.eq_finger q h1 h2 h3]
    exact he.sheet_iff _ (hf.finger_mem q h1 h2).1 (mul_nonneg hc0.le (hnn hm₀ _ h4))
  have hlevel : ∀ x : ℝ, 0 ≤ x →
      (c * cap m₀ x ∈ Lv ↔ x ∈ (Lv.filter (· ≤ T)).image (· / c)) := fun x hx => by
    -- the scaled cap stays below the gap
    have hlow : c * cap m₀ x ∈ Lv → c * cap m₀ x ≤ T := fun hl => hgap _ hl <| by
      have h := (hf.finger_mem ((0 : ℂ), x) (by simp; linarith) (by simp)).2.2
      nlinarith [hsq.small.2.2.2.2.1]
    simp only [Finset.mem_image, Finset.mem_filter]
    rcases le_or_gt x m₀ with h | h
    · rw [hcapid x ⟨hx, h⟩] at hlow ⊢
      refine ⟨fun hl => ⟨_, ⟨hl, hlow hl⟩, by field_simp⟩, ?_⟩
      rintro ⟨l, ⟨hl, -⟩, rfl⟩
      rwa [mul_div_cancel₀ _ hc0.ne']
    · refine iff_of_false (fun hl => ?_) ?_
      · have h1 := hlow hl
        have h2 : c * m₀ = T + c * (δ / 2) := by rw [hm₀def]; field_simp
        nlinarith [hcapgt x h]
      · rintro ⟨l, ⟨-, hl⟩, rfl⟩
        linarith [div_le_div_of_nonneg_right hl hc0.le]
  -- the equation on the plane of the two coordinates
  set Φ : ℝ × ℝ → ℂ × ℝ := fun w => ((w.2 : ℂ), w.1)
  have hΦ : ContDiff ℝ ∞ Φ := (Complex.ofRealCLM.contDiff.comp contDiff_snd).prodMk contDiff_fst
  set F₁ : ℝ × ℝ → ℂ := fun w => φ (f (Φ w))
  have hU : IsOpen (Φ ⁻¹' f.source) := f.open_source.preimage hΦ.continuous
  have hFs : ContDiffOn ℝ ∞ F₁ (Φ ⁻¹' f.source) :=
    ((hφ.contMDiff.comp_contMDiffOn hf.isLevelChart.contMDiffOn).contDiffOn).comp hΦ.contDiffOn
      fun w hw => hw
  have hside : ∀ q ∈ slideBox Λ, 0 ≤ q.2 → 0 ≤ P.height (f q) := fun q hq h => by
    rcases h.eq_or_lt with h' | h'
    · exact ((hf.isLevelChart.eq_zero_iff q (hf.box_subset hq)).2 h'.symm).ge
    · exact ((hf.isLevelChart.pos_iff q (hf.box_subset hq)).2 h').le
  have hnorm : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-Λ) Λ, ‖F₁ w‖ = 1 := fun w hw =>
    hφ.norm_eq_one _ (hside _ (haxis _ hw.2 _ hw.1) hw.1.1)
  obtain ⟨g, hg, hgF⟩ := exists_halfAngle_equation hU hFs zero_le_one (by linarith : -Λ ≤ Λ)
    (fun w hw => hf.box_subset (haxis _ hw.2 _ hw.1))
    (fun w hw h => by simpa [h] using hnorm w hw)
  have hiff : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-Λ) Λ,
      g (x, y) = 0 ↔ φ (f ((y : ℂ), x)) = 1 := fun x hx y hy => by
    rw [(hgF (x, y) ⟨hx, hy⟩).1, hnorm _ ⟨hx, hy⟩, Complex.ofReal_one]
  -- right of `y = 1 / 2` the square
  set G : ℂ × ℝ → ℂ × ℝ := squareCoordinates κ ψ cap fun Y => a Y + δ / 2
  have hG : ∀ q : ℂ × ℝ, (G q).1 = (κ q.1.re : ℂ) + cap (a (κ q.1.re) + δ / 2) q.2 * Complex.I ∧
      (G q).2 = ψ q.1.im := fun q => ⟨rfl, rfl⟩
  have hGim : ∀ q : ℂ × ℝ, |q.1.re| < Λ + 1 → |q.1.im| < 4 → 1 / 2 < q.1.re → 0 ≤ q.2 →
      0 ≤ (G q).1.im := fun q h1 h2 h3 h4 => by
    rw [(hG q).1]
    simpa using hnn (hf.square_mem q h1 h2 h3).2.2.2 _ h4
  -- the imaginary part near a point of the sheet
  have himd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-Λ) Λ,
      HasFDerivAt (fun w => (F₁ w).im) (fderiv ℝ (fun w => (F₁ w).im) (x, y)) (x, y) :=
    fun x hx y hy => (((Complex.imCLM.contDiff.comp_contDiffOn hFs).contDiffAt
      (hU.mem_nhds (hf.box_subset (haxis y hy x hx)))).differentiableAt (by simp)).hasFDerivAt
  have hsquare : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-Λ) Λ, 3 / 2 ≤ y → φ (f ((y : ℂ), x)) = 1 →
      (∃ (L : ℂ →L[ℝ] ℝ) (z₁ z₂ : ℂ), L ≠ 0 ∧ fderiv ℝ (fun w => (F₁ w).im) (x, y) (1, 0) = L z₁ ∧
        fderiv ℝ (fun w => (F₁ w).im) (x, y) (0, 1) = L z₂ ∧ z₁.re = 0 ∧ z₁.im ≠ 0 ∧ z₂.re ≠ 0 ∧
        (x = 0 → z₂.im = 0 ∧ L 1 ≠ 0)) := by
    intro x hx y hy hy' h1
    obtain ⟨hre, him⟩ := habs _ (haxis y hy x hx)
    have hy2 : (1 / 2 : ℝ) < ((y : ℂ), x).1.re := by simp; linarith
    obtain ⟨hbox, -, -, hm⟩ := hf.square_mem _ hre him hy2
    simp only [Complex.ofReal_re] at hm
    set h : ℂ → ℝ := fun z => (φ (f' (z, ψ 0))).im
    set z₀ : ℂ := (G ((y : ℂ), x)).1
    have hz₀ : squareCoordinates κ ψ cap (fun Y => a Y + δ / 2) ((y : ℂ), x) = (z₀, ψ 0) :=
      Prod.ext rfl (by simp [squareCoordinates])
    have hval : φ (f' (z₀, ψ 0)) = 1 := by
      rw [← hz₀, ← hf.eq_square _ hre him hy2]; exact h1
    have hh : ContDiffAt ℝ ∞ h z₀ :=
      Complex.imCLM.contDiff.contDiffAt.comp z₀ (((hφ.contMDiff.comp_contMDiffOn
        hsq.contMDiffOn).contDiffOn.contDiffAt (f'.open_source.mem_nhds
          (hz₀ ▸ hsq.box_subset hbox))).comp z₀ (contDiffAt_id.prodMk contDiffAt_const))
    have hhd : HasFDerivAt h (fderiv ℝ h z₀) z₀ := (hh.differentiableAt (by simp)).hasFDerivAt
    have hmy : ∀ᶠ t in 𝓝 y, 0 < a (κ t) + δ / 2 :=
      ((hsq.contDiff_profile.continuous.comp hf.progress.1.continuous).add
        continuous_const).continuousAt.eventually_const_lt hm
    have hk : ∀ t, HasDerivAt (fun t => (κ t : ℂ)) ((deriv κ t : ℝ) : ℂ) t := fun t =>
      (hf.progress.1.differentiable (by simp) t).hasDerivAt.ofReal_comp
    set mκ : ℝ → ℝ := fun t => a (κ t) + δ / 2
    have hmκ : ContDiff ℝ ∞ mκ :=
      (hsq.contDiff_profile.comp hf.progress.1).add contDiff_const
    set d₂ := deriv (fun t => cap (mκ t) x) y
    have hd₂ : HasDerivAt (fun t => cap (mκ t) x) d₂ y :=
      ((hcapc.comp (hmκ.prodMk contDiff_const)).differentiable (by simp) y).hasDerivAt
    set d₁ := deriv (cap (mκ y)) x
    have hd₁ : HasDerivAt (cap (mκ y)) d₁ x :=
      ((hcapc.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x).hasDerivAt
    have hline₁ : HasDerivAt (fun s : ℝ => ((s, y) : ℝ × ℝ)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    have hline₂ : HasDerivAt (fun s : ℝ => ((x, s) : ℝ × ℝ)) (0, 1) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    have hev : ∀ᶠ w in 𝓝 (x, y), (F₁ w).im =
        h ((κ w.2 : ℂ) + cap (mκ w.2) w.1 * Complex.I) := by
      have hopen : IsOpen {w : ℝ × ℝ | |w.2| < Λ + 1 ∧ 1 / 2 < w.2} :=
        (isOpen_lt continuous_snd.abs continuous_const).inter
          (isOpen_lt continuous_const continuous_snd)
      filter_upwards [hopen.mem_nhds ⟨by simpa using hre, by linarith⟩] with w ⟨hw1, hw2⟩
      show (φ (f ((w.2 : ℂ), w.1))).im = _
      rw [hf.eq_square _ (by simpa using hw1) (by simp) (by simpa using hw2)]
      simp [h, squareCoordinates, mκ]
    have hev₁ : ((fun w => (F₁ w).im) ∘ fun s => (s, y)) =ᶠ[𝓝 x]
        h ∘ fun s => (κ y : ℂ) + cap (mκ y) s * Complex.I :=
      hline₁.continuousAt.tendsto.eventually hev
    have hev₂ : ((fun w => (F₁ w).im) ∘ fun t => (x, t)) =ᶠ[𝓝 y]
        h ∘ fun t => (κ t : ℂ) + cap (mκ t) x * Complex.I :=
      hline₂.continuousAt.tendsto.eventually hev
    refine ⟨fderiv ℝ h z₀, (d₁ : ℂ) * Complex.I, ((deriv κ y : ℝ) : ℂ) + (d₂ : ℂ) * Complex.I,
      ?_, ?_, ?_, by simp, by simpa using ((hcap _ hm).1 x).ne', by
        simpa using (hf.progress.2.1 y).ne', fun h0 => ?_⟩
    · have := hsq.regular _ hbox (hGim _ hre him hy2 hx.1) (by rw [hz₀]; exact hval)
      rwa [hz₀] at this
    · refine ((himd x hx y hy).comp_hasDerivAt x hline₁).unique ((hhd.comp_hasDerivAt_of_eq x
        ((hd₁.ofReal_comp.mul_const Complex.I).const_add (κ y : ℂ)) ?_).congr_of_eventuallyEq hev₁)
      simp [z₀, G, squareCoordinates, mκ]
    · refine ((himd x hx y hy).comp_hasDerivAt y hline₂).unique ((hhd.comp_hasDerivAt_of_eq y
        ((hk y).add (hd₂.ofReal_comp.mul_const Complex.I)) ?_).congr_of_eventuallyEq hev₂)
      simp [z₀, G, squareCoordinates, mκ]
    · have hd0 : d₂ = 0 := hd₂.unique ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq
        (hmy.mono fun t ht => ((hcap _ ht).2.1 x).2.2 h0))
      refine ⟨by simp [hd0], ?_⟩
      have him0 : z₀.im = 0 := by
        simpa [z₀, G, squareCoordinates] using ((hcap _ hm).2.1 x).2.2 h0
      have := hsq.transverse _ hbox (by rw [hz₀]; exact him0) (by rw [hz₀]; exact hval)
      rwa [hz₀] at this
  -- the finger part
  obtain ⟨s, hs⟩ := he.climbs
  have hclimb : ∀ (Z : ℂ) (x : ℝ), |Z.re| < Λ + 1 → |Z.im| < 4 → Z.re < 3 / 2 →
      c * cap m₀ x ∈ Lv → 0 < s (c * cap m₀ x) * deriv (fun x => (φ (f (Z, x))).im) x := by
    intro Z x h1 h2 h3 hl
    have hbox := (hf.finger_mem (Z, x) h1 h2).1
    set h : ℝ → ℝ := fun t => (φ (e (p Z, t))).im
    have hh : HasDerivAt h (deriv h (c * cap m₀ x)) (c * cap m₀ x) := by
      refine ((ContDiffAt.differentiableAt (n := ∞) ?_ (by simp))).hasDerivAt
      exact Complex.imCLM.contDiff.contDiffAt.comp _ (((hφ.contMDiff.comp_contMDiffOn
        he.isLevelChart.contMDiffOn).contDiffOn.contDiffAt
          (e.open_source.mem_nhds (he.box_subset hbox))).comp _
            (contDiffAt_const.prodMk contDiffAt_id))
    have hd : HasDerivAt (cap m₀) (deriv (cap m₀) x) x :=
      ((hcapc.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x).hasDerivAt
    have hD := (hh.comp x (hd.const_mul c)).congr_of_eventuallyEq
      (f₁ := fun x => (φ (f (Z, x))).im) (Eventually.of_forall fun t => by
        show (φ (f (Z, t))).im = _
        rw [hf.eq_finger (Z, t) h1 h2 h3]; rfl)
    rw [hD.deriv, ← mul_assoc]
    exact mul_pos (hs _ hbox hl) (mul_pos hc0 (hcapd x))
  refine ⟨g, hg, fun q hq hq0 => ?_, fun x hx y hy hgz h0 => ?_, fun y hy hgz h0 => ?_,
    fun x hx y hy => ?_, ⟨fun x => s (c * cap m₀ x), fun q hq h1 h2 => ?_⟩, fun x hx y hy hax => ?_⟩
  · -- nothing depends on `t`
    have hx : q.2 ∈ Icc (0 : ℝ) 1 := ⟨hq0, (le_abs_self _).trans hq.2.2⟩
    have hy : q.1.re ∈ Icc (-Λ) Λ := abs_le.1 hq.1
    obtain ⟨h1, h2⟩ := habs q hq
    obtain ⟨h1', h2'⟩ := habs _ (haxis _ hy _ hx)
    rw [hiff _ hx _ hy]
    rcases lt_or_ge q.1.re (3 / 2) with h | h
    · rw [hfinger q h1 h2 h hq0, hfinger _ h1' h2' (by simpa using h) hq0]
    · have h3 : 1 / 2 < q.1.re := by linarith
      have h3' : 1 / 2 < (((q.1.re : ℂ), q.2) : ℂ × ℝ).1.re := by simpa using h3
      rw [hf.eq_square q h1 h2 h3, hf.eq_square _ h1' h2' h3',
        hsq.sheet_iff _ (hf.square_mem q h1 h2 h3).1 (hGim q h1 h2 h3 hq0),
        hsq.sheet_iff _ (hf.square_mem _ h1' h2' h3').1 (hGim _ h1' h2' h3' hq0),
        (hG q).1, (hG _).1]
      simp
  · have h1 := (hiff x hx y hy).1 hgz
    obtain ⟨k, hk⟩ := (hgF (x, y) ⟨hx, hy⟩).2 hgz
    rw [h0, smul_zero] at hk
    rcases lt_or_ge y (3 / 2) with h | h
    · obtain ⟨hre, him⟩ := habs _ (haxis y hy x hx)
      have h2 := hclimb (y : ℂ) x hre him (by simpa using h)
        ((hfinger _ hre him (by simpa using h) hx.1).1 h1)
      have hline : HasDerivAt (fun s : ℝ => ((s, y) : ℝ × ℝ)) (1, 0) x :=
        (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
      have hd' : deriv ((fun w => (F₁ w).im) ∘ fun s => (s, y)) x =
          fderiv ℝ (fun w => (F₁ w).im) (x, y) (1, 0) :=
        ((himd x hx y hy).comp_hasDerivAt x hline).deriv
      rw [show (fun x => (φ (f ((y : ℂ), x))).im) = (fun w => (F₁ w).im) ∘ fun s => (s, y) from rfl,
        hd', hk] at h2
      simp at h2
    · obtain ⟨L, z₁, z₂, hL, e₁, e₂, hz1r, hz1i, hz2r, -⟩ := hsquare x hx y hy h h1
      refine hL (ContinuousLinearMap.ext fun z => ?_)
      have e₁' : L z₁ = 0 := by rw [← e₁, hk]; rfl
      have e₂' : L z₂ = 0 := by rw [← e₂, hk]; rfl
      have hz : z = (z.re / z₂.re) • z₂ + ((z.im - z.re / z₂.re * z₂.im) / z₁.im) • z₁ := by
        apply Complex.ext <;> simp [hz1r, hz1i, hz2r]
      rw [hz, map_add, map_smul, map_smul, e₁', e₂']
      simp
  · have hx : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h1 := (hiff 0 hx y hy).1 hgz
    obtain ⟨k, hk⟩ := (hgF (0, y) ⟨hx, hy⟩).2 hgz
    rcases lt_or_ge y (3 / 2) with h | h
    · obtain ⟨hre, him⟩ := habs _ (haxis y hy 0 hx)
      have := (hfinger _ hre him (by simpa using h) le_rfl).1 h1
      rw [((hcap _ hm₀).2.1 0).2.2 rfl, mul_zero] at this
      exact lt_irrefl _ (he.levels this).1
    · obtain ⟨L, z₁, z₂, -, -, e₂, -, -, hz2r, hz0⟩ := hsquare 0 hx y hy h h1
      obtain ⟨hz2i, hL⟩ := hz0 rfl
      have hgd : fderiv ℝ g (0, y) (0, 1) = 0 :=
        ((hg.differentiable (by simp) (0, y)).hasFDerivAt.comp_hasDerivAt y
          ((hasDerivAt_const y (0 : ℝ)).prodMk (hasDerivAt_id y))).deriv ▸ h0
      rw [hk, smul_apply, hgd, smul_zero, show z₂ = z₂.re • (1 : ℂ) from
        Complex.ext (by simp) (by simp [hz2i]), map_smul, smul_eq_mul] at e₂
      exact mul_ne_zero hz2r hL e₂.symm
  · have hy' : y ∈ Icc (-Λ) Λ := ⟨hy.1, by linarith [hy.2]⟩
    obtain ⟨hre, him⟩ := habs _ (haxis y hy' x hx)
    rw [hiff x hx y hy', hfinger _ hre him (by simp; linarith [hy.2]) hx.1, hlevel x hx.1]
  · have hx : 0 ≤ q.2 := by
      obtain ⟨l, hl, e'⟩ := Finset.mem_image.1 h2
      exact e' ▸ (div_nonneg (he.levels (Finset.mem_of_mem_filter l hl)).1.le hc0.le)
    exact hclimb q.1 q.2 (habs q hq).1 (habs q hq).2 (by linarith) ((hlevel q.2 hx).2 h2)
  · obtain ⟨hre, him⟩ := habs _ (haxis y hy x hx)
    rw [hiff x hx y hy]
    rcases lt_or_ge y (3 / 2) with h | h
    · rw [hfinger _ hre him (by simpa using h) hx.1, hlevel x hx.1]
      rw [hsq.profile_left _ (hf.progress.2.2.2.2 y h.le)] at hax ⊢
      refine ⟨fun hl => ?_,
        fun e' => Finset.mem_image.2 ⟨T, Finset.mem_filter.2 ⟨hT, le_rfl⟩, e'.symm⟩⟩
      obtain ⟨l, hl', rfl⟩ := Finset.mem_image.1 hl
      exact le_antisymm (div_le_div_of_nonneg_right (Finset.mem_filter.1 hl').2 hc0.le) hax
    · have h3 : (1 / 2 : ℝ) < ((y : ℂ), x).1.re := by simp; linarith
      obtain ⟨hbox, -, -, hm⟩ := hf.square_mem _ hre him h3
      simp only [Complex.ofReal_re] at hm
      obtain ⟨-, -, hid, hgt⟩ := hcap _ hm
      have e₁ : (G ((y : ℂ), x)).1.re = κ y := by simp [(hG _).1]
      have e₂ : (G ((y : ℂ), x)).1.im = cap (a (κ y) + δ / 2) x := by simp [(hG _).1]
      rw [hf.eq_square _ hre him h3, hsq.top_iff _ hbox (hGim _ hre him h3 hx.1) ?_, e₁, e₂]
      · rcases le_or_gt x (a (κ y) + δ / 2) with h' | h'
        · rw [hid x ⟨hx.1, h'⟩]
        · refine iff_of_false ?_ ?_ <;> intro e' <;> linarith [hgt x h']
      · rw [e₁, e₂]
        rcases le_or_gt x (a (κ y) + δ / 2) with h' | h'
        · rw [hid x ⟨hx.1, h'⟩]; exact hax
        · linarith [hgt x h']

end Canon.Sutured

end
