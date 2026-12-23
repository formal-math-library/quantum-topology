import Canon.Other.Proofs.Lemmas.Manifold.Surface.FlatCurve
import Canon.Other.Proofs.Lemmas.Topology.Plane.ConvexCrossCuts

/-!
# Rectangles along a curve in a surface

Between two nearby points of a flat curve, seen in one chart, there is an embedded rectangle about
the curve whose left side is vertical in this chart and whose right side is vertical in a chart at
the right end: the part of the right side up to a small height is straightened by a crosscut
homeomorphism of a box about the end, and the trapezoid so obtained is swept linearly.

## Main results

* `Canon.exists_halfRectangle`: the half above the curve, in the plane;
* `Canon.exists_side_sign`: the sides of the curve in two flat charts;
* `Canon.exists_curveRectangle`: the rectangle.
-/

noncomputable section

open Set Metric Filter Topology

namespace Canon

/-- A sweep from a vertical segment at `a` to an arc rising from the axis at `b > a`, near `b`
within a box, which keeps the axis, stays strictly above it elsewhere and right of `a` off the
vertical segment. -/
theorem exists_halfRectangle {a b θ s₀ : ℝ} (hθ : 0 < θ) (hab : a < b - θ) (hs₀ : 0 < s₀)
    {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 s₀)) (hgi : InjOn g (Icc 0 s₀)) (hg0 : g 0 = b)
    (hgim : ∀ s ∈ Ioc 0 s₀, 0 < (g s).im)
    (hgb : ∀ s ∈ Icc 0 s₀, |(g s).re - b| < θ ∧ (g s).im < θ) :
    ∃ μ, 0 < μ ∧ μ ≤ s₀ ∧ ∃ f : ℝ × ℝ → ℂ, ContinuousOn f (Icc a b ×ˢ Icc 0 μ) ∧
      InjOn f (Icc a b ×ˢ Icc 0 μ) ∧ (∀ x ∈ Icc a b, f (x, 0) = x) ∧
      (∀ y ∈ Icc 0 μ, f (a, y) = ⟨a, y⟩ ∧ f (b, y) = g y) ∧
      ∀ p ∈ Icc a b ×ˢ Icc 0 μ, (f p).re ∈ Icc a (b + θ) ∧ (f p).im ∈ Icc 0 θ ∧
        (0 < p.2 → 0 < (f p).im) ∧ (a < p.1 → a < (f p).re) := by
  set η := (g s₀).im / 2
  have hη : 0 < η := half_pos (hgim s₀ ⟨hs₀, le_rfl⟩)
  have hηθ : η < θ := by
    have := (hgb s₀ ⟨hs₀.le, le_rfl⟩).2
    simp only [η] at hη ⊢
    linarith
  have hgc : ContinuousOn (fun s ↦ (g s).im) (Icc 0 s₀) :=
    Complex.continuous_im.comp_continuousOn hg
  -- the first time the arc reaches the height `η`
  obtain ⟨s₁, ⟨hs₁, hs₁η : η ≤ (g s₁).im⟩, hmin⟩ := (isCompact_Icc.of_isClosed_subset
    (hgc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left :
      IsCompact (Icc 0 s₀ ∩ (fun s ↦ (g s).im) ⁻¹' Ici η)).exists_isLeast
    ⟨s₀, ⟨hs₀.le, le_rfl⟩, (half_le_self (hgim s₀ ⟨hs₀, le_rfl⟩).le : η ≤ (g s₀).im)⟩
  have hs₁0 : 0 < s₁ := hs₁.1.lt_of_ne (by
    rintro rfl
    simp [hg0] at hs₁η
    linarith)
  have hbelow : ∀ s ∈ Ico 0 s₁, (g s).im < η := fun s hs ↦ not_le.1 fun h ↦
    (hmin ⟨⟨hs.1, hs.2.le.trans hs₁.2⟩, h⟩).not_gt hs.2
  have hle : (g s₁).im ≤ η := le_on_closure (s := Ico 0 s₁) (g := fun _ ↦ η)
    (fun x hx ↦ (hbelow x hx).le)
    (by rw [closure_Ico hs₁0.ne]; exact hgc.mono (Icc_subset_Icc le_rfl hs₁.2)) continuousOn_const
    (by rw [closure_Ico hs₁0.ne]; exact ⟨hs₁0.le, le_rfl⟩)
  set q := g s₁
  have hqη : q.im = η := le_antisymm hle hs₁η
  have hqb := (hgb s₁ hs₁).1
  -- straighten it in the box
  set K : Set ℂ := Icc (b - θ) (b + θ) ×ℂ Icc 0 η
  have hKint : interior K = Ioo (b - θ) (b + θ) ×ℂ Ioo 0 η := by
    rw [Complex.interior_reProdIm, interior_Icc, interior_Icc]
  have hKf : ∀ z : ℂ, |z.re - b| < θ → z.im = 0 ∨ z.im = η → z ∈ frontier K := fun z hz hi ↦ by
    rw [(isClosed_Icc.reProdIm isClosed_Icc).frontier_eq, hKint]
    have := abs_lt.1 hz
    refine ⟨⟨⟨by linarith, by linarith⟩, ?_⟩, fun h ↦ ?_⟩
    · rcases hi with h | h <;> simp [h, hη.le]
    · rcases hi with h' | h' <;> simp [Complex.mem_reProdIm, h'] at h
  have hKc : Convex ℝ K := ((convex_Icc _ _).linear_preimage Complex.reLm).inter
    ((convex_Icc _ _).linear_preimage Complex.imLm)
  have hat : ∀ t ∈ Icc (0 : ℝ) 1, s₁ * t ∈ Icc 0 s₀ := fun t ht ↦
    ⟨mul_nonneg hs₁0.le ht.1, (mul_le_of_le_one_right hs₁0.le ht.2).trans hs₁.2⟩
  have hγ : IsConvexCrossCut K fun t ↦ g (s₁ * t) :=
    { continuousOn := hg.comp (Continuous.continuousOn (by fun_prop)) hat
      injOn := fun t ht u hu h ↦ mul_left_cancel₀ hs₁0.ne' (hgi (hat t ht) (hat u hu) h)
      zero_mem := by simpa [hg0] using hKf b (by simpa using hθ) (.inl (Complex.ofReal_im b))
      one_mem := by simpa [q] using hKf q hqb (.inr hqη)
      mapsTo := fun t ht ↦ by
        have := hgb _ (hat t (Ioo_subset_Icc_self ht))
        rw [hKint]
        exact ⟨⟨by linarith [(abs_lt.1 this.1).1], by linarith [(abs_lt.1 this.1).2]⟩,
          hgim _ ⟨mul_pos hs₁0 ht.1, (hat t (Ioo_subset_Icc_self ht)).2⟩,
          hbelow _ ⟨(mul_pos hs₁0 ht.1).le, mul_lt_of_lt_one_right hs₁0 ht.2⟩⟩ }
  have hδ : IsConvexCrossCut K (segmentArc b q) := by
    refine isConvexCrossCut_segmentArc (hKf b (by simpa using hθ) (.inl (Complex.ofReal_im b)))
      (hKf q hqb (.inr hqη)) (fun h ↦ ?_) ?_
    · have := congrArg Complex.im h
      simp [hqη] at this
      linarith
    · rw [hKint]
      rintro z ⟨u, v, hu, hv, huv, rfl⟩
      have := abs_lt.1 hqb
      obtain rfl : u = 1 - v := by linarith
      simp [Complex.mem_reProdIm, hqη]
      exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by positivity, by nlinarith⟩⟩
  obtain ⟨χ, hχout, hχ⟩ := exists_homeomorph_crossCut hKc
    (isCompact_Icc.reProdIm isCompact_Icc)
    ⟨⟨b, η / 2⟩, by rw [hKint]; simp [Complex.mem_reProdIm, hθ, hη]⟩ hγ hδ
    (by simp [hg0, segmentArc]) (by simp [segmentArc, q])
  have hχK : ∀ x, x ∈ interior K → χ.symm x ∈ interior K := fun x hx ↦ by
    by_contra h
    have h' := hχout _ h
    rw [χ.apply_symm_apply] at h'
    exact h (h' ▸ hx)
  have hχfix : ∀ x, x ∉ interior K → χ.symm x = x := fun x hx ↦ by
    rw [χ.symm_apply_eq, hχout x hx]
  -- the swept trapezoid
  set μ := min s₁ η
  have hμ : 0 < μ := lt_min hs₁0 hη
  let u : ℝ → ℝ := fun x ↦ (x - a) / (b - a)
  have hba : 0 < b - a := by linarith
  have hu : ∀ x ∈ Icc a b, u x ∈ Icc (0 : ℝ) 1 := fun x hx ↦
    ⟨div_nonneg (by linarith [hx.1]) hba.le, (div_le_one hba).2 (by linarith [hx.2])⟩
  let h : ℝ × ℝ → ℝ := fun p ↦ p.2 * ((1 - u p.1) + u p.1 * (η / s₁))
  let Q : ℝ × ℝ → ℂ := fun p ↦
    ⟨(1 - u p.1) * a + u p.1 * (b + h p / η * (q.re - b)), h p⟩
  have hslope : ∀ x ∈ Icc a b, 0 < (1 - u x) + u x * (η / s₁) := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := hu x hx
    rcases h2.eq_or_lt with h2 | h2
    · rw [h2]
      simpa using div_pos hη hs₁0
    · nlinarith [mul_nonneg h1 (div_pos hη hs₁0).le]
  have hh : ∀ p ∈ Icc a b ×ˢ Icc 0 μ, 0 ≤ h p ∧ h p ≤ η := fun p hp ↦ by
    obtain ⟨hx, hy⟩ := hp
    refine ⟨mul_nonneg hy.1 (hslope _ hx).le, ?_⟩
    have h1 : p.2 ≤ η := hy.2.trans (min_le_right _ _)
    have h2 : p.2 * (η / s₁) ≤ η :=
      (mul_le_mul_of_nonneg_right (hy.2.trans (min_le_left _ _)) (div_pos hη hs₁0).le).trans
        (by rw [mul_div_cancel₀ _ hs₁0.ne'])
    calc h p = (1 - u p.1) * p.2 + u p.1 * (p.2 * (η / s₁)) := by simp only [h]; ring
      _ ≤ (1 - u p.1) * η + u p.1 * η := add_le_add
          (mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 (hu _ hx).2))
          (mul_le_mul_of_nonneg_left h2 (hu _ hx).1)
      _ = η := by ring
  have hlen : ∀ p ∈ Icc a b ×ˢ Icc 0 μ, 0 < b + h p / η * (q.re - b) - a ∧
      b + h p / η * (q.re - b) ≤ b + θ := fun p hp ↦ by
    obtain ⟨h1, h2⟩ := hh p hp
    have h3 : h p / η ≤ 1 := (div_le_one hη).2 h2
    have h4 := abs_lt.1 hqb
    have h5 : 0 ≤ h p / η := div_nonneg h1 hη.le
    exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨μ, hμ, (min_le_left _ _).trans hs₁.2, χ.symm ∘ Q,
    χ.symm.continuous.comp_continuousOn (Continuous.continuousOn ?_),
    χ.symm.injective.comp_injOn fun p hp p' hp' hQ ↦ ?_, fun x hx ↦ ?_, fun y hy ↦ ⟨?_, ?_⟩,
    fun p hp ↦ ?_⟩
  · refine Complex.equivRealProdCLM.symm.continuous.comp (f := fun p ↦
      ((1 - u p.1) * a + u p.1 * (b + h p / η * (q.re - b)), h p)) ?_
    simp only [h, u]
    fun_prop
  · have hi : h p = h p' := congrArg Complex.im hQ
    have hr := congrArg Complex.re hQ
    simp only [Q, hi] at hr
    have hu' : u p.1 = u p'.1 := by
      have : (u p.1 - u p'.1) * (b + h p' / η * (q.re - b) - a) = 0 := by linarith
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (hlen p' hp').1.ne')
    have hx : p.1 = p'.1 := by
      have := congrArg (· * (b - a)) hu'
      simpa [u, hba.ne'] using this
    refine Prod.ext hx ?_
    simp only [h, hx] at hi
    exact mul_right_cancel₀ (hslope _ hp'.1).ne' hi
  · have hQ0 : Q (x, 0) = x := by
      apply Complex.ext <;> simp [Q, h, u]
      field_simp
      ring
    rw [Function.comp_apply, hQ0]
    exact hχfix _ fun h ↦ by simp [hKint, Complex.mem_reProdIm] at h
  · have : Q (a, y) = ⟨a, y⟩ := by simp [Q, h, u]
    rw [Function.comp_apply, this]
    exact hχfix _ fun h ↦ by
      simp [hKint, Complex.mem_reProdIm] at h
      linarith [h.1.1]
  · have ht : y / s₁ ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hy.1 hs₁0.le, (div_le_one hs₁0).2 (hy.2.trans (min_le_left _ _))⟩
    have : Q (b, y) = segmentArc b q (y / s₁) := by
      apply Complex.ext <;> simp [Q, h, u, segmentArc, hqη, hba.ne'] <;> field_simp
      ring
    rw [Function.comp_apply, χ.symm_apply_eq, this]
    have := hχ _ ht
    rwa [mul_div_cancel₀ _ hs₁0.ne', eq_comm] at this
  · obtain ⟨hu0, hu1⟩ := hu _ hp.1
    obtain ⟨hl, hr⟩ := hlen p hp
    have hre : (Q p).re = a + u p.1 * (b + h p / η * (q.re - b) - a) := by simp [Q]; ring
    by_cases hK : Q p ∈ interior K
    · have := hχK _ hK
      rw [hKint] at this
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := this
      exact ⟨⟨by simp only [Function.comp_apply]; linarith, h2.le⟩, ⟨h3.le, by
        simp only [Function.comp_apply]; linarith⟩, fun _ ↦ h3, fun _ ↦ by
        simp only [Function.comp_apply]; linarith⟩
    · rw [Function.comp_apply, hχfix _ hK]
      refine ⟨⟨hre ▸ le_add_of_nonneg_right (mul_nonneg hu0 hl.le), ?_⟩,
        ⟨(hh p hp).1, (hh p hp).2.trans hηθ.le⟩, fun hy ↦ mul_pos hy (hslope _ hp.1), fun hx ↦ ?_⟩
      · rw [hre]
        nlinarith
      · rw [hre]
        exact lt_add_of_pos_right a (mul_pos (div_pos (by linarith) hba) hl)

/-- Seen in a second flat chart, the two sides of a curve in a first one stay on one side each,
and on different ones. -/
theorem exists_side_sign {X : Type*} [TopologicalSpace X] {Γ : Set X}
    {c c' : OpenPartialHomeomorph ℂ X} (hc : ∀ z ∈ c.source, c z ∈ Γ ↔ z.im = 0)
    (hc' : ∀ z ∈ c'.source, c' z ∈ Γ ↔ z.im = 0) {b r : ℝ} (hr : 0 < r)
    (hball : ball (b : ℂ) r ⊆ c'.source ∩ c' ⁻¹' c.target) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ z ∈ ball (b : ℂ) r, 0 < z.im → 0 < σ * (c.symm (c' z)).im ∧
        0 < -σ * (c.symm (c' (starRingEnd ℂ z))).im := by
  set h : ℂ → ℂ := fun z ↦ c.symm (c' z)
  have hh : ContinuousOn h (ball (b : ℂ) r) := c.continuousOn_symm.comp
    (c'.continuousOn.mono fun z hz ↦ (hball hz).1) fun z hz ↦ (hball hz).2
  have hax : ∀ z ∈ ball (b : ℂ) r, (h z).im = 0 ↔ z.im = 0 := fun z hz ↦ by
    rw [← hc' z (hball hz).1, ← hc _ (c.map_target (hball hz).2), c.right_inv (hball hz).2]
  have hside : ∀ S : Set ℂ, Convex ℝ S → S ⊆ ball (b : ℂ) r → (∀ z ∈ S, z.im ≠ 0) →
      (∀ z ∈ S, 0 < (h z).im) ∨ ∀ z ∈ S, (h z).im < 0 := fun S hS hSb hS0 ↦ by
    have hne : ∀ z ∈ S, (h z).im ≠ 0 := fun z hz ↦ fun h0 ↦ hS0 z hz ((hax z (hSb hz)).1 h0)
    by_contra! hcon
    obtain ⟨⟨z, hz, hz0⟩, w, hw, hw0⟩ := hcon
    obtain ⟨v, hv, hv0⟩ := hS.isPreconnected.intermediate_value hz hw
      (Complex.continuous_im.comp_continuousOn (hh.mono hSb)) ⟨hz0, hw0⟩
    exact hne v hv hv0
  have hup : Convex ℝ (ball (b : ℂ) r ∩ {z | 0 < z.im}) :=
    (convex_ball _ _).inter (convex_halfSpace_im_gt 0)
  have hdown : Convex ℝ (ball (b : ℂ) r ∩ {z | z.im < 0}) :=
    (convex_ball _ _).inter (convex_halfSpace_im_lt 0)
  have hconj : ∀ z ∈ ball (b : ℂ) r, starRingEnd ℂ z ∈ ball (b : ℂ) r := fun z hz ↦ by
    rw [mem_ball, ← Complex.conj_ofReal b, Complex.dist_conj_conj]
    exact hz
  -- not both halves go to one side, the axis going to the axis
  have hne : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ z ∈ ball (b : ℂ) r, σ * (h z).im < 0 := fun σ hσ ↦ by
    have hopen : IsOpen (h '' ball (b : ℂ) r) := by
      have h1 : IsOpen (c' '' ball (b : ℂ) r) :=
        c'.isOpen_image_of_subset_source isOpen_ball fun z hz ↦ (hball hz).1
      have := c.isOpen_image_symm_of_subset_target h1 (by
        rintro _ ⟨z, hz, rfl⟩
        exact (hball hz).2)
      rwa [image_image] at this
    have hb : (b : ℂ) ∈ ball (b : ℂ) r := mem_ball_self hr
    obtain ⟨e, he, hsub⟩ := Metric.isOpen_iff.1 hopen _ (mem_image_of_mem h hb)
    obtain ⟨z, hz, hzw⟩ := hsub (show h b - (σ * (e / 2)) * Complex.I ∈ ball (h b) e by
      rcases hσ with rfl | rfl <;>
        simp [abs_of_pos he, half_lt_self he])
    refine ⟨z, hz, ?_⟩
    rw [hzw]
    simp [(hax b hb).2 (Complex.ofReal_im b)]
    rcases hσ with rfl | rfl <;> linarith
  have hsplit : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      (∀ z ∈ ball (b : ℂ) r ∩ {z | 0 < z.im}, 0 < σ * (h z).im) →
      ∀ z ∈ ball (b : ℂ) r ∩ {z | z.im < 0}, 0 < -σ * (h z).im := fun σ hσ hpos ↦ by
    obtain ⟨v, hv, hvn⟩ := hne σ hσ
    have hv' : v.im < 0 := by
      by_contra! h0
      rcases h0.eq_or_lt with h0 | h0
      · rw [(hax v hv).2 h0.symm, mul_zero] at hvn
        exact lt_irrefl _ hvn
      · exact (hpos v ⟨hv, h0⟩).not_gt hvn
    rcases hside _ hdown inter_subset_left fun z hz ↦ ne_of_lt hz.2 with h1 | h1 <;>
      rcases hσ with rfl | rfl <;> intro z hz <;>
      linarith [h1 v ⟨hv, hv'⟩, h1 z hz]
  rcases hside _ hup inter_subset_left fun z hz ↦ ne_of_gt hz.2 with h1 | h1
  · exact ⟨1, .inl rfl, fun z hz hzi ↦ ⟨by simpa using h1 z ⟨hz, hzi⟩,
      hsplit 1 (.inl rfl) (fun w hw ↦ by simpa using h1 w hw) _
        ⟨hconj z hz, by simpa using hzi⟩⟩⟩
  · exact ⟨-1, .inr rfl, fun z hz hzi ↦ ⟨by simpa using h1 z ⟨hz, hzi⟩,
      hsplit (-1) (.inr rfl) (fun w hw ↦ by simpa using h1 w hw) _
        ⟨hconj z hz, by simpa using hzi⟩⟩⟩

/-- Two half rectangles on the two sides of a curve form a rectangle about it. -/
theorem exists_curveRectangle {X : Type*} [TopologicalSpace X] {γ : ℝ → X}
    {c c' : OpenPartialHomeomorph ℂ X} {t t' δ δ' a b : ℝ} (hcs : c.source = ball (t : ℂ) δ)
    (hcs' : c'.source = ball (t' : ℂ) δ') (hct : ∀ s : ℝ, |s - t| < δ → c s = γ s)
    (hct' : ∀ s : ℝ, |s - t'| < δ' → c' s = γ s)
    (hc : ∀ z ∈ c.source, c z ∈ range γ → z.im = 0)
    (hc' : ∀ z ∈ c'.source, c' z ∈ range γ → z.im = 0) (hab : a < b) (ha : |a - t| < δ / 2)
    (hb : |b - t| < δ / 2) (hb' : |b - t'| < δ') :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ μ, 0 < μ ∧ ∃ F : ℝ × ℝ → X,
      ContinuousOn F (Icc a b ×ˢ Icc (-μ) μ) ∧ InjOn F (Icc a b ×ˢ Icc (-μ) μ) ∧
      (∀ x ∈ Icc a b, F (x, 0) = γ x) ∧
      (∀ y ∈ Icc (-μ) μ, F (a, y) = c ⟨a, σ * y⟩ ∧ (⟨b, y⟩ : ℂ) ∈ c'.source ∧
        F (b, y) = c' ⟨b, y⟩) ∧
      ∀ p ∈ Icc a b ×ˢ Icc (-μ) μ, F p ∈ c.target ∧ (a < p.1 → a < (c.symm (F p)).re) := by
  have hiff : ∀ (d : OpenPartialHomeomorph ℂ X) (s₀ r : ℝ), d.source = ball (s₀ : ℂ) r →
      (∀ s : ℝ, |s - s₀| < r → d s = γ s) → (∀ z ∈ d.source, d z ∈ range γ → z.im = 0) →
      ∀ z ∈ d.source, d z ∈ range γ ↔ z.im = 0 := fun d s₀ r hds hdt hd z hz ↦
    ⟨hd z hz, fun h ↦ ⟨z.re, by
      have hzr : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [h])
      rw [← hdt z.re, hzr]
      rwa [← hzr, hds, mem_ball, Complex.dist_of_im_eq (by simp), Complex.ofReal_re,
        Complex.ofReal_re, Real.dist_eq] at hz⟩⟩
  have hδ : 0 < δ := by linarith [abs_nonneg (a - t)]
  have hbs : (b : ℂ) ∈ c.source := by
    rw [hcs, mem_ball, Complex.dist_of_im_eq (by simp), Complex.ofReal_re, Complex.ofReal_re,
      Real.dist_eq]
    linarith
  have hbs' : (b : ℂ) ∈ c'.source := by
    rw [hcs', mem_ball, Complex.dist_of_im_eq (by simp), Complex.ofReal_re, Complex.ofReal_re,
      Real.dist_eq]
    exact hb'
  set h : ℂ → ℂ := fun z ↦ c.symm (c' z)
  have hbt : c' b = c b := (hct' b hb').trans (hct b (hb.trans (half_lt_self hδ))).symm
  have hhb : h b = b := by simp only [h, hbt, c.left_inv hbs]
  have hD : IsOpen (c'.source ∩ c' ⁻¹' c.target) :=
    c'.continuousOn.isOpen_inter_preimage c'.open_source c.open_target
  have hbD : (b : ℂ) ∈ c'.source ∩ c' ⁻¹' c.target :=
    ⟨hbs', by rw [mem_preimage, hbt]; exact c.map_source hbs⟩
  have hhc : ContinuousOn h (c'.source ∩ c' ⁻¹' c.target) :=
    c.continuousOn_symm.comp (c'.continuousOn.mono inter_subset_left) fun z hz ↦ hz.2
  set θ := min ((b - a) / 2) (δ / 8)
  have hθ : 0 < θ := lt_min (by linarith) (by linarith)
  have hθab : a < b - θ := by linarith [min_le_left ((b - a) / 2) (δ / 8)]
  -- a small ball about `b` in the right chart, its image near `b` in the left one
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1 (hhc.isOpen_inter_preimage hD
    (isOpen_ball : IsOpen (ball (b : ℂ) θ))) b ⟨hbD, by simpa [hhb] using hθ⟩
  obtain ⟨σ, hσ, hside⟩ := exists_side_sign (hiff c t δ hcs hct hc) (hiff c' t' δ' hcs' hct' hc')
    hr fun z hz ↦ (hrsub hz).1
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let mir : ℝ → ℂ → ℂ := fun w z ↦ ⟨z.re, w * z.im⟩
  have hmirc : ∀ w, Continuous (mir w) := fun w ↦ Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun z : ℂ ↦ (z.re, w * z.im)) (by fun_prop)
  have hmm : ∀ w : ℝ, w * w = 1 → ∀ z, mir w (mir w z) = z := fun w hw z ↦ by
    simp [mir, ← mul_assoc, hw]
  -- a half rectangle on each side
  have half : ∀ w : ℝ, w = 1 ∨ w = -1 → ∃ μ, 0 < μ ∧ ∃ f : ℝ × ℝ → ℂ,
      ContinuousOn f (Icc a b ×ˢ Icc 0 μ) ∧ InjOn f (Icc a b ×ˢ Icc 0 μ) ∧
      (∀ x ∈ Icc a b, f (x, 0) = x) ∧
      (∀ y ∈ Icc 0 μ, f (a, y) = ⟨a, σ * w * y⟩ ∧ (⟨b, w * y⟩ : ℂ) ∈ c'.source ∧
        c (f (b, y)) = c' ⟨b, w * y⟩) ∧
      ∀ p ∈ Icc a b ×ˢ Icc 0 μ, f p ∈ c.source ∧ (0 < p.2 → 0 < σ * w * (f p).im) ∧
        (a < p.1 → a < (f p).re) := fun w hw ↦ by
    have hww : w * w = 1 := by rcases hw with rfl | rfl <;> norm_num
    have hv : σ * w * (σ * w) = 1 := by linear_combination w * w * hσσ + hww
    have hzb : ∀ s ∈ Icc (0 : ℝ) (r / 2), (⟨b, w * s⟩ : ℂ) ∈ ball (b : ℂ) r := fun s hs ↦ by
      rw [mem_ball, Complex.dist_of_re_eq (by simp), Real.dist_eq]
      rcases hw with rfl | rfl <;> simp [abs_of_nonneg hs.1] <;> linarith [hs.2]
    let g : ℝ → ℂ := fun s ↦ mir (σ * w) (h ⟨b, w * s⟩)
    have hline : Continuous fun s : ℝ ↦ (⟨b, w * s⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp (f := fun s ↦ (b, w * s)) (by fun_prop)
    have hg : ContinuousOn g (Icc 0 (r / 2)) := (hmirc _).comp_continuousOn
      (hhc.comp hline.continuousOn fun s hs ↦ (hrsub (hzb s hs)).1)
    have hgi : InjOn g (Icc 0 (r / 2)) := fun s hs s' hs' he ↦ by
      have h1 := c.symm.injOn (hrsub (hzb s hs)).1.2 (hrsub (hzb s' hs')).1.2
        ((hmm _ hv _).symm.trans ((congrArg (mir (σ * w)) he).trans (hmm _ hv _)))
      exact mul_left_cancel₀ (left_ne_zero_of_mul (hww ▸ one_ne_zero))
        (congrArg Complex.im (c'.injOn (hrsub (hzb s hs)).1.1 (hrsub (hzb s' hs')).1.1 h1))
    have hg0 : g 0 = b := by
      have : (⟨b, w * 0⟩ : ℂ) = b := Complex.ext (by simp) (by simp)
      simp only [g, mir, this, hhb]
      exact Complex.ext (by simp) (by simp)
    have hgim : ∀ s ∈ Ioc 0 (r / 2), 0 < (g s).im := fun s hs ↦ by
      have hz := hzb s (Ioc_subset_Icc_self hs)
      show 0 < σ * w * (h ⟨b, w * s⟩).im
      rcases hw with rfl | rfl
      · simpa using (hside _ hz (by simpa using hs.1)).1
      · have hz' : (⟨b, s⟩ : ℂ) ∈ ball (b : ℂ) r := by
          rw [mem_ball, Complex.dist_of_re_eq (by simp)] at hz ⊢
          simpa using hz
        have := (hside _ hz' hs.1).2
        rw [show starRingEnd ℂ (⟨b, s⟩ : ℂ) = ⟨b, -1 * s⟩ from Complex.ext (by simp) (by simp)]
          at this
        simpa using this
    have hgb : ∀ s ∈ Icc 0 (r / 2), |(g s).re - b| < θ ∧ (g s).im < θ := fun s hs ↦ by
      have h1 := mem_ball_iff_norm.1 (hrsub (hzb s hs)).2
      have h2 := Complex.abs_re_le_norm (h ⟨b, w * s⟩ - b)
      have h3 := Complex.abs_im_le_norm (h ⟨b, w * s⟩ - b)
      simp at h2 h3
      refine ⟨h2.trans_lt h1, lt_of_le_of_lt (le_abs_self _) ?_⟩
      show |σ * w * (h ⟨b, w * s⟩).im| < θ
      rw [abs_mul]
      rcases hσ with rfl | rfl <;> rcases hw with rfl | rfl <;> simp at * <;> linarith
    obtain ⟨μ, hμ, hμr, f, hfc, hfi, hf0, hfs, hfb⟩ :=
      exists_halfRectangle hθ hθab (half_pos hr) hg hgi hg0 hgim hgb
    refine ⟨μ, hμ, mir (σ * w) ∘ f, (hmirc _).comp_continuousOn hfc,
      fun p hp p' hp' he ↦ hfi hp hp'
        ((hmm _ hv _).symm.trans ((congrArg (mir (σ * w)) he).trans (hmm _ hv _))),
      fun x hx ↦ ?_, fun y hy ↦ ?_, fun p hp ↦ ?_⟩
    · rw [Function.comp_apply, hf0 x hx]
      simp only [mir]
      exact Complex.ext (by simp) (by simp)
    · have hy' : y ∈ Icc 0 (r / 2) := ⟨hy.1, hy.2.trans hμr⟩
      refine ⟨?_, (hrsub (hzb y hy')).1.1, ?_⟩
      · rw [Function.comp_apply, (hfs y hy).1]
      · rw [Function.comp_apply, (hfs y hy).2, hmm _ hv]
        exact c.right_inv (hrsub (hzb y hy')).1.2
    · obtain ⟨h1, h2, h3, h4⟩ := hfb p hp
      refine ⟨?_, fun hy ↦ ?_, h4⟩
      · rw [hcs, mem_ball, dist_eq_norm]
        refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
        have e1 : |(f p).re - t| < δ / 2 + δ / 8 := by
          rw [abs_lt] at ha hb ⊢
          have := min_le_right ((b - a) / 2) (δ / 8)
          constructor <;> linarith [h1.1, h1.2, show θ ≤ δ / 8 from this]
        have e2 : |σ * w * (f p).im| ≤ δ / 8 := by
          rw [abs_mul, show |σ * w| = 1 by rcases hσ with rfl | rfl <;> rcases hw with rfl | rfl <;>
            norm_num, one_mul, abs_of_nonneg h2.1]
          exact h2.2.trans (min_le_right _ _)
        simp only [mir, Function.comp_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
          Complex.ofReal_im, sub_zero]
        linarith
      · show 0 < σ * w * (σ * w * (f p).im)
        rw [← mul_assoc, hv, one_mul]
        exact h3 hy
  obtain ⟨μ₁, hμ₁, f₁, hc₁, hi₁, h0₁, hs₁, hb₁⟩ := half 1 (.inl rfl)
  obtain ⟨μ₂, hμ₂, f₂, hc₂, hi₂, h0₂, hs₂, hb₂⟩ := half (-1) (.inr rfl)
  set μ := min μ₁ μ₂
  let f : ℝ × ℝ → ℂ := fun p ↦ if 0 ≤ p.2 then f₁ p else f₂ (p.1, -p.2)
  have hup : ∀ p ∈ Icc a b ×ˢ Icc (-μ) μ, 0 ≤ p.2 → p ∈ Icc a b ×ˢ Icc 0 μ₁ := fun p hp h0 ↦
    ⟨hp.1, h0, hp.2.2.trans (min_le_left _ _)⟩
  have hdown : ∀ p ∈ Icc a b ×ˢ Icc (-μ) μ, p.2 ≤ 0 →
      ((p.1, -p.2) : ℝ × ℝ) ∈ Icc a b ×ˢ Icc 0 μ₂ := fun p hp h0 ↦
    ⟨hp.1, neg_nonneg.2 h0, (by linarith [hp.2.1] : -p.2 ≤ μ).trans (min_le_right _ _)⟩
  have hfsrc : ∀ p ∈ Icc a b ×ˢ Icc (-μ) μ, f p ∈ c.source ∧ (a < p.1 → a < (f p).re) ∧
      (0 < p.2 → 0 < σ * (f p).im) ∧ (p.2 < 0 → σ * (f p).im < 0) := fun p hp ↦ by
    by_cases h : 0 ≤ p.2
    · obtain ⟨e1, e2, e3⟩ := hb₁ p (hup p hp h)
      simp only [f, h, if_true]
      exact ⟨e1, e3, fun h' ↦ by simpa using e2 h', fun h' ↦ absurd h' h.not_gt⟩
    · obtain ⟨e1, e2, e3⟩ := hb₂ (p.1, -p.2) (hdown p hp (not_le.1 h).le)
      simp only [f, h, if_false]
      exact ⟨e1, e3, fun h' ↦ absurd h'.le h, fun h' ↦ by simpa using e2 (neg_pos.2 h')⟩
  have hfc : ContinuousOn f (Icc a b ×ˢ Icc (-μ) μ) := by
    refine ContinuousOn.if (fun p hp ↦ ?_) (hc₁.mono fun p hp ↦ ?_)
      ((hc₂.comp (Continuous.continuousOn (by fun_prop)) fun p hp ↦ ?_))
    · obtain ⟨hp, hf⟩ := hp
      have h0 : p.2 = 0 := (frontier_le_subset_eq (continuous_const (y := (0 : ℝ))) continuous_snd
        hf).symm
      rw [show p = (p.1, 0) from Prod.ext rfl h0]
      simp [h0₁ _ hp.1, h0₂ _ hp.1]
    · rw [(isClosed_le continuous_const continuous_snd).closure_eq] at hp
      exact hup p hp.1 hp.2
    · refine hdown p hp.1 (le_on_closure (s := {a : ℝ × ℝ | ¬ 0 ≤ a.2}) (g := fun _ ↦ (0 : ℝ))
        (fun x hx ↦ (not_le.1 hx).le) continuous_snd.continuousOn continuousOn_const hp.2)
  have hfi : InjOn f (Icc a b ×ˢ Icc (-μ) μ) := fun p hp p' hp' he ↦ by
    obtain ⟨-, -, hu, hd⟩ := hfsrc p hp
    obtain ⟨-, -, hu', hd'⟩ := hfsrc p' hp'
    have him : σ * (f p).im = σ * (f p').im := by rw [he]
    by_cases h : 0 ≤ p.2 <;> by_cases h' : 0 ≤ p'.2 <;>
      simp only [f, h, h', if_true, if_false] at he
    · exact hi₁ (hup p hp h) (hup p' hp' h') he
    · rcases h.eq_or_lt with h0 | h0
      · rw [show p = (p.1, 0) from Prod.ext rfl h0.symm, h0₁ _ hp.1] at he
        have := hd' (not_le.1 h')
        simp [f, h', ← he] at this
      · linarith [hu h0, hd' (not_le.1 h')]
    · rcases h'.eq_or_lt with h0 | h0
      · rw [show p' = (p'.1, 0) from Prod.ext rfl h0.symm, h0₁ _ hp'.1] at he
        have := hd (not_le.1 h)
        simp [f, h, he] at this
      · linarith [hu' h0, hd (not_le.1 h)]
    · have := hi₂ (hdown p hp (not_le.1 h).le) (hdown p' hp' (not_le.1 h').le) he
      exact Prod.ext (congrArg Prod.fst this :)
        (neg_injective (congrArg Prod.snd this :))
  refine ⟨σ, hσ, μ, lt_min hμ₁ hμ₂, c ∘ f, c.continuousOn.comp hfc fun p hp ↦ (hfsrc p hp).1,
    fun p hp p' hp' he ↦ hfi hp hp' (c.injOn (hfsrc p hp).1 (hfsrc p' hp').1 he),
    fun x hx ↦ ?_, fun y hy ↦ ?_, fun p hp ↦ ⟨c.map_source (hfsrc p hp).1, fun h ↦ ?_⟩⟩
  · simp only [Function.comp_apply, f, le_refl, if_true, h0₁ x hx]
    refine hct x ?_
    rw [abs_lt] at ha hb ⊢
    constructor <;> linarith [hx.1, hx.2]
  · by_cases h : 0 ≤ y
    · obtain ⟨e1, e2, e3⟩ := hs₁ y ⟨h, hy.2.trans (min_le_left _ _)⟩
      simp only [mul_one, one_mul] at e1 e2 e3
      simp only [Function.comp_apply, f, h, if_true, e1, e3]
      exact ⟨trivial, e2, trivial⟩
    · obtain ⟨e1, e2, e3⟩ := hs₂ (-y) ⟨by linarith, (by linarith [hy.1] : -y ≤ μ).trans
        (min_le_right _ _)⟩
      simp only [mul_neg, mul_one, neg_mul, one_mul, neg_neg] at e1 e2 e3
      simp only [Function.comp_apply, f, h, if_false, e1, e3]
      exact ⟨trivial, e2, trivial⟩
  · rw [Function.comp_apply, c.left_inv (hfsrc p hp).1]
    exact (hfsrc p hp).2.1 h

end Canon
