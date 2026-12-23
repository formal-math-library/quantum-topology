/-
A transverse crosscut of the square.
-/
import Canon.Lemmas.MarkedSurface.GeneralPosition.TransverseArc

/-!
# A crosscut of the square which is transverse to a closed set

Let `A` be a closed subset of the plane which misses the two corners `-1` and `1` of the square
`|re z| + |im z| ≤ 1`.  If any two points of the open square off `A` are joined, inside the open
square, by an arc which meets `A` only in transverse crossings, then there is such an arc from
`-1` to `1` through the open square: an arc from a point near `-1` to a point near `1` is cut at
its last point in a small disc around `-1` and at its next point in a small disc around `1`, and
the two straight segments to the corners are added.

* `MarkedSurface.exists_transverse_crosscut_of`: the crosscut, the arcs between two points of the
  open square being a hypothesis.
* `MarkedSurface.exists_transverse_crosscut`: the crosscut for a closed set which in the open
  square is locally a line or two crossing lines.
-/

open Set Topology Metric

namespace MarkedSurface

/-- The open square `|re z| + |im z| < 1` is convex. -/
theorem convex_setOf_abs_re_add_abs_im_lt_one : Convex ℝ {z : ℂ | |z.re| + |z.im| < 1} := by
  intro x hx y hy a b ha hb hab
  change |x.re| + |x.im| < 1 at hx
  change |y.re| + |y.im| < 1 at hy
  change |(a • x + b • y).re| + |(a • x + b • y).im| < 1
  have h1 : |(a • x + b • y).re| ≤ a * |x.re| + b * |y.re| := by
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    calc |a * x.re + b * y.re| ≤ |a * x.re| + |b * y.re| := abs_add_le _ _
      _ = a * |x.re| + b * |y.re| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have h2 : |(a • x + b • y).im| ≤ a * |x.im| + b * |y.im| := by
    simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
    calc |a * x.im + b * y.im| ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
      _ = a * |x.im| + b * |y.im| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  rcases eq_or_lt_of_le ha with ha0 | ha0
  · subst ha0
    have hb1 : b = 1 := by linarith
    subst hb1
    linarith
  · nlinarith [mul_pos ha0 (sub_pos.2 hx), mul_nonneg hb (sub_nonneg.2 hy.le)]

/-- A segment from a corner `c` of the square `|re z| + |im z| ≤ 1` to a point of the open
square lies in the open square, except for the corner. -/
theorem segment_subset_setOf_abs_re_add_abs_im_lt_one {c p : ℂ} (hc : |c.re| + |c.im| ≤ 1)
    (hp : |p.re| + |p.im| < 1) : segment ℝ c p ⊆ {z | |z.re| + |z.im| < 1} ∪ {c} := by
  rintro z ⟨a, b, ha, hb, hab, rfl⟩
  rcases eq_or_lt_of_le hb with hb0 | hb0
  · right
    have ha1 : a = 1 := by linarith
    rw [mem_singleton_iff, ← hb0, ha1, one_smul, zero_smul, add_zero]
  · left
    change |(a • c + b • p).re| + |(a • c + b • p).im| < 1
    have h1 : |(a • c + b • p).re| ≤ a * |c.re| + b * |p.re| := by
      simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
      calc |a * c.re + b * p.re| ≤ |a * c.re| + |b * p.re| := abs_add_le _ _
        _ = a * |c.re| + b * |p.re| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have h2 : |(a • c + b • p).im| ≤ a * |c.im| + b * |p.im| := by
      simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
      calc |a * c.im + b * p.im| ≤ |a * c.im| + |b * p.im| := abs_add_le _ _
        _ = a * |c.im| + b * |p.im| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    nlinarith [mul_nonneg ha (sub_nonneg.2 hc), mul_pos hb0 (sub_pos.2 hp)]

/-- Let `A` be a closed subset of the plane which misses the corners `-1` and `1` of the square
`|re z| + |im z| ≤ 1`, and suppose that any two different points of the open square off `A` are
the end points of an arc in the open square which meets `A` only in transverse crossings.  Then
there is an arc from `-1` to `1` through the open square which meets `A` only in transverse
crossings: at each common point, in one chart the arc is the real axis and `A` the imaginary
one. -/
theorem exists_transverse_crosscut_of {A : Set ℂ} (hA : IsClosed A) (h1 : (1 : ℂ) ∉ A)
    (h2 : (-1 : ℂ) ∉ A)
    (harc : ∀ a b : ℂ, a ∈ {z : ℂ | |z.re| + |z.im| < 1} \ A →
      b ∈ {z : ℂ | |z.re| + |z.im| < 1} \ A → a ≠ b →
      ∃ Γ : Set ℂ, Jordan.IsArc Γ a b ∧ Γ ⊆ {z | |z.re| + |z.im| < 1} ∧
        ∀ z ∈ Γ ∩ A, ∃ e : OpenPartialHomeomorph ℂ ℂ, z ∈ e.source ∧ e z = 0 ∧
          e '' (Γ ∩ e.source) = {w | w.im = 0} ∩ e.target ∧
          e '' (A ∩ e.source) = {w | w.re = 0} ∩ e.target) :
    ∃ Γ : Set ℂ, Jordan.IsArc Γ (-1) 1 ∧ Γ ⊆ {z | |z.re| + |z.im| < 1} ∪ {-1, 1} ∧
      ∀ z ∈ Γ ∩ A, ∃ e : OpenPartialHomeomorph ℂ ℂ, z ∈ e.source ∧ e z = 0 ∧
        e '' (Γ ∩ e.source) = {w | w.im = 0} ∩ e.target ∧
        e '' (A ∩ e.source) = {w | w.re = 0} ∩ e.target := by
  -- two small closed discs around the corners off `A`
  obtain ⟨ε, hε, hε1, hD₁, hD₂⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      Disjoint (closedBall (-1 : ℂ) ε) A ∧ Disjoint (closedBall (1 : ℂ) ε) A := by
    obtain ⟨ε₁, hε₁, h₁⟩ := Metric.isOpen_iff.1 hA.isOpen_compl 1 h1
    obtain ⟨ε₂, hε₂, h₂⟩ := Metric.isOpen_iff.1 hA.isOpen_compl (-1) h2
    refine ⟨min (min ε₁ ε₂) 1 / 2, by positivity, ?_, ?_, ?_⟩
    · have := min_le_right (min ε₁ ε₂) 1
      linarith
    · refine Set.disjoint_left.2 fun z hz hzA => h₂ (mem_ball.2 ?_) hzA
      have h3 := mem_closedBall.1 hz
      have h4 := (min_le_left (min ε₁ ε₂) 1).trans (min_le_right ε₁ ε₂)
      have h5 : 0 < min (min ε₁ ε₂) 1 := by positivity
      linarith
    · refine Set.disjoint_left.2 fun z hz hzA => h₁ (mem_ball.2 ?_) hzA
      have h3 := mem_closedBall.1 hz
      have h4 := (min_le_left (min ε₁ ε₂) 1).trans (min_le_left ε₁ ε₂)
      have h5 : 0 < min (min ε₁ ε₂) 1 := by positivity
      linarith
  have hdisj : Disjoint (closedBall (-1 : ℂ) ε) (closedBall (1 : ℂ) ε) := by
    refine Set.disjoint_left.2 fun z hz hz' => ?_
    have h3 := mem_closedBall.1 hz
    have h4 := mem_closedBall.1 hz'
    have h5 : dist (-1 : ℂ) 1 ≤ dist z (-1) + dist z 1 := dist_triangle_left _ _ _
    have h6 : dist (-1 : ℂ) 1 = 2 := by
      rw [Complex.dist_eq]
      norm_num
    linarith
  -- the two base points and an arc between them
  have ha : ((-1 + ε / 2 : ℝ) : ℂ) ∈ closedBall (-1 : ℂ) ε := by
    rw [mem_closedBall, Complex.dist_eq]
    have h : ((-1 + ε / 2 : ℝ) : ℂ) - (-1) = ((ε / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hb : ((1 - ε / 2 : ℝ) : ℂ) ∈ closedBall (1 : ℂ) ε := by
    rw [mem_closedBall, Complex.dist_eq]
    have h : ((1 - ε / 2 : ℝ) : ℂ) - 1 = ((-(ε / 2) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    linarith
  have haQ : ((-1 + ε / 2 : ℝ) : ℂ) ∈ {z : ℂ | |z.re| + |z.im| < 1} := by
    show |((-1 + ε / 2 : ℝ) : ℂ).re| + |((-1 + ε / 2 : ℝ) : ℂ).im| < 1
    rw [Complex.ofReal_re, Complex.ofReal_im, abs_zero, add_zero, abs_lt]
    constructor <;> linarith
  have hbQ : ((1 - ε / 2 : ℝ) : ℂ) ∈ {z : ℂ | |z.re| + |z.im| < 1} := by
    show |((1 - ε / 2 : ℝ) : ℂ).re| + |((1 - ε / 2 : ℝ) : ℂ).im| < 1
    rw [Complex.ofReal_re, Complex.ofReal_im, abs_zero, add_zero, abs_lt]
    constructor <;> linarith
  have hab : ((-1 + ε / 2 : ℝ) : ℂ) ≠ ((1 - ε / 2 : ℝ) : ℂ) := fun h => by
    have := Complex.ofReal_injective h
    linarith
  obtain ⟨Γ₀, ⟨γ, hγ, hinj, rfl, hγ0, hγ1⟩, hΓQ, hΓA⟩ :=
    harc _ _ ⟨haQ, fun h => Set.disjoint_left.1 hD₁ ha h⟩
      ⟨hbQ, fun h => Set.disjoint_left.1 hD₂ hb h⟩ hab
  -- the last parameter in the first disc
  have hS₁ : IsClosed (Icc (0 : ℝ) 1 ∩ γ ⁻¹' closedBall (-1 : ℂ) ε) :=
    hγ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closedBall
  have hS₁ne : (Icc (0 : ℝ) 1 ∩ γ ⁻¹' closedBall (-1 : ℂ) ε).Nonempty :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [mem_preimage, hγ0]; exact ha⟩
  have hS₁b : BddAbove (Icc (0 : ℝ) 1 ∩ γ ⁻¹' closedBall (-1 : ℂ) ε) := ⟨1, fun t ht => ht.1.2⟩
  have ht₁ := hS₁.csSup_mem hS₁ne hS₁b
  set t₁ := sSup (Icc (0 : ℝ) 1 ∩ γ ⁻¹' closedBall (-1 : ℂ) ε) with ht₁def
  have ht₁1 : t₁ < 1 := by
    refine lt_of_le_of_ne ht₁.1.2 fun h => ?_
    have h3 : γ 1 ∈ closedBall (-1 : ℂ) ε := h ▸ ht₁.2
    rw [hγ1] at h3
    exact Set.disjoint_left.1 hdisj h3 hb
  -- the next parameter in the second disc
  have hsub : Icc t₁ 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ht₁.1.1 le_rfl
  have hS₂ : IsClosed (Icc t₁ 1 ∩ γ ⁻¹' closedBall (1 : ℂ) ε) :=
    (hγ.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_closedBall
  have hS₂ne : (Icc t₁ 1 ∩ γ ⁻¹' closedBall (1 : ℂ) ε).Nonempty :=
    ⟨1, ⟨ht₁1.le, le_rfl⟩, by rw [mem_preimage, hγ1]; exact hb⟩
  have hS₂b : BddBelow (Icc t₁ 1 ∩ γ ⁻¹' closedBall (1 : ℂ) ε) := ⟨t₁, fun t ht => ht.1.1⟩
  have ht₂ := hS₂.csInf_mem hS₂ne hS₂b
  set t₂ := sInf (Icc t₁ 1 ∩ γ ⁻¹' closedBall (1 : ℂ) ε) with ht₂def
  have ht₁₂ : t₁ < t₂ := by
    refine lt_of_le_of_ne ht₂.1.1 fun h => ?_
    have h3 : γ t₁ ∈ closedBall (1 : ℂ) ε := h ▸ ht₂.2
    exact Set.disjoint_left.1 hdisj ht₁.2 h3
  have hsub' : Icc t₁ t₂ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ht₁.1.1 ht₂.1.2
  -- the middle arc meets the two discs in its end points only
  have hmid₁ : ∀ t ∈ Icc t₁ t₂, γ t ∈ closedBall (-1 : ℂ) ε → t = t₁ := fun t ht h =>
    le_antisymm (le_csSup hS₁b ⟨hsub' ht, h⟩) ht.1
  have hmid₂ : ∀ t ∈ Icc t₁ t₂, γ t ∈ closedBall (1 : ℂ) ε → t = t₂ := fun t ht h =>
    le_antisymm ht.2 (csInf_le hS₂b ⟨⟨ht.1, (hsub' ht).2⟩, h⟩)
  have hpQ : γ t₁ ∈ {z : ℂ | |z.re| + |z.im| < 1} := hΓQ (mem_image_of_mem γ ht₁.1)
  have hqQ : γ t₂ ∈ {z : ℂ | |z.re| + |z.im| < 1} :=
    hΓQ (mem_image_of_mem γ (hsub' ⟨ht₁₂.le, le_rfl⟩))
  have hp1 : (-1 : ℂ) ≠ γ t₁ := fun h => by
    have h3 : |(-1 : ℂ).re| + |(-1 : ℂ).im| < 1 := h ▸ hpQ
    norm_num at h3
  have hq1 : γ t₂ ≠ (1 : ℂ) := fun h => by
    have h3 : |(1 : ℂ).re| + |(1 : ℂ).im| < 1 := h ▸ hqQ
    norm_num at h3
  have hmid : Jordan.IsArc (γ '' Icc t₁ t₂) (γ t₁) (γ t₂) :=
    Jordan.IsArc.of_Icc ht₁₂ (hγ.mono hsub') (hinj.mono hsub')
  -- the two segments
  have hseg₁ : segment ℝ (-1 : ℂ) (γ t₁) ⊆ closedBall (-1 : ℂ) ε :=
    (convex_closedBall _ _).segment_subset (mem_closedBall_self hε.le) ht₁.2
  have hseg₂ : segment ℝ (γ t₂) (1 : ℂ) ⊆ closedBall (1 : ℂ) ε :=
    (convex_closedBall _ _).segment_subset ht₂.2 (mem_closedBall_self hε.le)
  have hint₁ : segment ℝ (-1 : ℂ) (γ t₁) ∩ γ '' Icc t₁ t₂ = {γ t₁} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2
      ⟨right_mem_segment ℝ _ _, mem_image_of_mem γ ⟨le_rfl, ht₁₂.le⟩⟩)
    rintro _ ⟨hz, t, ht, rfl⟩
    rw [mem_singleton_iff, hmid₁ t ht (hseg₁ hz)]
  have hint₂ : (segment ℝ (-1 : ℂ) (γ t₁) ∪ γ '' Icc t₁ t₂) ∩ segment ℝ (γ t₂) (1 : ℂ) =
      {γ t₂} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2
      ⟨Or.inr (mem_image_of_mem γ ⟨ht₁₂.le, le_rfl⟩), left_mem_segment ℝ _ _⟩)
    rintro z ⟨hz | ⟨t, ht, rfl⟩, hz'⟩
    · exact absurd (hseg₂ hz') (Set.disjoint_left.1 hdisj (hseg₁ hz))
    · rw [mem_singleton_iff, hmid₂ t ht (hseg₂ hz')]
  refine ⟨segment ℝ (-1 : ℂ) (γ t₁) ∪ γ '' Icc t₁ t₂ ∪ segment ℝ (γ t₂) (1 : ℂ),
    ((Jordan.isArc_segment hp1).union hmid hint₁).union (Jordan.isArc_segment hq1) hint₂, ?_, ?_⟩
  · rintro z ((hz | ⟨t, ht, rfl⟩) | hz)
    · rcases segment_subset_setOf_abs_re_add_abs_im_lt_one (by norm_num) hpQ hz with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inl (hΓQ (mem_image_of_mem γ (hsub' ht)))
    · rw [segment_symm] at hz
      rcases segment_subset_setOf_abs_re_add_abs_im_lt_one (by norm_num) hqQ hz with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  · -- a common point with `A` lies on the middle arc, off the two discs
    rintro z ⟨hzΓ, hzA⟩
    have hz₁ : z ∉ closedBall (-1 : ℂ) ε := fun h => Set.disjoint_left.1 hD₁ h hzA
    have hz₂ : z ∉ closedBall (1 : ℂ) ε := fun h => Set.disjoint_left.1 hD₂ h hzA
    obtain ⟨t, ht, rfl⟩ : z ∈ γ '' Icc t₁ t₂ := by
      rcases hzΓ with (hz | hz) | hz
      · exact absurd (hseg₁ hz) hz₁
      · exact hz
      · exact absurd (hseg₂ hz) hz₂
    obtain ⟨e, hze, hz0, hΓe, hAe⟩ := hΓA _ ⟨mem_image_of_mem γ (hsub' ht), hzA⟩
    -- near the point the new arc and the old one agree
    have hKc : IsCompact (γ '' (Icc 0 t₁ ∪ Icc t₂ 1)) :=
      (isCompact_Icc.union isCompact_Icc).image_of_continuousOn (hγ.mono (union_subset
        (Icc_subset_Icc le_rfl ht₁.1.2) (Icc_subset_Icc (hsub' ⟨ht₁₂.le, le_rfl⟩).1 le_rfl)))
    have hO : IsOpen ((closedBall (-1 : ℂ) ε)ᶜ ∩ (closedBall (1 : ℂ) ε)ᶜ ∩
        (γ '' (Icc 0 t₁ ∪ Icc t₂ 1))ᶜ) :=
      (isClosed_closedBall.isOpen_compl.inter isClosed_closedBall.isOpen_compl).inter
        hKc.isClosed.isOpen_compl
    have htne₁ : t ≠ t₁ := fun h => hz₁ (h ▸ ht₁.2)
    have htne₂ : t ≠ t₂ := fun h => hz₂ (h ▸ ht₂.2)
    have hzO : γ t ∈ (closedBall (-1 : ℂ) ε)ᶜ ∩ (closedBall (1 : ℂ) ε)ᶜ ∩
        (γ '' (Icc 0 t₁ ∪ Icc t₂ 1))ᶜ := by
      refine ⟨⟨hz₁, hz₂⟩, ?_⟩
      rintro ⟨s, hs, hst⟩
      have hs01 : s ∈ Icc (0 : ℝ) 1 := by
        rcases hs with hs | hs
        · exact ⟨hs.1, hs.2.trans ht₁.1.2⟩
        · exact ⟨(hsub' ⟨ht₁₂.le, le_rfl⟩).1.trans hs.1, hs.2⟩
      have hst' : s = t := hinj hs01 (hsub' ht) hst
      rcases hs with hs | hs
      · exact htne₁ (le_antisymm (hst' ▸ hs.2) ht.1)
      · exact htne₂ (le_antisymm ht.2 (hst' ▸ hs.1))
    rw [image_inter_source_eq_iff] at hΓe hAe
    refine ⟨e.restrOpen _ hO, ⟨hze, hzO⟩, hz0, ?_, ?_⟩
    · rw [image_inter_source_eq_iff]
      rintro x ⟨hxe, ⟨hx₁, hx₂⟩, hx₃⟩
      refine Iff.trans ⟨?_, ?_⟩ (hΓe x hxe)
      · rintro ((hx | ⟨s, hs, rfl⟩) | hx)
        · exact absurd (hseg₁ hx) hx₁
        · exact mem_image_of_mem γ (hsub' hs)
        · exact absurd (hseg₂ hx) hx₂
      · rintro ⟨s, hs, rfl⟩
        refine Or.inl (Or.inr (mem_image_of_mem γ ⟨?_, ?_⟩))
        · by_contra h
          exact hx₃ (mem_image_of_mem γ (Or.inl ⟨hs.1, (not_le.1 h).le⟩))
        · by_contra h
          exact hx₃ (mem_image_of_mem γ (Or.inr ⟨(not_le.1 h).le, hs.2⟩))
    · rw [image_inter_source_eq_iff]
      exact fun x hx => hAe x hx.1

/-- Let `A` be a closed subset of the plane which inside the open square `|re z| + |im z| < 1` is
locally a line or two crossing lines, and which misses the two corners `-1` and `1`.  Then there
is an arc from `-1` to `1` through the open square which meets `A` only in transverse crossings:
at each common point, in one chart the arc is the real axis and `A` the imaginary one. -/
theorem exists_transverse_crosscut {A : Set ℂ} (hA : IsClosed A)
    (hloc : ∀ z ∈ A, |z.re| + |z.im| < 1 → PlanarAt A z {w | w.im = 0} ∨ PlanarAt A z cross)
    (h1 : (1 : ℂ) ∉ A) (h2 : (-1 : ℂ) ∉ A) :
    ∃ Γ : Set ℂ, Jordan.IsArc Γ (-1) 1 ∧ Γ ⊆ {z | |z.re| + |z.im| < 1} ∪ {-1, 1} ∧
      ∀ z ∈ Γ ∩ A, ∃ e : OpenPartialHomeomorph ℂ ℂ, z ∈ e.source ∧ e z = 0 ∧
        e '' (Γ ∩ e.source) = {w | w.im = 0} ∩ e.target ∧
        e '' (A ∩ e.source) = {w | w.re = 0} ∩ e.target :=
  exists_transverse_crosscut_of hA h1 h2 fun _ _ ha hb hab =>
    exists_isArc_transverse
      (isOpen_lt ((continuous_abs.comp Complex.continuous_re).add
        (continuous_abs.comp Complex.continuous_im)) continuous_const)
      ⟨⟨0, by simp⟩, convex_setOf_abs_re_add_abs_im_lt_one.isPreconnected⟩ hA
      (fun z hz => hloc z hz.1 hz.2) ha hb hab

end MarkedSurface
