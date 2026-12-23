import Canon.Lemmas.MarkedSurface.Parallel.Bridge
import Canon.Lemmas.MarkedSurface.Parallel.BridgeChart
import Canon.Lemmas.MarkedSurface.Parallel.OpenImage

/-!
# The strip along a path with an admissible family of charts

An injective path on a surface which runs along a set `K` that an admissible family of charts
carries to the real axis has a strip round it: a continuous injective map `σ` of the rectangle
`[a, b] × [-1, 1]` with `σ (t, 0) = γ t`, standard in two given charts of the family near the
two ends of the path, inside a given neighbourhood of the middle of the path, and with open
image of the open rectangle.

The strip is a chain.  A Lebesgue number of the cover of the path by the domains of the charts
cuts `[a, b]` into short steps.  Over the first piece the strip is the standard rectangle
`(t, y) ↦ e.symm (e (γ t) + κ y i)` in the first chart.  At each step the strip built so far,
which ends with a standard rectangle in a chart `f`, is thinned, and extended by a standard
rectangle in the next chart `g` a little further along the path, the gap between the two being
filled by a bridge in the chart `g` (`MarkedSurface.exists_bridge_of_chart_of_exists_bridge`).
The bridge needs the two rectangles to be strips in the chart `g` with the same side up: this is
where the family is used, a thin standard rectangle of `f` has its upper half above the real
axis of `g`, because that half is connected, misses `K`, and is on the upper side of `g` near
the path.

## Main result

* `MarkedSurface.exists_strip_of_isAdmissible`: the strip along a path with an admissible family
  of charts.
-/

open Set Topology

noncomputable section

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- The map `σ` is over `[p, q]` the standard rectangle of height `κ` in the chart `f` along the
path `γ`. -/
private def IsBeadOn (f : OpenPartialHomeomorph S ℂ) (γ : ℝ → S) (κ : ℝ) (σ : ℝ × ℝ → S)
    (p q : ℝ) : Prop :=
  ∀ t ∈ Icc p q, ∀ y ∈ Icc (-1 : ℝ) 1,
    f (γ t) + ((κ * y : ℝ) : ℂ) * Complex.I ∈ f.target ∧
      σ (t, y) = f.symm (f (γ t) + ((κ * y : ℝ) : ℂ) * Complex.I)

/-- Thin rectangles along a piece of the path in a chart stay in the chart and in a given open
set round the piece. -/
private theorem exists_forall_symm_mem {f : OpenPartialHomeomorph S ℂ} {γ : ℝ → S} {p q : ℝ}
    (hγ : ContinuousOn γ (Icc p q)) (hf : γ '' Icc p q ⊆ f.source) {V : Set S} (hV : IsOpen V)
    (hγV : γ '' Icc p q ⊆ V) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ t ∈ Icc p q, ∀ s : ℝ, |s| ≤ κ₀ →
      f (γ t) + (s : ℂ) * Complex.I ∈ f.target ∧
        f.symm (f (γ t) + (s : ℂ) * Complex.I) ∈ V := by
  have hc : IsCompact (f '' (γ '' Icc p q)) := by
    rw [← image_comp]
    exact isCompact_Icc.image_of_continuousOn
      (f.continuousOn.comp hγ fun t ht => hf (mem_image_of_mem γ ht))
  have ho : IsOpen (f.target ∩ f.symm ⁻¹' V) := f.isOpen_inter_preimage_symm hV
  have hsub : f '' (γ '' Icc p q) ⊆ f.target ∩ f.symm ⁻¹' V := by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    have h1 := hf (mem_image_of_mem γ ht)
    refine ⟨f.map_source h1, ?_⟩
    rw [mem_preimage, f.left_inv h1]
    exact hγV (mem_image_of_mem γ ht)
  obtain ⟨δ, hδ, hδs⟩ := hc.exists_cthickening_subset_open ho hsub
  refine ⟨δ, hδ, fun t ht s hs => hδs ?_⟩
  refine Metric.mem_cthickening_of_dist_le _ (f (γ t)) δ _
    (mem_image_of_mem f (mem_image_of_mem γ ht)) ?_
  rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
  exact hs

namespace IsBeadOn

variable {f : OpenPartialHomeomorph S ℂ} {γ : ℝ → S} {κ : ℝ} {σ : ℝ × ℝ → S} {p q : ℝ}

private theorem mono (h : IsBeadOn f γ κ σ p q) {p' q' : ℝ} (hp : p ≤ p') (hq : q' ≤ q) :
    IsBeadOn f γ κ σ p' q' :=
  fun t ht y hy => h t ⟨hp.trans ht.1, ht.2.trans hq⟩ y hy

private theorem mem_source (h : IsBeadOn f γ κ σ p q) {t y : ℝ} (ht : t ∈ Icc p q)
    (hy : y ∈ Icc (-1 : ℝ) 1) : σ (t, y) ∈ f.source := by
  rw [(h t ht y hy).2]
  exact f.map_target (h t ht y hy).1

private theorem apply_eq (h : IsBeadOn f γ κ σ p q) {t y : ℝ} (ht : t ∈ Icc p q)
    (hy : y ∈ Icc (-1 : ℝ) 1) :
    f (σ (t, y)) = f (γ t) + ((κ * y : ℝ) : ℂ) * Complex.I := by
  rw [(h t ht y hy).2]
  exact f.right_inv (h t ht y hy).1

private theorem axis (h : IsBeadOn f γ κ σ p q) (hf : γ '' Icc p q ⊆ f.source) {t : ℝ}
    (ht : t ∈ Icc p q) : σ (t, 0) = γ t := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [(h t ht 0 h0).2]
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, add_zero]
  exact f.left_inv (hf (mem_image_of_mem γ ht))

private theorem im_apply (h : IsBeadOn f γ κ σ p q) (hfl : ∀ t ∈ Icc p q, (f (γ t)).im = 0)
    {t y : ℝ} (ht : t ∈ Icc p q) (hy : y ∈ Icc (-1 : ℝ) 1) : (f (σ (t, y))).im = κ * y := by
  rw [h.apply_eq ht hy]
  simp [hfl t ht]

private theorem continuousOn (h : IsBeadOn f γ κ σ p q) (hγ : ContinuousOn γ (Icc p q))
    (hf : γ '' Icc p q ⊆ f.source) : ContinuousOn σ (Icc p q ×ˢ Icc (-1) 1) := by
  have h1 : ContinuousOn (fun x : ℝ × ℝ => f (γ x.1) + ((κ * x.2 : ℝ) : ℂ) * Complex.I)
      (Icc p q ×ˢ Icc (-1) 1) := by
    have h2 : ContinuousOn (fun x : ℝ × ℝ => f (γ x.1)) (Icc p q ×ˢ Icc (-1) 1) :=
      (f.continuousOn.comp hγ fun t ht => hf (mem_image_of_mem γ ht)).comp
        continuous_fst.continuousOn fun x hx => hx.1
    exact h2.add (Continuous.continuousOn (by fun_prop))
  have h3 : ContinuousOn
      (fun x : ℝ × ℝ => f.symm (f (γ x.1) + ((κ * x.2 : ℝ) : ℂ) * Complex.I))
      (Icc p q ×ˢ Icc (-1) 1) :=
    f.continuousOn_symm.comp h1 fun x hx => (h x.1 hx.1 x.2 hx.2).1
  exact h3.congr fun x hx => (h x.1 hx.1 x.2 hx.2).2

private theorem injOn (h : IsBeadOn f γ κ σ p q) (hκ : κ ≠ 0) (hf : γ '' Icc p q ⊆ f.source)
    (hfl : ∀ t ∈ Icc p q, (f (γ t)).im = 0) (hinj : InjOn γ (Icc p q)) :
    InjOn σ (Icc p q ×ˢ Icc (-1) 1) := by
  rintro ⟨t, y⟩ hx ⟨t', y'⟩ hx' heq
  have ht : t ∈ Icc p q := hx.1
  have hy : y ∈ Icc (-1 : ℝ) 1 := hx.2
  have ht' : t' ∈ Icc p q := hx'.1
  have hy' : y' ∈ Icc (-1 : ℝ) 1 := hx'.2
  have h1 : f (σ (t, y)) = f (σ (t', y')) := by rw [heq]
  rw [h.apply_eq ht hy, h.apply_eq ht' hy'] at h1
  have h2 := congrArg Complex.im h1
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
    Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, hfl t ht, hfl t' ht', zero_add] at h2
  have hy : y = y' := mul_left_cancel₀ hκ h2
  subst hy
  have h3 : f (γ t) = f (γ t') := add_right_cancel h1
  have h4 : γ t = γ t' :=
    f.injOn (hf (mem_image_of_mem γ ht)) (hf (mem_image_of_mem γ ht')) h3
  rw [hinj ht ht' h4]

end IsBeadOn

/-- In a chart of an admissible family the points of `K` lie on the real axis. -/
private theorem IsAdmissible.im_eq_zero {K : Set S} {γ : ℝ → S} {a b : ℝ}
    {𝒜 : Set (OpenPartialHomeomorph S ℂ)} (h : IsAdmissible K γ a b 𝒜)
    {e : OpenPartialHomeomorph S ℂ} (he : e ∈ 𝒜) {x : S} (hx : x ∈ K) (hxe : x ∈ e.source) :
    (e x).im = 0 := by
  have h1 : e x ∈ e '' (K ∩ e.source) := mem_image_of_mem e ⟨hx, hxe⟩
  rw [h.flat e he] at h1
  exact h1.1

/-- In a chart of an admissible family the points on the real axis belong to `K`. -/
private theorem IsAdmissible.mem_of_im_eq_zero {K : Set S} {γ : ℝ → S} {a b : ℝ}
    {𝒜 : Set (OpenPartialHomeomorph S ℂ)} (h : IsAdmissible K γ a b 𝒜)
    {e : OpenPartialHomeomorph S ℂ} (he : e ∈ 𝒜) {x : S} (hxe : x ∈ e.source)
    (h0 : (e x).im = 0) : x ∈ K := by
  have h1 : e x ∈ ({w : ℂ | w.im = 0} ∩ e.target) := ⟨h0, e.map_source hxe⟩
  rw [← h.flat e he] at h1
  obtain ⟨x', ⟨hx'K, hx'e⟩, hx'⟩ := h1
  rwa [← e.injOn hx'e hxe hx']

/-- A continuous function without zeros on a preconnected set is positive if it is positive at
one point. -/
private theorem pos_of_isPreconnected {α : Type*} [TopologicalSpace α] {A : Set α}
    (hA : IsPreconnected A) {φ : α → ℝ} (hφ : ContinuousOn φ A) (h0 : ∀ x ∈ A, φ x ≠ 0)
    {x₀ : α} (hx₀ : x₀ ∈ A) (hpos : 0 < φ x₀) : ∀ x ∈ A, 0 < φ x := by
  intro x hx
  by_contra hcon
  obtain ⟨z, hz, hz0⟩ := hA.intermediate_value hx hx₀ hφ ⟨not_lt.mp hcon, hpos.le⟩
  exact h0 z hz hz0

/-- Near the axis the left edge of a strip is in a given neighbourhood of its base point. -/
private theorem exists_forall_abs_le_mem {σ : ℝ × ℝ → S} {p q : ℝ} (hpq : p ≤ q)
    (hσ : ContinuousOn σ (Icc p q ×ˢ Icc (-1) 1)) {U : Set S} (hU : U ∈ 𝓝 (σ (p, 0))) :
    ∃ y₀ : ℝ, 0 < y₀ ∧ y₀ ≤ 1 ∧ ∀ y : ℝ, |y| ≤ y₀ → σ (p, y) ∈ U := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 : ContinuousOn (fun y : ℝ => σ (p, y)) (Icc (-1) 1) :=
    hσ.comp (Continuous.continuousOn (by fun_prop)) fun y hy => ⟨left_mem_Icc.mpr hpq, hy⟩
  have h2 : (fun y : ℝ => σ (p, y)) ⁻¹' U ∈ 𝓝[Icc (-1) 1] (0 : ℝ) := h1 0 h0 hU
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.mp h2
  refine ⟨min (ε / 2) 1, lt_min (by linarith) one_pos, min_le_right _ _, fun y hy => ?_⟩
  have h3 : |y| ≤ ε / 2 := hy.trans (min_le_left _ _)
  have h4 : |y| ≤ 1 := hy.trans (min_le_right _ _)
  refine hεs ⟨?_, abs_le.mp h4⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  linarith

/-- A standard rectangle in a chart of an admissible family has, in any other chart of the
family that contains it, its upper half above the real axis and its lower half below. -/
private theorem IsBeadOn.im_pos_iff {K : Set S} {γ : ℝ → S} {a b : ℝ}
    {𝒜 : Set (OpenPartialHomeomorph S ℂ)} (h𝒜 : IsAdmissible K γ a b 𝒜)
    {f g : OpenPartialHomeomorph S ℂ} (hf : f ∈ 𝒜) (hg : g ∈ 𝒜) {κ : ℝ} (hκ : 0 < κ)
    {σ : ℝ × ℝ → S} {p q : ℝ} (hpq : p ≤ q) (hap : a ≤ p) (hqb : q ≤ b)
    (hγ : ContinuousOn γ (Icc p q)) (hK : γ '' Icc p q ⊆ K) (hfs : γ '' Icc p q ⊆ f.source)
    (h : IsBeadOn f γ κ σ p q) (hgs : σ '' (Icc p q ×ˢ Icc (-1) 1) ⊆ g.source) :
    ∀ t ∈ Icc p q, ∀ y ∈ Icc (-1 : ℝ) 1,
      (0 < (g (σ (t, y))).im ↔ 0 < y) ∧ ((g (σ (t, y))).im < 0 ↔ y < 0) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hσc : ContinuousOn σ (Icc p q ×ˢ Icc (-1) 1) := h.continuousOn hγ hfs
  have hfl : ∀ t ∈ Icc p q, (f (γ t)).im = 0 := fun t ht =>
    h𝒜.im_eq_zero hf (hK (mem_image_of_mem γ ht)) (hfs (mem_image_of_mem γ ht))
  have hφc : ContinuousOn (fun x : ℝ × ℝ => (g (σ x)).im) (Icc p q ×ˢ Icc (-1) 1) :=
    Complex.continuous_im.comp_continuousOn
      (g.continuousOn.comp hσc fun x hx => hgs (mem_image_of_mem σ hx))
  have hzero : ∀ x ∈ Icc p q ×ˢ Icc (-1 : ℝ) 1, (g (σ x)).im = 0 → x.2 = 0 := by
    rintro ⟨t, y⟩ hx hφ
    have ht : t ∈ Icc p q := hx.1
    have hy : y ∈ Icc (-1 : ℝ) 1 := hx.2
    have h1 : σ (t, y) ∈ K :=
      h𝒜.mem_of_im_eq_zero hg (hgs (mem_image_of_mem σ hx)) hφ
    have h2 := h𝒜.im_eq_zero hf h1 (h.mem_source ht hy)
    rw [h.im_apply hfl ht hy] at h2
    exact (mul_eq_zero.mp h2).resolve_left hκ.ne'
  have hp : p ∈ Icc p q := left_mem_Icc.mpr hpq
  have hpab : p ∈ Icc a b := ⟨hap, hpq.trans hqb⟩
  have hσp : σ (p, 0) = γ p := h.axis hfs hp
  have hγf : γ p ∈ f.source := hfs (mem_image_of_mem γ hp)
  have hγg : γ p ∈ g.source := by
    rw [← hσp]
    exact hgs (mem_image_of_mem σ ⟨hp, h0⟩)
  obtain ⟨U, hU, hside⟩ := h𝒜.side f hf g hg p hpab hγf hγg
  obtain ⟨U', hU', hside'⟩ := h𝒜.side g hg f hf p hpab hγg hγf
  obtain ⟨y₀, hy₀, hy₀1, hy₀U⟩ := exists_forall_abs_le_mem hpq hσc
    (show U ∩ U' ∈ 𝓝 (σ (p, 0)) by rw [hσp]; exact Filter.inter_mem hU hU')
  have hy₀I : y₀ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hy₀1⟩
  have hy₀I' : -y₀ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  -- the upper half
  have hup : ∀ x ∈ Icc p q ×ˢ Ioc (0 : ℝ) 1, 0 < (g (σ x)).im := by
    have hsub : Icc p q ×ˢ Ioc (0 : ℝ) 1 ⊆ Icc p q ×ˢ Icc (-1 : ℝ) 1 :=
      prod_mono subset_rfl fun y hy => ⟨by linarith [hy.1], hy.2⟩
    refine pos_of_isPreconnected (isPreconnected_Icc.prod isPreconnected_Ioc)
      (hφc.mono hsub) (fun x hx hφ => ?_) (x₀ := (p, y₀)) ⟨hp, hy₀, hy₀1⟩ ?_
    · have h1 := hzero x (hsub hx) hφ
      have h2 : 0 < x.2 := hx.2.1
      exact h2.ne' h1
    · refine hside _ (hy₀U y₀ (by rw [abs_of_pos hy₀])).1 (h.mem_source hp hy₀I)
        (hgs (mem_image_of_mem σ ⟨hp, hy₀I⟩)) ?_
      rw [h.im_apply hfl hp hy₀I]
      exact mul_pos hκ hy₀
  -- the lower half
  have hlow : ∀ x ∈ Icc p q ×ˢ Ico (-1 : ℝ) 0, (g (σ x)).im < 0 := by
    have hsub : Icc p q ×ˢ Ico (-1 : ℝ) 0 ⊆ Icc p q ×ˢ Icc (-1 : ℝ) 1 :=
      prod_mono subset_rfl fun y hy => ⟨hy.1, by linarith [hy.2]⟩
    have hx₀ : ((p, -y₀) : ℝ × ℝ) ∈ Icc p q ×ˢ Ico (-1 : ℝ) 0 :=
      ⟨hp, by linarith, by linarith⟩
    have h1 : ∀ x ∈ Icc p q ×ˢ Ico (-1 : ℝ) 0, 0 < -(g (σ x)).im := by
      refine pos_of_isPreconnected (isPreconnected_Icc.prod isPreconnected_Ico)
        (hφc.mono hsub).neg (fun x hx hφ => ?_) hx₀ ?_
      · have h1 := hzero x (hsub hx) (neg_eq_zero.mp hφ)
        have h2 : x.2 < 0 := hx.2.2
        exact h2.ne h1
      · by_contra hcon
        have h2 : (g (σ (p, -y₀))).im ≠ 0 := fun h3 => by
          have h4 := hzero (p, -y₀) (hsub hx₀) h3
          simp only [neg_eq_zero] at h4
          exact hy₀.ne' h4
        have h3 : 0 < (g (σ (p, -y₀))).im :=
          lt_of_le_of_ne (by linarith [not_lt.mp hcon]) (Ne.symm h2)
        have h4 := hside' _ (hy₀U (-y₀) (by rw [abs_neg, abs_of_pos hy₀])).2
          (hgs (mem_image_of_mem σ ⟨hp, hy₀I'⟩)) (h.mem_source hp hy₀I') h3
        rw [h.im_apply hfl hp hy₀I'] at h4
        nlinarith
    exact fun x hx => by linarith [h1 x hx]
  intro t ht y hy
  rcases lt_trichotomy y 0 with hy0 | hy0 | hy0
  · have h1 := hlow (t, y) ⟨ht, hy.1, hy0⟩
    exact ⟨⟨fun h2 => absurd h2 (by linarith), fun h2 => absurd h2 (by linarith)⟩,
      ⟨fun _ => hy0, fun _ => h1⟩⟩
  · subst hy0
    have h1 : (g (σ (t, 0))).im = 0 := by
      rw [h.axis hfs ht]
      exact h𝒜.im_eq_zero hg (hK (mem_image_of_mem γ ht)) (by
        rw [← h.axis hfs ht]
        exact hgs (mem_image_of_mem σ ⟨ht, h0⟩))
    rw [h1]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · have h1 := hup (t, y) ⟨ht, hy0, hy.2⟩
    exact ⟨⟨fun _ => hy0, fun _ => h1⟩,
      ⟨fun h2 => absurd h2 (by linarith), fun h2 => absurd h2 (by linarith)⟩⟩

/-! ### Thinning and gluing -/

/-- Scaling by `η ∈ [0, 1]` maps `[-1, 1]` into itself. -/
private theorem mul_mem_Icc {η y : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    η * y ∈ Icc (-1 : ℝ) 1 := by
  have h1 := hy.1
  have h2 := hy.2
  constructor <;> nlinarith

/-- A multiple `k y` with `0 ≤ k ≤ κ₀` and `|y| ≤ 1` has absolute value at most `κ₀`. -/
private theorem abs_mul_le_of_mem_Icc {k y κ₀ : ℝ} (hk0 : 0 ≤ k) (hk : k ≤ κ₀)
    (hy : y ∈ Icc (-1 : ℝ) 1) : |k * y| ≤ κ₀ := by
  rw [abs_mul, abs_of_nonneg hk0]
  have h1 : |y| ≤ 1 := abs_le.mpr hy
  nlinarith [abs_nonneg y]

private theorem continuousOn_thin {σ : ℝ × ℝ → S} {u v η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hσ : ContinuousOn σ (Icc u v ×ˢ Icc (-1) 1)) :
    ContinuousOn (fun x : ℝ × ℝ => σ (x.1, η * x.2)) (Icc u v ×ˢ Icc (-1) 1) :=
  hσ.comp (Continuous.continuousOn (by fun_prop)) fun x hx =>
    ⟨hx.1, mul_mem_Icc hη0 hη1 hx.2⟩

omit [TopologicalSpace S] in
private theorem injOn_thin {σ : ℝ × ℝ → S} {u v η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hσ : InjOn σ (Icc u v ×ˢ Icc (-1) 1)) :
    InjOn (fun x : ℝ × ℝ => σ (x.1, η * x.2)) (Icc u v ×ˢ Icc (-1) 1) := by
  rintro ⟨t, y⟩ hx ⟨t', y'⟩ hx' heq
  have h1 := @hσ (t, η * y) ⟨hx.1, mul_mem_Icc hη0.le hη1 hx.2⟩ (t', η * y')
    ⟨hx'.1, mul_mem_Icc hη0.le hη1 hx'.2⟩ heq
  rw [Prod.mk.injEq] at h1 ⊢
  exact ⟨h1.1, mul_left_cancel₀ hη0.ne' h1.2⟩

private theorem IsBeadOn.thin {f : OpenPartialHomeomorph S ℂ} {γ : ℝ → S} {κ : ℝ}
    {σ : ℝ × ℝ → S} {p q : ℝ} (h : IsBeadOn f γ κ σ p q) {η : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) : IsBeadOn f γ (κ * η) (fun x : ℝ × ℝ => σ (x.1, η * x.2)) p q := by
  intro t ht y hy
  have h1 := h t ht (η * y) (mul_mem_Icc hη0 hη1 hy)
  rw [← mul_assoc] at h1
  exact h1

/-- The map `σ` is a strip over `[a, c]` along the path `γ` which does not meet the rest of the
path and lies in the domains of charts. -/
private structure IsPartialStrip (γ : ℝ → S) (a b c : ℝ) (σ : ℝ × ℝ → S) : Prop where
  continuousOn : ContinuousOn σ (Icc a c ×ˢ Icc (-1) 1)
  injOn : InjOn σ (Icc a c ×ˢ Icc (-1) 1)
  axis : ∀ t ∈ Icc a c, σ (t, 0) = γ t
  future : ∀ x ∈ Icc a c ×ˢ Icc (-1 : ℝ) 1, ∀ t ∈ Ioc c b, σ x ≠ γ t
  chart : ∀ x ∈ Icc a c ×ˢ Icc (-1 : ℝ) 1, ∃ e : OpenPartialHomeomorph S ℂ, σ x ∈ e.source

private theorem IsPartialStrip.thin {γ : ℝ → S} {a b c : ℝ} {σ : ℝ × ℝ → S}
    (h : IsPartialStrip γ a b c σ) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    IsPartialStrip γ a b c (fun x : ℝ × ℝ => σ (x.1, η * x.2)) where
  continuousOn := continuousOn_thin hη0.le hη1 h.continuousOn
  injOn := injOn_thin hη0 hη1 h.injOn
  axis t ht := by
    simp only [mul_zero]
    exact h.axis t ht
  future x hx t ht := h.future (x.1, η * x.2) ⟨hx.1, mul_mem_Icc hη0.le hη1 hx.2⟩ t ht
  chart x hx := h.chart (x.1, η * x.2) ⟨hx.1, mul_mem_Icc hη0.le hη1 hx.2⟩

/-- The map equal to `f₁` on the left of the line `t = v` and to `f₂` on its right. -/
private def glue (v : ℝ) (f₁ f₂ : ℝ × ℝ → S) (x : ℝ × ℝ) : S :=
  if x.1 ≤ v then f₁ x else f₂ x

omit [TopologicalSpace S] in
private theorem glue_of_le {v : ℝ} {f₁ f₂ : ℝ × ℝ → S} {x : ℝ × ℝ} (h : x.1 ≤ v) :
    glue v f₁ f₂ x = f₁ x :=
  if_pos h

omit [TopologicalSpace S] in
private theorem glue_of_ge {v : ℝ} {f₁ f₂ : ℝ × ℝ → S}
    (hedge : ∀ y ∈ Icc (-1 : ℝ) 1, f₁ (v, y) = f₂ (v, y)) {x : ℝ × ℝ} (h : v ≤ x.1)
    (hy : x.2 ∈ Icc (-1 : ℝ) 1) : glue v f₁ f₂ x = f₂ x := by
  rcases h.eq_or_lt with h1 | h1
  · obtain ⟨t, y⟩ := x
    have h2 : v = t := h1
    subst h2
    exact (glue_of_le (x := (v, y)) le_rfl).trans (hedge y hy)
  · exact if_neg (not_le.mpr h1)

private theorem continuousOn_glue {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w)
    {f₁ f₂ : ℝ × ℝ → S} (h₁ : ContinuousOn f₁ (Icc u v ×ˢ Icc (-1) 1))
    (h₂ : ContinuousOn f₂ (Icc v w ×ˢ Icc (-1) 1))
    (hedge : ∀ y ∈ Icc (-1 : ℝ) 1, f₁ (v, y) = f₂ (v, y)) :
    ContinuousOn (glue v f₁ f₂) (Icc u w ×ˢ Icc (-1) 1) := by
  rw [← Icc_union_Icc_eq_Icc huv hvw, union_prod]
  exact ContinuousOn.union_of_isClosed (h₁.congr fun x hx => glue_of_le hx.1.2)
    (h₂.congr fun x hx => glue_of_ge hedge hx.1.1 hx.2) (isClosed_Icc.prod isClosed_Icc)
    (isClosed_Icc.prod isClosed_Icc)

omit [TopologicalSpace S] in
private theorem image_glue {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w) {f₁ f₂ : ℝ × ℝ → S}
    (hedge : ∀ y ∈ Icc (-1 : ℝ) 1, f₁ (v, y) = f₂ (v, y)) :
    glue v f₁ f₂ '' (Icc u w ×ˢ Icc (-1) 1) =
      f₁ '' (Icc u v ×ˢ Icc (-1) 1) ∪ f₂ '' (Icc v w ×ˢ Icc (-1) 1) := by
  rw [← Icc_union_Icc_eq_Icc huv hvw, union_prod, image_union]
  congr 1
  · exact image_congr fun x hx => glue_of_le hx.1.2
  · exact image_congr fun x hx => glue_of_ge hedge hx.1.1 hx.2

omit [TopologicalSpace S] in
private theorem injOn_glue {u v w : ℝ} {f₁ f₂ : ℝ × ℝ → S}
    (h₁ : InjOn f₁ (Icc u v ×ˢ Icc (-1) 1)) (h₂ : InjOn f₂ (Icc v w ×ˢ Icc (-1) 1))
    (hedge : ∀ y ∈ Icc (-1 : ℝ) 1, f₁ (v, y) = f₂ (v, y))
    (hmeet : f₁ '' (Icc u v ×ˢ Icc (-1) 1) ∩ f₂ '' (Icc v w ×ˢ Icc (-1) 1) ⊆
      f₁ '' ({v} ×ˢ Icc (-1) 1)) :
    InjOn (glue v f₁ f₂) (Icc u w ×ˢ Icc (-1) 1) := by
  have key : ∀ x ∈ Icc u v ×ˢ Icc (-1 : ℝ) 1, ∀ x' ∈ Icc v w ×ˢ Icc (-1 : ℝ) 1,
      f₁ x = f₂ x' → x = x' := by
    intro x hx x' hx' heq
    obtain ⟨⟨zt, zy⟩, hz, hzx⟩ :=
      hmeet ⟨mem_image_of_mem f₁ hx, heq ▸ mem_image_of_mem f₂ hx'⟩
    have hzv : zt = v := hz.1
    have hzy : zy ∈ Icc (-1 : ℝ) 1 := hz.2
    subst hzv
    have h3 : (zt, zy) = x := h₁ ⟨⟨hx.1.1.trans hx.1.2, le_rfl⟩, hzy⟩ hx hzx
    have h4 : f₂ (zt, zy) = f₂ x' := by rw [← heq, ← hzx, hedge zy hzy]
    rw [← h3]
    exact h₂ ⟨⟨le_rfl, hx'.1.1.trans hx'.1.2⟩, hzy⟩ hx' h4
  intro x hx x' hx' heq
  rcases le_total x.1 v with h1 | h1 <;> rcases le_total x'.1 v with h2 | h2
  · rw [glue_of_le h1, glue_of_le h2] at heq
    exact h₁ ⟨⟨hx.1.1, h1⟩, hx.2⟩ ⟨⟨hx'.1.1, h2⟩, hx'.2⟩ heq
  · rw [glue_of_le h1, glue_of_ge hedge h2 hx'.2] at heq
    exact key x ⟨⟨hx.1.1, h1⟩, hx.2⟩ x' ⟨⟨h2, hx'.1.2⟩, hx'.2⟩ heq
  · rw [glue_of_ge hedge h1 hx.2, glue_of_le h2] at heq
    exact (key x' ⟨⟨hx'.1.1, h2⟩, hx'.2⟩ x ⟨⟨h1, hx.1.2⟩, hx.2⟩ heq.symm).symm
  · rw [glue_of_ge hedge h1 hx.2, glue_of_ge hedge h2 hx'.2] at heq
    exact h₂ ⟨⟨h1, hx.1.2⟩, hx.2⟩ ⟨⟨h2, hx'.1.2⟩, hx'.2⟩ heq

/-! ### The extension step -/

/-- **The extension step.** A strip over `[a, c]` that ends as a standard rectangle in a chart
`f` of the admissible family is extended, after thinning, by a bridge over `[c, d]` and a
standard rectangle over `[d, c']` in a chart `g` of the family whose domain contains the path
over `[c₀, c']`. -/
private theorem exists_extension [T2Space S] {K : Set S} {γ : ℝ → S} {a b : ℝ}
    (hγ : ContinuousOn γ (Icc a b)) (hinj : InjOn γ (Icc a b)) (hK : γ '' Icc a b ⊆ K)
    {𝒜 : Set (OpenPartialHomeomorph S ℂ)} (h𝒜 : IsAdmissible K γ a b 𝒜) {σ : ℝ × ℝ → S}
    {c₀ c d c' m : ℝ} (hac₀ : a ≤ c₀) (hc₀c : c₀ < c) (hcd : c < d) (hdc' : d < c')
    (hc'b : c' ≤ b) (hdm : d ≤ m) (hmc' : m ≤ c') (hσ : IsPartialStrip γ a b c σ)
    {f : OpenPartialHomeomorph S ℂ} (hf : f ∈ 𝒜) {κ₁ : ℝ} (hκ₁ : 0 < κ₁)
    (hfs : γ '' Icc c₀ c ⊆ f.source) (hbead : IsBeadOn f γ κ₁ σ c₀ c)
    {g : OpenPartialHomeomorph S ℂ} (hg : g ∈ 𝒜) (hgs : γ '' Icc c₀ c' ⊆ g.source)
    {W : Set S} (hW : IsOpen W) (hγW : γ '' Icc c m ⊆ W) {κ : ℝ} (hκ : 0 < κ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∃ κ₂ : ℝ, 0 < κ₂ ∧ κ₂ ≤ κ ∧ ∃ σ' : ℝ × ℝ → S,
      IsPartialStrip γ a b c' σ' ∧
      (∀ t ∈ Icc a c, ∀ y ∈ Icc (-1 : ℝ) 1, σ' (t, y) = σ (t, η * y)) ∧
      IsBeadOn g γ κ₂ σ' d c' ∧ σ' '' (Icc c m ×ˢ Icc (-1) 1) ⊆ W := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hac : a ≤ c := hac₀.trans hc₀c.le
  have hcb : c ≤ b := (hcd.trans hdc').le.trans hc'b
  have hsub₀ : Icc c₀ c ⊆ Icc a b := Icc_subset_Icc hac₀ hcb
  have hsub₂ : Icc d c' ⊆ Icc a b := Icc_subset_Icc (hac.trans hcd.le) hc'b
  have hsubg : Icc c₀ c' ⊆ Icc a b := Icc_subset_Icc hac₀ hc'b
  have hgs₀ : γ '' Icc c₀ c ⊆ g.source :=
    (image_mono (Icc_subset_Icc le_rfl (hcd.trans hdc').le)).trans hgs
  have hgs₂ : γ '' Icc d c' ⊆ g.source :=
    (image_mono (Icc_subset_Icc (hc₀c.trans hcd).le le_rfl)).trans hgs
  -- thin the old strip so that its end lies in the domain of `g`
  obtain ⟨κ₀, hκ₀, hκ₀s⟩ := exists_forall_symm_mem (hγ.mono hsub₀) hfs g.open_source hgs₀
  have hη₁0 : 0 < min 1 (κ₀ / κ₁) := lt_min one_pos (div_pos hκ₀ hκ₁)
  have hη₁1 : min 1 (κ₀ / κ₁) ≤ 1 := min_le_left _ _
  have hη₁κ : κ₁ * min 1 (κ₀ / κ₁) ≤ κ₀ := by
    calc κ₁ * min 1 (κ₀ / κ₁) ≤ κ₁ * (κ₀ / κ₁) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hκ₁.le
      _ = κ₀ := by field_simp
  generalize min 1 (κ₀ / κ₁) = η₁ at hη₁0 hη₁1 hη₁κ
  have hσ₁s : IsPartialStrip γ a b c (fun x : ℝ × ℝ => σ (x.1, η₁ * x.2)) :=
    hσ.thin hη₁0 hη₁1
  have hbead₁ : IsBeadOn f γ (κ₁ * η₁) (fun x : ℝ × ℝ => σ (x.1, η₁ * x.2)) c₀ c :=
    hbead.thin hη₁0.le hη₁1
  generalize hσ₁ : (fun x : ℝ × ℝ => σ (x.1, η₁ * x.2)) = σ₁ at hσ₁s hbead₁
  have hσ₁g : σ₁ '' (Icc c₀ c ×ˢ Icc (-1) 1) ⊆ g.source := by
    rintro _ ⟨⟨t, y⟩, hx, rfl⟩
    have ht : t ∈ Icc c₀ c := hx.1
    have hy : y ∈ Icc (-1 : ℝ) 1 := hx.2
    rw [(hbead₁ t ht y hy).2]
    exact (hκ₀s t ht (κ₁ * η₁ * y)
      (abs_mul_le_of_mem_Icc (mul_nonneg hκ₁.le hη₁0.le) hη₁κ hy)).2
  have h₀p := IsBeadOn.im_pos_iff h𝒜 hf hg (mul_pos hκ₁ hη₁0) hc₀c.le hac₀ hcb
    (hγ.mono hsub₀) ((image_mono hsub₀).trans hK) hfs hbead₁ hσ₁g
  -- the new standard rectangle, off the old strip and inside `W` over `[d, m]`
  have hcpt : IsCompact (σ₁ '' (Icc a c ×ˢ Icc (-1) 1)) :=
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hσ₁s.continuousOn
  have hV₂ : γ '' Icc d c' ⊆ (σ₁ '' (Icc a c ×ˢ Icc (-1) 1))ᶜ := by
    rintro _ ⟨t, ht, rfl⟩ ⟨x, hx, hxt⟩
    exact hσ₁s.future x hx t ⟨hcd.trans_le ht.1, ht.2.trans hc'b⟩ hxt
  obtain ⟨κ₃, hκ₃, hκ₃s⟩ :=
    exists_forall_symm_mem (hγ.mono hsub₂) hgs₂ hcpt.isClosed.isOpen_compl hV₂
  have hsubm : Icc d m ⊆ Icc d c' := Icc_subset_Icc le_rfl hmc'
  obtain ⟨κ₄, hκ₄, hκ₄s⟩ := exists_forall_symm_mem (hγ.mono (hsubm.trans hsub₂))
    ((image_mono hsubm).trans hgs₂) hW
    ((image_mono (Icc_subset_Icc hcd.le le_rfl)).trans hγW)
  have hκ₂ : 0 < min κ (min κ₃ κ₄) := lt_min hκ (lt_min hκ₃ hκ₄)
  have hκ₂κ : min κ (min κ₃ κ₄) ≤ κ := min_le_left _ _
  have hκ₂₃ : min κ (min κ₃ κ₄) ≤ κ₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hκ₂₄ : min κ (min κ₃ κ₄) ≤ κ₄ := (min_le_right _ _).trans (min_le_right _ _)
  generalize min κ (min κ₃ κ₄) = κ₂ at hκ₂ hκ₂κ hκ₂₃ hκ₂₄
  obtain ⟨β₂, hβ₂⟩ : ∃ β₂ : ℝ × ℝ → S, ∀ x : ℝ × ℝ,
      β₂ x = g.symm (g (γ x.1) + ((κ₂ * x.2 : ℝ) : ℂ) * Complex.I) := ⟨_, fun _ => rfl⟩
  have hbead₂ : IsBeadOn g γ κ₂ β₂ d c' := fun t ht y hy =>
    ⟨(hκ₃s t ht (κ₂ * y) (abs_mul_le_of_mem_Icc hκ₂.le hκ₂₃ hy)).1, hβ₂ (t, y)⟩
  have hgfl : ∀ t ∈ Icc d c', (g (γ t)).im = 0 := fun t ht =>
    h𝒜.im_eq_zero hg (hK (mem_image_of_mem γ (hsub₂ ht))) (hgs₂ (mem_image_of_mem γ ht))
  have hβ₂c : ContinuousOn β₂ (Icc d c' ×ˢ Icc (-1) 1) :=
    hbead₂.continuousOn (hγ.mono hsub₂) hgs₂
  have hβ₂i : InjOn β₂ (Icc d c' ×ˢ Icc (-1) 1) :=
    hbead₂.injOn hκ₂.ne' hgs₂ hgfl (hinj.mono hsub₂)
  have hβ₂off : ∀ x ∈ Icc d c' ×ˢ Icc (-1 : ℝ) 1, β₂ x ∉ σ₁ '' (Icc a c ×ˢ Icc (-1) 1) :=
    fun x hx => by
      rw [hβ₂]
      exact (hκ₃s x.1 hx.1 (κ₂ * x.2) (abs_mul_le_of_mem_Icc hκ₂.le hκ₂₃ hx.2)).2
  have hβ₂W : ∀ x ∈ Icc d m ×ˢ Icc (-1 : ℝ) 1, β₂ x ∈ W := fun x hx => by
    rw [hβ₂]
    exact (hκ₄s x.1 hx.1 (κ₂ * x.2) (abs_mul_le_of_mem_Icc hκ₂.le hκ₂₄ hx.2)).2
  have h₂p : ∀ t ∈ Icc d c', ∀ y ∈ Icc (-1 : ℝ) 1,
      (0 < (g (β₂ (t, y))).im ↔ 0 < y) ∧ ((g (β₂ (t, y))).im < 0 ↔ y < 0) := by
    intro t ht y hy
    rw [hbead₂.im_apply hgfl ht hy]
    refine ⟨mul_pos_iff_of_pos_left hκ₂, ?_⟩
    rw [← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left hκ₂, neg_pos]
  have hdisj : Disjoint (σ₁ '' (Icc c₀ c ×ˢ Icc (-1) 1)) (β₂ '' (Icc d c' ×ˢ Icc (-1) 1)) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', hxx'⟩
    exact hβ₂off x' hx' (hxx' ▸ mem_image_of_mem σ₁ ⟨⟨hac₀.trans hx.1.1, hx.1.2⟩, hx.2⟩)
  -- the open set round the gap
  have hOo : IsOpen (W ∩ (σ₁ '' (Icc a c₀ ×ˢ Icc (-1) 1) ∪ γ '' Icc c' b)ᶜ) := by
    refine hW.inter (IsCompact.isClosed ?_).isOpen_compl
    exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (hσ₁s.continuousOn.mono (prod_mono (Icc_subset_Icc le_rfl hc₀c.le) subset_rfl))).union
      (isCompact_Icc.image_of_continuousOn
        (hγ.mono (Icc_subset_Icc ((hac.trans hcd.le).trans hdc'.le) le_rfl)))
  have hγO : γ '' Icc c d ⊆ W ∩ (σ₁ '' (Icc a c₀ ×ˢ Icc (-1) 1) ∪ γ '' Icc c' b)ᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨hγW (mem_image_of_mem γ ⟨ht.1, ht.2.trans hdm⟩), ?_⟩
    rintro (⟨x, hx, hxt⟩ | ⟨t', ht', htt'⟩)
    · rcases ht.1.eq_or_lt with h1 | h1
      · subst h1
        have h2 : x = (c, 0) := hσ₁s.injOn ⟨⟨hx.1.1, hx.1.2.trans hc₀c.le⟩, hx.2⟩
          ⟨right_mem_Icc.mpr hac, h0⟩ (hxt.trans (hσ₁s.axis c (right_mem_Icc.mpr hac)).symm)
        have h3 : x.1 ≤ c₀ := hx.1.2
        rw [h2] at h3
        exact absurd h3 (not_le.mpr hc₀c)
      · exact hσ₁s.future x ⟨⟨hx.1.1, hx.1.2.trans hc₀c.le⟩, hx.2⟩ t
          ⟨h1, ht.2.trans (hdc'.le.trans hc'b)⟩ hxt
    · have h1 : t' = t := hinj ⟨(hac.trans hcd.le).trans (hdc'.le.trans ht'.1), ht'.2⟩
        ⟨hac.trans ht.1, ht.2.trans (hdc'.le.trans hc'b)⟩ htt'
      have h2 := ht'.1
      have h3 := ht.2
      linarith
  -- the bridge
  have hdir : StrictMonoOn (fun t : ℝ => (g (γ t)).re) (Icc c₀ c') := fun s hs t ht hst =>
    h𝒜.direction g hg s t (hac₀.trans hs.1) hst (ht.2.trans hc'b)
      ((image_mono (Icc_subset_Icc hs.1 ht.2)).trans hgs)
  have hflat : ∀ t ∈ Icc c d, (g (γ t)).im = 0 := fun t ht =>
    h𝒜.im_eq_zero hg (hK (mem_image_of_mem γ ⟨hac.trans ht.1, (ht.2.trans hdc'.le).trans hc'b⟩))
      (hgs (mem_image_of_mem γ ⟨hc₀c.le.trans ht.1, ht.2.trans hdc'.le⟩))
  obtain ⟨η₀, hη₀, hη₀1, hτ⟩ := exists_bridge_of_chart_of_exists_bridge exists_bridge
    hc₀c hcd hdc' (hγ.mono hsubg) hgs hdir hflat
    (hσ₁s.continuousOn.mono (prod_mono (Icc_subset_Icc hac₀ le_rfl) subset_rfl))
    (hσ₁s.injOn.mono (prod_mono (Icc_subset_Icc hac₀ le_rfl) subset_rfl))
    (fun t ht => hσ₁s.axis t ⟨hac₀.trans ht.1, ht.2⟩) hσ₁g h₀p hβ₂c hβ₂i
    (fun t ht => hbead₂.axis hgs₂ ht)
    (by
      rintro _ ⟨x, hx, rfl⟩
      exact hbead₂.mem_source hx.1 hx.2)
    h₂p hdisj hOo hγO
  obtain ⟨τ, hτc, hτi, hτγ, hτe, hτO, hτ₀, hτ₂⟩ := hτ η₀ ⟨hη₀, le_rfl⟩
  -- the three pieces: the thinned old strip, the bridge, the thinned new rectangle
  have hσ₂s : IsPartialStrip γ a b c (fun x : ℝ × ℝ => σ₁ (x.1, η₀ * x.2)) :=
    hσ₁s.thin hη₀ hη₀1
  have hbead₃ : IsBeadOn g γ (κ₂ * η₀) (fun x : ℝ × ℝ => β₂ (x.1, η₀ * x.2)) d c' :=
    hbead₂.thin hη₀.le hη₀1
  have hβ₃c : ContinuousOn (fun x : ℝ × ℝ => β₂ (x.1, η₀ * x.2)) (Icc d c' ×ˢ Icc (-1) 1) :=
    continuousOn_thin hη₀.le hη₀1 hβ₂c
  have hβ₃i : InjOn (fun x : ℝ × ℝ => β₂ (x.1, η₀ * x.2)) (Icc d c' ×ˢ Icc (-1) 1) :=
    injOn_thin hη₀ hη₀1 hβ₂i
  have hdiv : ∀ y₁ ∈ Icc (-η₀) η₀, y₁ / η₀ ∈ Icc (-1 : ℝ) 1 ∧ η₀ * (y₁ / η₀) = y₁ :=
    fun y₁ hy₁ => ⟨⟨by rw [le_div_iff₀ hη₀]; linarith [hy₁.1],
      by rw [div_le_iff₀ hη₀]; linarith [hy₁.2]⟩, by field_simp⟩
  have hedge₁ : ∀ y ∈ Icc (-1 : ℝ) 1,
      (fun x : ℝ × ℝ => σ₁ (x.1, η₀ * x.2)) (c, y) = τ (c, y) := fun y hy => (hτe y hy).1.symm
  have hmeet₁ : (fun x : ℝ × ℝ => σ₁ (x.1, η₀ * x.2)) '' (Icc a c ×ˢ Icc (-1) 1) ∩
      τ '' (Icc c d ×ˢ Icc (-1) 1) ⊆
        (fun x : ℝ × ℝ => σ₁ (x.1, η₀ * x.2)) '' ({c} ×ˢ Icc (-1) 1) := by
    rintro z ⟨⟨x, hx, rfl⟩, hzτ⟩
    have hxy := mul_mem_Icc hη₀.le hη₀1 hx.2
    have h1 : c₀ < x.1 := by
      by_contra hcon
      exact (hτO hzτ).1.2 (Or.inl (mem_image_of_mem σ₁
        (show (x.1, η₀ * x.2) ∈ Icc a c₀ ×ˢ Icc (-1 : ℝ) 1 from
          ⟨⟨hx.1.1, not_lt.mp hcon⟩, hxy⟩)))
    have h2 : σ₁ (x.1, η₀ * x.2) ∈ σ₁ '' ({c} ×ˢ Icc (-η₀) η₀) := by
      rw [← hτ₀]
      refine ⟨hzτ, mem_image_of_mem σ₁ (show (x.1, η₀ * x.2) ∈ Icc c₀ c ×ˢ Icc (-η₀) η₀ from
        ⟨⟨h1.le, hx.1.2⟩, ?_⟩)⟩
      have h3 := hx.2.1
      have h4 := hx.2.2
      constructor <;> nlinarith
    obtain ⟨⟨t₁, y₁⟩, h3, h4⟩ := h2
    have ht₁ : t₁ = c := h3.1
    have hy₁ : y₁ ∈ Icc (-η₀) η₀ := h3.2
    subst ht₁
    refine ⟨(t₁, y₁ / η₀), ⟨rfl, (hdiv y₁ hy₁).1⟩, ?_⟩
    simp only [(hdiv y₁ hy₁).2]
    exact h4
  have hedge₂ : ∀ y ∈ Icc (-1 : ℝ) 1,
      glue c (fun x : ℝ × ℝ => σ₁ (x.1, η₀ * x.2)) τ (d, y) =
        (fun x : ℝ × ℝ => β₂ (x.1, η₀ * x.2)) (d, y) := fun y hy =>
    (glue_of_ge hedge₁ (x := (d, y)) hcd.le hy).trans (hτe y hy).2
  have hmeet₂ : glue c (fun x : ℝ × ℝ => σ₁ (x.1, η₀ * x.2)) τ '' (Icc a d ×ˢ Icc (-1) 1) ∩
      (fun x : ℝ × ℝ => β₂ (x.1, η₀ * x.2)) '' (Icc d c' ×ˢ Icc (-1) 1) ⊆
        glue c (fun x : ℝ × ℝ => σ₁ (x.1, η₀ * x.2)) τ '' ({d} ×ˢ Icc (-1) 1) := by
    rw [image_glue hac hcd.le hedge₁]
    rintro z ⟨hz | hz, ⟨x', hx', rfl⟩⟩
    · obtain ⟨x, hx, hxz⟩ := hz
      have hxz' : σ₁ (x.1, η₀ * x.2) = β₂ (x'.1, η₀ * x'.2) := hxz
      exact absurd (hxz' ▸ mem_image_of_mem σ₁ (show (x.1, η₀ * x.2) ∈
          Icc a c ×ˢ Icc (-1 : ℝ) 1 from ⟨hx.1, mul_mem_Icc hη₀.le hη₀1 hx.2⟩))
        (hβ₂off (x'.1, η₀ * x'.2) ⟨hx'.1, mul_mem_Icc hη₀.le hη₀1 hx'.2⟩)
    · have h2 : β₂ (x'.1, η₀ * x'.2) ∈ β₂ '' ({d} ×ˢ Icc (-η₀) η₀) := by
        rw [← hτ₂]
        refine ⟨hz, mem_image_of_mem β₂ (show (x'.1, η₀ * x'.2) ∈ Icc d c' ×ˢ Icc (-η₀) η₀ from
          ⟨hx'.1, ?_⟩)⟩
        have h3 := hx'.2.1
        have h4 := hx'.2.2
        constructor <;> nlinarith
      obtain ⟨⟨t₁, y₁⟩, h3, h4⟩ := h2
      have ht₁ : t₁ = d := h3.1
      have hy₁ : y₁ ∈ Icc (-η₀) η₀ := h3.2
      subst ht₁
      refine ⟨(t₁, y₁ / η₀), ⟨rfl, (hdiv y₁ hy₁).1⟩, ?_⟩
      rw [hedge₂ _ (hdiv y₁ hy₁).1]
      simp only [(hdiv y₁ hy₁).2]
      exact h4
  have hc₁ : ContinuousOn (glue c (fun x : ℝ × ℝ => σ₁ (x.1, η₀ * x.2)) τ)
      (Icc a d ×ˢ Icc (-1) 1) := continuousOn_glue hac hcd.le hσ₂s.continuousOn hτc hedge₁
  have hi₁ : InjOn (glue c (fun x : ℝ × ℝ => σ₁ (x.1, η₀ * x.2)) τ) (Icc a d ×ˢ Icc (-1) 1) :=
    injOn_glue hσ₂s.injOn hτi hedge₁ hmeet₁
  obtain ⟨F, hF⟩ : ∃ F : ℝ × ℝ → S, F = glue d (glue c (fun x : ℝ × ℝ => σ₁ (x.1, η₀ * x.2)) τ)
      (fun x : ℝ × ℝ => β₂ (x.1, η₀ * x.2)) := ⟨_, rfl⟩
  have hF₁ : ∀ x ∈ Icc a c ×ˢ Icc (-1 : ℝ) 1, F x = σ₁ (x.1, η₀ * x.2) := fun x hx => by
    rw [hF, glue_of_le (hx.1.2.trans hcd.le), glue_of_le hx.1.2]
  have hF₂ : ∀ x ∈ Icc c d ×ˢ Icc (-1 : ℝ) 1, F x = τ x := fun x hx => by
    rw [hF, glue_of_le hx.1.2, glue_of_ge hedge₁ hx.1.1 hx.2]
  have hF₃ : ∀ x ∈ Icc d c' ×ˢ Icc (-1 : ℝ) 1, F x = β₂ (x.1, η₀ * x.2) := fun x hx => by
    rw [hF, glue_of_ge hedge₂ hx.1.1 hx.2]
  have hcases : ∀ x ∈ Icc a c' ×ˢ Icc (-1 : ℝ) 1, x ∈ Icc a c ×ˢ Icc (-1 : ℝ) 1 ∨
      x ∈ Icc c d ×ˢ Icc (-1 : ℝ) 1 ∨ x ∈ Icc d c' ×ˢ Icc (-1 : ℝ) 1 := fun x hx => by
    rcases le_total x.1 c with h1 | h1
    · exact Or.inl ⟨⟨hx.1.1, h1⟩, hx.2⟩
    · rcases le_total x.1 d with h2 | h2
      · exact Or.inr (Or.inl ⟨⟨h1, h2⟩, hx.2⟩)
      · exact Or.inr (Or.inr ⟨⟨h2, hx.1.2⟩, hx.2⟩)
  refine ⟨η₁ * η₀, mul_pos hη₁0 hη₀, mul_le_one₀ hη₁1 hη₀.le hη₀1, κ₂ * η₀, mul_pos hκ₂ hη₀,
    (mul_le_of_le_one_right hκ₂.le hη₀1).trans hκ₂κ, F, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hF]
    exact continuousOn_glue (hac.trans hcd.le) hdc'.le hc₁ hβ₃c hedge₂
  · rw [hF]
    exact injOn_glue hi₁ hβ₃i hedge₂ hmeet₂
  · intro t ht
    rcases hcases (t, 0) ⟨ht, h0⟩ with h1 | h1 | h1
    · rw [hF₁ _ h1]
      exact hσ₂s.axis t h1.1
    · rw [hF₂ _ h1]
      exact hτγ t h1.1
    · rw [hF₃ _ h1]
      simp only [mul_zero]
      exact hbead₂.axis hgs₂ h1.1
  · intro x hx t ht
    rcases hcases x hx with h1 | h1 | h1
    · rw [hF₁ _ h1]
      exact hσ₂s.future x h1 t ⟨(hcd.trans hdc').trans ht.1, ht.2⟩
    · rw [hF₂ _ h1]
      exact fun h2 => (hτO (mem_image_of_mem τ h1)).1.2
        (Or.inr (h2 ▸ mem_image_of_mem γ ⟨ht.1.le, ht.2⟩))
    · rw [hF₃ _ h1]
      intro h2
      have hy := mul_mem_Icc hη₀.le hη₀1 h1.2
      have htb : t ∈ Icc a b := ⟨(((hac.trans hcd.le).trans hdc'.le).trans ht.1.le), ht.2⟩
      have h3 : γ t ∈ g.source := h2 ▸ hbead₂.mem_source h1.1 hy
      have h4 := h𝒜.im_eq_zero hg (hK (mem_image_of_mem γ htb)) h3
      rw [← h2, hbead₂.im_apply hgfl h1.1 hy] at h4
      have h5 : η₀ * x.2 = 0 := (mul_eq_zero.mp h4).resolve_left hκ₂.ne'
      rw [h5, hbead₂.axis hgs₂ h1.1] at h2
      have h6 : x.1 = t := hinj (hsub₂ h1.1) htb h2
      have h7 := h1.1.2
      have h8 := ht.1
      linarith
  · intro x hx
    rcases hcases x hx with h1 | h1 | h1
    · rw [hF₁ _ h1]
      exact hσ₂s.chart x h1
    · rw [hF₂ _ h1]
      exact ⟨g, (hτO (mem_image_of_mem τ h1)).2⟩
    · rw [hF₃ _ h1]
      exact ⟨g, hbead₂.mem_source h1.1 (mul_mem_Icc hη₀.le hη₀1 h1.2)⟩
  · intro t ht y hy
    rw [hF₁ (t, y) ⟨ht, hy⟩, ← hσ₁, mul_assoc]
  · intro t ht y hy
    rw [hF₃ (t, y) ⟨ht, hy⟩]
    exact hbead₃ t ht y hy
  · rintro _ ⟨x, hx, rfl⟩
    rcases le_total x.1 d with h1 | h1
    · rw [hF₂ x ⟨⟨hx.1.1, h1⟩, hx.2⟩]
      exact (hτO (mem_image_of_mem τ ⟨⟨hx.1.1, h1⟩, hx.2⟩)).1.1
    · rw [hF₃ x ⟨⟨h1, hx.1.2.trans hmc'⟩, hx.2⟩]
      exact hβ₂W (x.1, η₀ * x.2) ⟨⟨h1, hx.1.2⟩, mul_mem_Icc hη₀.le hη₀1 hx.2⟩

/-! ### The chain -/

/-- A standard rectangle in a chart of an admissible family meets the path only along its
axis. -/
private theorem IsBeadOn.eq_of_eq_path {K : Set S} {γ : ℝ → S} {a b : ℝ}
    {𝒜 : Set (OpenPartialHomeomorph S ℂ)} (h𝒜 : IsAdmissible K γ a b 𝒜)
    (hinj : InjOn γ (Icc a b)) (hK : γ '' Icc a b ⊆ K) {f : OpenPartialHomeomorph S ℂ}
    (hf : f ∈ 𝒜) {κ : ℝ} (hκ : κ ≠ 0) {σ : ℝ × ℝ → S} {p q : ℝ} (hsub : Icc p q ⊆ Icc a b)
    (hfs : γ '' Icc p q ⊆ f.source) (h : IsBeadOn f γ κ σ p q) {x : ℝ × ℝ}
    (hx : x ∈ Icc p q ×ˢ Icc (-1 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc a b) (heq : σ x = γ t) :
    x.1 = t := by
  obtain ⟨s, y⟩ := x
  have hs : s ∈ Icc p q := hx.1
  have hy : y ∈ Icc (-1 : ℝ) 1 := hx.2
  have hfl : ∀ s ∈ Icc p q, (f (γ s)).im = 0 := fun s hs =>
    h𝒜.im_eq_zero hf (hK (mem_image_of_mem γ (hsub hs))) (hfs (mem_image_of_mem γ hs))
  have h3 : γ t ∈ f.source := heq ▸ h.mem_source hs hy
  have h4 := h𝒜.im_eq_zero hf (hK (mem_image_of_mem γ ht)) h3
  rw [← heq, h.im_apply hfl hs hy] at h4
  have h5 : y = 0 := (mul_eq_zero.mp h4).resolve_left hκ
  subst h5
  rw [h.axis hfs hs] at heq
  exact hinj (hsub hs) ht heq

/-- The strips over `[a, c]` of the chain construction: they begin with a standard rectangle
over `[a, a']` in the chart `ea`, lie in `W` over `[a', c]`, and end with a standard rectangle
over `[p, c]` in a chart of the admissible family. -/
private def Reach (γ : ℝ → S) (a a' b : ℝ) (ea : OpenPartialHomeomorph S ℂ)
    (𝒜 : Set (OpenPartialHomeomorph S ℂ)) (W : Set S) (κ c p : ℝ) : Prop :=
  ∃ (σ : ℝ × ℝ → S) (κa : ℝ) (f : OpenPartialHomeomorph S ℂ) (κ₁ : ℝ),
    IsPartialStrip γ a b c σ ∧ 0 < κa ∧ κa ≤ κ ∧ IsBeadOn ea γ κa σ a a' ∧
      σ '' (Icc a' c ×ˢ Icc (-1) 1) ⊆ W ∧ f ∈ 𝒜 ∧ 0 < κ₁ ∧ γ '' Icc p c ⊆ f.source ∧
      IsBeadOn f γ κ₁ σ p c

/-- The first strip of the chain: a standard rectangle over `[a, a']` in the chart `ea`. -/
private theorem reach_first {K : Set S} {γ : ℝ → S} {a a' b : ℝ} (haa' : a < a') (ha'b : a' ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) (hinj : InjOn γ (Icc a b)) (hK : γ '' Icc a b ⊆ K)
    {𝒜 : Set (OpenPartialHomeomorph S ℂ)} (h𝒜 : IsAdmissible K γ a b 𝒜)
    {ea : OpenPartialHomeomorph S ℂ} (hea : ea ∈ 𝒜) (hsa : γ '' Icc a a' ⊆ ea.source)
    {W : Set S} (hW : IsOpen W) (hγW : γ a' ∈ W) {κ : ℝ} (hκ : 0 < κ) :
    Reach γ a a' b ea 𝒜 W κ a' a := by
  have hsub : Icc a a' ⊆ Icc a b := Icc_subset_Icc le_rfl ha'b
  have hsub' : Icc a' a' ⊆ Icc a a' := Icc_subset_Icc haa'.le le_rfl
  obtain ⟨κ₅, hκ₅, hκ₅s⟩ := exists_forall_symm_mem (hγ.mono hsub) hsa isOpen_univ
    (subset_univ _)
  obtain ⟨κ₆, hκ₆, hκ₆s⟩ := exists_forall_symm_mem (hγ.mono (hsub'.trans hsub))
    ((image_mono hsub').trans hsa) hW (by
      rintro _ ⟨t, ht, rfl⟩
      rwa [le_antisymm ht.2 ht.1])
  have hκa : 0 < min κ (min κ₅ κ₆) := lt_min hκ (lt_min hκ₅ hκ₆)
  have hκaκ : min κ (min κ₅ κ₆) ≤ κ := min_le_left _ _
  have hκa₅ : min κ (min κ₅ κ₆) ≤ κ₅ := (min_le_right _ _).trans (min_le_left _ _)
  have hκa₆ : min κ (min κ₅ κ₆) ≤ κ₆ := (min_le_right _ _).trans (min_le_right _ _)
  generalize min κ (min κ₅ κ₆) = κa at hκa hκaκ hκa₅ hκa₆
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ × ℝ → S, ∀ x : ℝ × ℝ,
      σ x = ea.symm (ea (γ x.1) + ((κa * x.2 : ℝ) : ℂ) * Complex.I) := ⟨_, fun _ => rfl⟩
  have hbead : IsBeadOn ea γ κa σ a a' := fun t ht y hy =>
    ⟨(hκ₅s t ht (κa * y) (abs_mul_le_of_mem_Icc hκa.le hκa₅ hy)).1, hσ (t, y)⟩
  have hfl : ∀ t ∈ Icc a a', (ea (γ t)).im = 0 := fun t ht =>
    h𝒜.im_eq_zero hea (hK (mem_image_of_mem γ (hsub ht))) (hsa (mem_image_of_mem γ ht))
  refine ⟨σ, κa, ea, κa, ⟨hbead.continuousOn (hγ.mono hsub) hsa,
    hbead.injOn hκa.ne' hsa hfl (hinj.mono hsub), fun t ht => hbead.axis hsa ht, ?_, ?_⟩,
    hκa, hκaκ, hbead, ?_, hea, hκa, hsa, hbead⟩
  · intro x hx t ht heq
    have h1 := hbead.eq_of_eq_path h𝒜 hinj hK hea hκa.ne' hsub hsa hx
      ⟨(haa'.trans ht.1).le, ht.2⟩ heq
    have h2 := hx.1.2
    have h3 := ht.1
    linarith
  · exact fun x hx => ⟨ea, hbead.mem_source hx.1 hx.2⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hσ]
    exact (hκ₆s x.1 hx.1 (κa * x.2) (abs_mul_le_of_mem_Icc hκa.le hκa₆ hx.2)).2

/-- One step of the chain: a bridge and a standard rectangle in the chart `g`. -/
private theorem reach_extend [T2Space S] {K : Set S} {γ : ℝ → S} {a a' b : ℝ} (haa' : a ≤ a')
    (hγ : ContinuousOn γ (Icc a b)) (hinj : InjOn γ (Icc a b)) (hK : γ '' Icc a b ⊆ K)
    {𝒜 : Set (OpenPartialHomeomorph S ℂ)} (h𝒜 : IsAdmissible K γ a b 𝒜)
    {ea : OpenPartialHomeomorph S ℂ} {W : Set S} (hW : IsOpen W) {κ : ℝ} (hκ : 0 < κ)
    {c p : ℝ} (ha'c : a' ≤ c) (hR : Reach γ a a' b ea 𝒜 W κ c p) (hap : a ≤ p)
    {c₀ d c' m : ℝ} (hpc₀ : p ≤ c₀) (hc₀c : c₀ < c) (hcd : c < d) (hdc' : d < c')
    (hc'b : c' ≤ b) (hdm : d ≤ m) (hmc' : m ≤ c') {g : OpenPartialHomeomorph S ℂ}
    (hg : g ∈ 𝒜) (hgs : γ '' Icc c₀ c' ⊆ g.source) (hγW : γ '' Icc c m ⊆ W) :
    ∃ (σ' : ℝ × ℝ → S) (κa' κ₂ : ℝ), IsPartialStrip γ a b c' σ' ∧ 0 < κa' ∧ κa' ≤ κ ∧
      IsBeadOn ea γ κa' σ' a a' ∧ σ' '' (Icc a' m ×ˢ Icc (-1) 1) ⊆ W ∧ 0 < κ₂ ∧ κ₂ ≤ κ ∧
      IsBeadOn g γ κ₂ σ' d c' := by
  obtain ⟨σ, κa, f, κ₁, hσ, hκa, hκaκ, hbeada, hσW, hf, hκ₁, hfs, hbead⟩ := hR
  obtain ⟨η, hη, hη1, κ₂, hκ₂, hκ₂κ, σ', hσ', hthin, hbead', hσ'W⟩ :=
    exists_extension hγ hinj hK h𝒜 (hap.trans hpc₀) hc₀c hcd hdc' hc'b hdm hmc' hσ hf hκ₁
      ((image_mono (Icc_subset_Icc hpc₀ le_rfl)).trans hfs) (hbead.mono hpc₀ le_rfl) hg hgs hW
      hγW hκ
  refine ⟨σ', κa * η, κ₂, hσ', mul_pos hκa hη, (mul_le_of_le_one_right hκa.le hη1).trans hκaκ,
    ?_, ?_, hκ₂, hκ₂κ, hbead'⟩
  · intro t ht y hy
    rw [hthin t ⟨ht.1, ht.2.trans ha'c⟩ y hy]
    exact hbeada.thin hη.le hη1 t ht y hy
  · rintro _ ⟨x, hx, rfl⟩
    rcases le_total x.1 c with h1 | h1
    · have h2 : σ' x = σ (x.1, η * x.2) :=
        hthin x.1 ⟨haa'.trans hx.1.1, h1⟩ x.2 hx.2
      rw [h2]
      exact hσW (mem_image_of_mem σ
        (show (x.1, η * x.2) ∈ Icc a' c ×ˢ Icc (-1 : ℝ) 1 from
          ⟨⟨hx.1.1, h1⟩, mul_mem_Icc hη.le hη1 hx.2⟩))
    · exact hσ'W (mem_image_of_mem σ' ⟨⟨h1, hx.1.2⟩, hx.2⟩)

/-- **The strip along a path.** Let `γ` be an injective path on `[a, b]` inside a set `K`, with
an admissible family of charts whose domains cover it, and let `ea` and `eb` be charts of the
family whose domains contain the path over `[a, a']` and over `[b', b]`.  Then there is a strip
along the path, a continuous injective map `σ` of `[a, b] × [-1, 1]` with `σ (t, 0) = γ t`, which
is a standard rectangle in `ea` over `[a, a']` and in `eb` over `[b', b]`, of heights at most
`κ`, which lies over `[a', b']` inside a given neighbourhood `W` of the path over `[a', b']`,
and which maps the open rectangle onto an open set. -/
theorem exists_strip_of_isAdmissible [T2Space S] {K : Set S} {γ : ℝ → S} {a a' b' b : ℝ}
    (haa' : a < a') (hab : a' < b') (hbb' : b' < b) (hγ : ContinuousOn γ (Icc a b))
    (hinj : InjOn γ (Icc a b)) (hK : γ '' Icc a b ⊆ K)
    {𝒜 : Set (OpenPartialHomeomorph S ℂ)} (h𝒜 : IsAdmissible K γ a b 𝒜)
    (hcov : ∀ t ∈ Icc a b, ∃ e ∈ 𝒜, γ t ∈ e.source)
    {ea eb : OpenPartialHomeomorph S ℂ} (hea : ea ∈ 𝒜) (heb : eb ∈ 𝒜)
    (hsa : γ '' Icc a a' ⊆ ea.source) (hsb : γ '' Icc b' b ⊆ eb.source)
    {W : Set S} (hW : IsOpen W) (hγW : γ '' Icc a' b' ⊆ W) {κ : ℝ} (hκ : 0 < κ) :
    ∃ κa κb : ℝ, 0 < κa ∧ κa ≤ κ ∧ 0 < κb ∧ κb ≤ κ ∧ ∃ σ : ℝ × ℝ → S,
      ContinuousOn σ (Icc a b ×ˢ Icc (-1) 1) ∧ InjOn σ (Icc a b ×ˢ Icc (-1) 1) ∧
      (∀ t ∈ Icc a b, σ (t, 0) = γ t) ∧
      (∀ t ∈ Icc a a', ∀ y ∈ Icc (-1 : ℝ) 1,
        ea (γ t) + ((κa * y : ℝ) : ℂ) * Complex.I ∈ ea.target ∧
          σ (t, y) = ea.symm (ea (γ t) + ((κa * y : ℝ) : ℂ) * Complex.I)) ∧
      (∀ t ∈ Icc b' b, ∀ y ∈ Icc (-1 : ℝ) 1,
        eb (γ t) + ((κb * y : ℝ) : ℂ) * Complex.I ∈ eb.target ∧
          σ (t, y) = eb.symm (eb (γ t) + ((κb * y : ℝ) : ℂ) * Complex.I)) ∧
      σ '' (Icc a' b' ×ˢ Icc (-1) 1) ⊆ W ∧ IsOpen (σ '' (Ioo a b ×ˢ Ioo (-1) 1)) := by
  -- a Lebesgue number of the cover of the path by the domains of the charts
  have hopen : ∀ g : OpenPartialHomeomorph S ℂ,
      IsOpen {u : ℝ | u ∈ Icc a b → γ u ∈ g.source} := by
    intro g
    have h1 : IsClosed (Icc a b ∩ γ ⁻¹' g.sourceᶜ) :=
      hγ.preimage_isClosed_of_isClosed isClosed_Icc g.open_source.isClosed_compl
    have h2 : {u : ℝ | u ∈ Icc a b → γ u ∈ g.source} = (Icc a b ∩ γ ⁻¹' g.sourceᶜ)ᶜ := by
      ext u
      simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff, mem_preimage, not_and, not_not]
    rw [h2]
    exact h1.isOpen_compl
  obtain ⟨δ, hδ, hδs⟩ := lebesgue_number_lemma_of_metric (ι := ↥𝒜)
    (c := fun g => {u : ℝ | u ∈ Icc a b → γ u ∈ g.1.source}) isCompact_Icc
    (fun g => hopen g.1) (fun t ht => by
      obtain ⟨e, he, hte⟩ := hcov t ht
      exact mem_iUnion.2 ⟨⟨e, he⟩, fun _ => hte⟩)
  -- the last chart contains the path over a little more than `[b', b]`
  have hb'mem : b' ∈ {u : ℝ | u ∈ Icc a b → γ u ∈ eb.source} :=
    fun _ => hsb (mem_image_of_mem γ ⟨le_rfl, hbb'.le⟩)
  obtain ⟨ρ₀, hρ₀, hρ₀s⟩ := Metric.isOpen_iff.1 (hopen eb) b' hb'mem
  obtain ⟨ρ, hρ, hρρ₀, hρab⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < ρ₀ ∧ ρ < b' - a' :=
    ⟨min (ρ₀ / 2) ((b' - a') / 2), lt_min (half_pos hρ₀) (half_pos (sub_pos.2 hab)),
      (min_le_left _ _).trans_lt (half_lt_self hρ₀),
      (min_le_right _ _).trans_lt (half_lt_self (sub_pos.2 hab))⟩
  have hebs : γ '' Icc (b' - ρ) b ⊆ eb.source := by
    rintro _ ⟨u, hu, rfl⟩
    have hu1 := hu.1
    rcases le_total u b' with h1 | h1
    · refine hρ₀s (?_ : u ∈ Metric.ball b' ρ₀) ⟨?_, hu.2⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      · linarith
    · exact hsb (mem_image_of_mem γ ⟨h1, hu.2⟩)
  obtain ⟨cs, hcs⟩ : ∃ cs : ℝ, cs = b' - ρ / 2 := ⟨_, rfl⟩
  have ha'cs : a' < cs := by linarith
  have hcsb' : cs < b' := by linarith
  -- the number of steps
  obtain ⟨N, hN⟩ := exists_nat_gt ((cs - a') / δ)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg (sub_pos.2 ha'cs).le hδ.le) hN
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (cs - a') / N := ⟨_, rfl⟩
  have hs0 : 0 < s := by
    rw [hs]
    exact div_pos (sub_pos.2 ha'cs) hN0
  have hsδ : s < δ := by
    rw [hs, div_lt_iff₀ hN0]
    rw [div_lt_iff₀ hδ] at hN
    linarith
  have hNs : a' + N * s = cs := by
    rw [hs, mul_div_cancel₀ _ hN0.ne']
    ring
  have hstep : ∀ k : ℕ, k ≤ N → ∃ p : ℝ, a ≤ p ∧ p < a' + k * s ∧
      Reach γ a a' b ea 𝒜 W κ (a' + k * s) p := by
    intro k
    induction k with
    | zero =>
      intro _
      have h1 : a' + ((0 : ℕ) : ℝ) * s = a' := by simp
      rw [h1]
      exact ⟨a, le_rfl, haa', reach_first haa' (hab.le.trans hbb'.le) hγ hinj hK h𝒜 hea hsa hW
        (hγW (mem_image_of_mem γ ⟨le_rfl, hab.le⟩)) hκ⟩
    | succ k ih =>
      intro hk
      obtain ⟨p, hap, hpc, hR⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨c, hc⟩ : ∃ c : ℝ, c = a' + k * s := ⟨_, rfl⟩
      rw [← hc] at hpc hR
      have hc' : a' + ((k + 1 : ℕ) : ℝ) * s = c + s := by
        rw [hc]
        push_cast
        ring
      have ha'c : a' ≤ c := by
        rw [hc]
        exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hs0.le)
      have hcs' : c + s ≤ cs := by
        have h1 : ((k + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hk
        have h2 := mul_le_mul_of_nonneg_right h1 hs0.le
        rw [← hNs, ← hc']
        linarith
      rw [hc']
      have hcab : c ∈ Icc a b := ⟨haa'.le.trans ha'c, by linarith⟩
      obtain ⟨g, hg⟩ := hδs c hcab
      have hgs : γ '' Icc (max p (c - δ / 2)) (c + s) ⊆ g.1.source := by
        rintro _ ⟨u, hu, rfl⟩
        have h1 : c - δ / 2 ≤ u := (le_max_right _ _).trans hu.1
        have h2 : a ≤ u := (hap.trans (le_max_left _ _)).trans hu.1
        have h3 := hu.2
        refine hg (?_ : u ∈ Metric.ball c δ) ⟨h2, by linarith⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      obtain ⟨σ', κa', κ₂, hσ', hκa', hκa'κ, hbeada', hσ'W, hκ₂, -, hbead'⟩ :=
        reach_extend haa'.le hγ hinj hK h𝒜 hW hκ ha'c hR hap (le_max_left p (c - δ / 2))
          (max_lt hpc (by linarith)) (show c < c + s / 2 by linarith)
          (show c + s / 2 < c + s by linarith) (by linarith)
          (show c + s / 2 ≤ c + s by linarith) le_rfl g.2 hgs
          ((image_mono (Icc_subset_Icc ha'c (by linarith))).trans hγW)
      exact ⟨c + s / 2, by linarith, by linarith, σ', κa', g.1, κ₂, hσ', hκa', hκa'κ, hbeada',
        hσ'W, g.2, hκ₂, (image_mono (Icc_subset_Icc
          (max_le (by linarith) (by linarith)) le_rfl)).trans hgs, hbead'⟩
  -- the last step, into the chart `eb`
  obtain ⟨p, hap, hpc, hR⟩ := hstep N le_rfl
  rw [hNs] at hpc hR
  obtain ⟨σ', κa', κ₂, hσ', hκa', hκa'κ, hbeada', hσ'W, hκ₂, hκ₂κ, hbead'⟩ :=
    reach_extend haa'.le hγ hinj hK h𝒜 hW hκ ha'cs.le hR hap (le_max_left p (b' - ρ))
      (max_lt hpc (by linarith)) hcsb' hbb' le_rfl le_rfl hbb'.le heb
      ((image_mono (Icc_subset_Icc (le_max_right _ _) le_rfl)).trans hebs)
      ((image_mono (Icc_subset_Icc ha'cs.le le_rfl)).trans hγW)
  have hsub : Ioo a b ×ˢ Ioo (-1 : ℝ) 1 ⊆ Icc a b ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  exact ⟨κa', κ₂, hκa', hκa'κ, hκ₂, hκ₂κ, σ', hσ'.continuousOn, hσ'.injOn, hσ'.axis, hbeada',
    hbead', hσ'W, isOpen_image_of_continuousOn_of_injOn_prod (isOpen_Ioo.prod isOpen_Ioo)
      (hσ'.continuousOn.mono hsub) (hσ'.injOn.mono hsub) fun q hq => hσ'.chart q (hsub hq)⟩

end MarkedSurface
