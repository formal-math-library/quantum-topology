/-
Admissible families of flat charts along a path on an oriented surface.
-/
import Canon.Lemmas.Knot.ChartNormalChange
import Canon.Lemmas.MarkedSurface.Parallel.AxisSide
import Canon.Lemmas.MarkedSurface.Parallel.ChartSign
import Canon.Lemmas.MarkedSurface.Parallel.Strip
import Canon.Lemmas.MarkedSurface.SphereCharts
import Canon.Lemmas.Topology.OrientationPreserving

/-!
# Admissible families of flat charts

A collar of a curve `K` that is only topologically flat is built as a chain of rectangles in
*flat charts*, the charts with values in `ℂ` that carry `K` to the real axis.  The rectangles
must all have the same side up.  This file produces the family of charts in which this holds
along an injective path `γ` in `K` (`MarkedSurface.IsAdmissible`), from a sign `ε e p = ±1` of
every chart `e` at every point `p` of its domain which is locally constant and multiplicative:
the local sign of a change of charts is the product of the signs.  On an oriented surface such a
sign is the sign of a chart against the orientation.

The family consists of the flat charts in which the path runs to the right and whose sign is `1`
along the path.  Two of its charts have a change of charts of local sign `1` which increases
along the real axis, so it maps the upper side of the axis to the upper side
(`MarkedSurface.localSign_eq_one_iff_of_axis`).  A flat chart restricted to the preimage of a
small disc meets the path in one interval; changing the sign of the real part makes the path
run to the right, and changing the sign of the imaginary part, which is a complex conjugation,
changes the sign of the chart.

## Main statements

* `Complex.localSign_conj`: the complex conjugation has local sign `-1`.
* `MarkedSurface.exists_mem_nhds_forall_im_pos_of_localSign_eq_one`: two flat charts in which
  the path runs to the right, with a change of local sign `1`, have the same side up.
* `MarkedSurface.exists_mem_admissibleFamily_restrict`: every flat chart has a restriction in
  the family, up to the signs of the two coordinates.
* `MarkedSurface.mem_admissibleFamily_or_conj`: a flat chart with `K` connected in its domain,
  in which the path runs to the right, is in the family up to complex conjugation.
* `MarkedSurface.exists_isAdmissible_of_chartSign`: the family is admissible.
* `MarkedSurface.exists_isAdmissible`: an admissible family along an injective path on an
  oriented surface, with the sign of the charts against the orientation.

The definitions of this file are auxiliary constructions for its lemmas.
-/

open Set Topology Filter Metric

namespace Complex

/-- The complex conjugation has local sign `-1` at every point. -/
theorem localSign_conj (x : ℂ) : localSign (fun z => (starRingEnd ℂ) z) x = -1 := by
  unfold localSign
  rw [if_neg]
  exact not_isOrientationPreservingAt_conj (isOrientationPreservingAt_id x)

end Complex

namespace MarkedSurface

/-- The map `x + i y ↦ u x + i v y` of the plane, for two signs `u` and `v`, as a
homeomorphism. -/
noncomputable def axisFlip (u v : ℝ) (hu : u * u = 1) (hv : v * v = 1) : ℂ ≃ₜ ℂ where
  toFun z := ((u * z.re : ℝ) : ℂ) + ((v * z.im : ℝ) : ℂ) * Complex.I
  invFun z := ((u * z.re : ℝ) : ℂ) + ((v * z.im : ℝ) : ℂ) * Complex.I
  left_inv z := by
    apply Complex.ext
    · simp [← mul_assoc, hu]
    · simp [← mul_assoc, hv]
  right_inv z := by
    apply Complex.ext
    · simp [← mul_assoc, hu]
    · simp [← mul_assoc, hv]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem axisFlip_apply (u v : ℝ) (hu : u * u = 1) (hv : v * v = 1) (z : ℂ) :
    axisFlip u v hu hv z = ((u * z.re : ℝ) : ℂ) + ((v * z.im : ℝ) : ℂ) * Complex.I := rfl

theorem axisFlip_symm_apply (u v : ℝ) (hu : u * u = 1) (hv : v * v = 1) (z : ℂ) :
    (axisFlip u v hu hv).symm z = ((u * z.re : ℝ) : ℂ) + ((v * z.im : ℝ) : ℂ) * Complex.I := rfl

theorem axisFlip_apply_re (u v : ℝ) (hu : u * u = 1) (hv : v * v = 1) (z : ℂ) :
    (axisFlip u v hu hv z).re = u * z.re := by simp [axisFlip_apply]

theorem axisFlip_apply_im (u v : ℝ) (hu : u * u = 1) (hv : v * v = 1) (z : ℂ) :
    (axisFlip u v hu hv z).im = v * z.im := by simp [axisFlip_apply]

variable {S : Type*} [TopologicalSpace S]

/-- A function that is locally constant at the points of a set `U` is constant on every
preconnected subset of `U`. -/
theorem eq_of_isPreconnected_of_eventually_eq {α : Type*} {f : S → α} {U T : Set S}
    (hloc : ∀ p ∈ U, ∀ᶠ q in 𝓝 p, f q = f p) (hT : IsPreconnected T) (hTU : T ⊆ U) {p q : S}
    (hp : p ∈ T) (hq : q ∈ T) : f p = f q := by
  refine hT.induction₂ (fun a b => f a = f b) (fun a ha => ?_)
    (fun a b c _ _ _ h1 h2 => h1.trans h2) (fun a b _ _ h => h.symm) hp hq
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hloc a (hTU ha))] with b hb
  exact hb.symm

/-- Around a parameter `t` of a path on a nondegenerate interval `[a, b]` there is a
nondegenerate subinterval, a neighbourhood of `t` in `[a, b]`, that the path maps into a given
neighbourhood of its point at `t`. -/
theorem exists_Icc_image_subset_of_mem_nhds {γ : ℝ → S} {a b t : ℝ} (hab : a < b)
    (hγ : ContinuousOn γ (Icc a b)) (ht : t ∈ Icc a b) {V : Set S} (hV : V ∈ 𝓝 (γ t)) :
    ∃ s₁ s₂ δ : ℝ, a ≤ s₁ ∧ s₁ < s₂ ∧ s₂ ≤ b ∧ t ∈ Icc s₁ s₂ ∧ γ '' Icc s₁ s₂ ⊆ V ∧ 0 < δ ∧
      ∀ s ∈ Icc a b, s ∈ Ioo (t - δ) (t + δ) → s ∈ Icc s₁ s₂ := by
  have h1 : γ ⁻¹' V ∈ 𝓝[Icc a b] t := hγ t ht hV
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h1
  refine ⟨max a (t - δ / 2), min b (t + δ / 2), δ / 2, le_max_left _ _, ?_, min_le_left _ _,
    ⟨max_le ht.1 (by linarith), le_min ht.2 (by linarith)⟩, ?_, by linarith, ?_⟩
  · rcases max_cases a (t - δ / 2) with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
      rcases min_cases b (t + δ / 2) with ⟨k, k'⟩ | ⟨k, k'⟩ <;> rw [h, k] <;>
      linarith [ht.1, ht.2]
  · rintro _ ⟨s, hs, rfl⟩
    have hs1 : a ≤ s := (le_max_left _ _).trans hs.1
    have hs2 : s ≤ b := hs.2.trans (min_le_left _ _)
    have hs3 : t - δ / 2 ≤ s := (le_max_right _ _).trans hs.1
    have hs4 : s ≤ t + δ / 2 := hs.2.trans (min_le_right _ _)
    refine hsub ⟨?_, hs1, hs2⟩
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  · intro s hs hs'
    exact ⟨max_le hs.1 hs'.1.le, le_min hs.2 hs'.2.le⟩

/-- The restriction of a chart `e` to the preimage of an open set `B` of the plane, followed by
the map `x + i y ↦ u x + i v y`. -/
noncomputable def flipRestr (e : OpenPartialHomeomorph S ℂ) (B : Set ℂ) (hB : IsOpen B)
    (u v : ℝ) (hu : u * u = 1) (hv : v * v = 1) : OpenPartialHomeomorph S ℂ :=
  (e.trans (OpenPartialHomeomorph.ofSet B hB)).transHomeomorph (axisFlip u v hu hv)

section flipRestr

variable (e : OpenPartialHomeomorph S ℂ) (B : Set ℂ) (hB : IsOpen B) (u v : ℝ) (hu : u * u = 1)
  (hv : v * v = 1)

theorem flipRestr_source : (flipRestr e B hB u v hu hv).source = e.source ∩ e ⁻¹' B := by
  simp [flipRestr]

theorem flipRestr_target :
    (flipRestr e B hB u v hu hv).target = (axisFlip u v hu hv).symm ⁻¹' (B ∩ e.target) := by
  simp [flipRestr]

theorem flipRestr_apply (q : S) :
    flipRestr e B hB u v hu hv q = axisFlip u v hu hv (e q) := rfl

theorem flipRestr_symm_apply (w : ℂ) :
    (flipRestr e B hB u v hu hv).symm w = e.symm ((axisFlip u v hu hv).symm w) := rfl

/-- A restricted and flipped chart carries to the real axis what the chart does. -/
theorem flipRestr_mem_iff {K : Set S} (he : ∀ q ∈ e.source, (q ∈ K ↔ (e q).im = 0)) (q : S)
    (hq : q ∈ (flipRestr e B hB u v hu hv).source) :
    q ∈ K ↔ (flipRestr e B hB u v hu hv q).im = 0 := by
  rw [flipRestr_source] at hq
  rw [flipRestr_apply, axisFlip_apply_im, he q hq.1]
  have hv0 : v ≠ 0 := fun h => by rw [h, mul_zero] at hv; exact zero_ne_one hv
  exact ⟨fun h => by rw [h, mul_zero], fun h => (mul_eq_zero.1 h).resolve_left hv0⟩

/-- The two restricted charts with opposite second sign differ by the complex conjugation. -/
theorem flipRestr_neg_symm_apply (hv' : -v * -v = 1) (w : ℂ)
    (hw : w ∈ (flipRestr e B hB u v hu hv).target) :
    flipRestr e B hB u (-v) hu hv' ((flipRestr e B hB u v hu hv).symm w) =
      (starRingEnd ℂ) w := by
  rw [flipRestr_target] at hw
  rw [flipRestr_apply, flipRestr_symm_apply, e.right_inv hw.2, axisFlip_symm_apply,
    axisFlip_apply]
  apply Complex.ext
  · simp [← mul_assoc, hu]
  · simp [← mul_assoc, hv]

end flipRestr

/-- **Two flat charts with the same sign have the same side up.**  Let `e` and `e'` be charts
that carry `K` to the real axis, in both of which the path `γ` runs to the right, and let the
change of charts have local sign `1` at a point `γ t` of the path.  Then near that point `e'`
maps the upper side of `e` to its own upper side. -/
theorem exists_mem_nhds_forall_im_pos_of_localSign_eq_one
    {K : Set S} {γ : ℝ → S} {a b : ℝ} (hab : a < b) (hγ : ContinuousOn γ (Icc a b))
    (hK : γ '' Icc a b ⊆ K) {e e' : OpenPartialHomeomorph S ℂ}
    (he : ∀ q ∈ e.source, (q ∈ K ↔ (e q).im = 0))
    (he' : ∀ q ∈ e'.source, (q ∈ K ↔ (e' q).im = 0))
    (hdir : ∀ s t : ℝ, a ≤ s → s < t → t ≤ b → γ '' Icc s t ⊆ e.source →
      (e (γ s)).re < (e (γ t)).re)
    (hdir' : ∀ s t : ℝ, a ≤ s → s < t → t ≤ b → γ '' Icc s t ⊆ e'.source →
      (e' (γ s)).re < (e' (γ t)).re)
    {t : ℝ} (ht : t ∈ Icc a b) (hte : γ t ∈ e.source) (hte' : γ t ∈ e'.source)
    (hsgn : Complex.localSign (fun w => e' (e.symm w)) (e (γ t)) = 1) :
    ∃ U ∈ 𝓝 (γ t), ∀ q ∈ U, q ∈ e.source → q ∈ e'.source → 0 < (e q).im → 0 < (e' q).im := by
  have hx0 : (e (γ t)).im = 0 := (he _ hte).1 (hK (mem_image_of_mem γ ht))
  -- a disc around `e (γ t)` inside the domain of the change of charts
  have hU₀ : IsOpen (e.target ∩ e.symm ⁻¹' e'.source) :=
    e.symm.isOpen_inter_preimage e'.open_source
  have hxU₀ : e (γ t) ∈ e.target ∩ e.symm ⁻¹' e'.source :=
    ⟨e.map_source hte, by rw [mem_preimage, e.left_inv hte]; exact hte'⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU₀ _ hxU₀
  have hgc : ContinuousOn (fun w => e' (e.symm w)) (ball (e (γ t)) r) :=
    e'.continuousOn.comp (e.continuousOn_symm.mono fun w hw => (hball hw).1)
      fun w hw => (hball hw).2
  have hgi : InjOn (fun w => e' (e.symm w)) (ball (e (γ t)) r) := by
    intro w hw w' hw' h
    exact e.symm.injOn (hball hw).1 (hball hw').1 (e'.injOn (hball hw).2 (hball hw').2 h)
  have haxis : ∀ z ∈ ball (e (γ t)) r, (e' (e.symm z)).im = 0 ↔ z.im = 0 := by
    intro z hz
    have h2 := he (e.symm z) (e.map_target (hball hz).1)
    rw [e.right_inv (hball hz).1] at h2
    exact (he' (e.symm z) (hball hz).2).symm.trans h2
  -- two points of the path in the disc
  have hV : e.source ∩ e ⁻¹' ball (e (γ t)) r ∈ 𝓝 (γ t) :=
    inter_mem (e.open_source.mem_nhds hte)
      ((e.continuousAt hte).preimage_mem_nhds (ball_mem_nhds _ hr))
  obtain ⟨s₁, s₂, -, hs₁, hs₁₂, hs₂, -, hsV, -, -⟩ :=
    exists_Icc_image_subset_of_mem_nhds hab hγ ht hV
  have hq₁ := hsV (mem_image_of_mem γ (left_mem_Icc.2 hs₁₂.le))
  have hq₂ := hsV (mem_image_of_mem γ (right_mem_Icc.2 hs₁₂.le))
  have hsV' : γ '' Icc s₁ s₂ ⊆ e'.source := fun q hq => by
    have h2 := (hball (hsV hq).2).2
    rwa [mem_preimage, e.left_inv (hsV hq).1] at h2
  have hd := hdir s₁ s₂ hs₁ hs₁₂ hs₂ (hsV.trans inter_subset_left)
  have hd' := hdir' s₁ s₂ hs₁ hs₁₂ hs₂ hsV'
  have him₁ : (e (γ s₁)).im = 0 :=
    (he _ hq₁.1).1 (hK (mem_image_of_mem γ ⟨hs₁, hs₁₂.le.trans hs₂⟩))
  have him₂ : (e (γ s₂)).im = 0 :=
    (he _ hq₂.1).1 (hK (mem_image_of_mem γ ⟨hs₁.trans hs₁₂.le, hs₂⟩))
  -- the change of charts increases along the real points of the disc
  have hmem : ∀ ξ : ℝ, ξ ∈ Ioo ((e (γ t)).re - r) ((e (γ t)).re + r) ↔
      (ξ : ℂ) ∈ ball (e (γ t)) r := by
    intro ξ
    have hsub : (ξ : ℂ) - e (γ t) = ((ξ - (e (γ t)).re : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simp [hx0])
    rw [mem_ball, dist_eq_norm, hsub, Complex.norm_real, Real.norm_eq_abs, abs_lt, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hreal : ∀ z : ℂ, z.im = 0 → z = ((z.re : ℝ) : ℂ) := fun z hz =>
    Complex.ext (by simp) (by simp [hz])
  have hhc : ContinuousOn (fun ξ : ℝ => (e' (e.symm (ξ : ℂ))).re)
      (Ioo ((e (γ t)).re - r) ((e (γ t)).re + r)) :=
    Complex.continuous_re.comp_continuousOn
      (hgc.comp Complex.continuous_ofReal.continuousOn fun ξ hξ => (hmem ξ).1 hξ)
  have hhi : InjOn (fun ξ : ℝ => (e' (e.symm (ξ : ℂ))).re)
      (Ioo ((e (γ t)).re - r) ((e (γ t)).re + r)) := by
    intro ξ hξ ξ' hξ' hh
    have h1 : e' (e.symm (ξ : ℂ)) = e' (e.symm (ξ' : ℂ)) :=
      Complex.ext hh (by
        rw [(haxis _ ((hmem ξ).1 hξ)).2 (Complex.ofReal_im ξ),
          (haxis _ ((hmem ξ').1 hξ')).2 (Complex.ofReal_im ξ')])
    exact Complex.ofReal_injective (hgi ((hmem ξ).1 hξ) ((hmem ξ').1 hξ') h1)
  have hξ₁ : (e (γ s₁)).re ∈ Ioo ((e (γ t)).re - r) ((e (γ t)).re + r) := by
    rw [hmem, ← hreal _ him₁]
    exact hq₁.2
  have hξ₂ : (e (γ s₂)).re ∈ Ioo ((e (γ t)).re - r) ((e (γ t)).re + r) := by
    rw [hmem, ← hreal _ him₂]
    exact hq₂.2
  have hmono : ∀ z ∈ ball (e (γ t)) r, ∀ w ∈ ball (e (γ t)) r, z.im = 0 → w.im = 0 →
      z.re < w.re → (e' (e.symm z)).re < (e' (e.symm w)).re := by
    rcases hhc.strictMonoOn_of_injOn_Ioo (by linarith) hhi with hm | ha
    · intro z hz w hw hz0 hw0 hzw
      have h1 := hm ((hmem z.re).2 (hreal z hz0 ▸ hz)) ((hmem w.re).2 (hreal w hw0 ▸ hw)) hzw
      simp only at h1
      rwa [← hreal z hz0, ← hreal w hw0] at h1
    · exfalso
      have h1 := ha hξ₁ hξ₂ hd
      simp only at h1
      rw [← hreal _ him₁, ← hreal _ him₂, e.left_inv hq₁.1, e.left_inv hq₂.1] at h1
      exact lt_asymm h1 hd'
  obtain ⟨r', hr', hup⟩ :=
    (localSign_eq_one_iff_of_axis isOpen_ball hgc hgi (mem_ball_self hr) hx0 haxis hmono).1 hsgn
  refine ⟨e.source ∩ e ⁻¹' (ball (e (γ t)) r' ∩ ball (e (γ t)) r),
    inter_mem (e.open_source.mem_nhds hte) ((e.continuousAt hte).preimage_mem_nhds
      (inter_mem (ball_mem_nhds _ hr') (ball_mem_nhds _ hr))), ?_⟩
  rintro q ⟨hq, hq1, hq2⟩ - - hpos
  have h1 := hup (e q) hq1 hq2 hpos
  rwa [e.left_inv hq] at h1

/-- The charts that carry `K` to the real axis, in which the path `γ` runs to the right on
`[a, b]`, and whose sign `ε` is `1` at the points of the path. -/
def admissibleFamily (ε : OpenPartialHomeomorph S ℂ → S → ℝ) (K : Set S) (γ : ℝ → S)
    (a b : ℝ) : Set (OpenPartialHomeomorph S ℂ) :=
  {e | e '' (K ∩ e.source) = {w : ℂ | w.im = 0} ∩ e.target ∧
    (∀ s t : ℝ, a ≤ s → s < t → t ≤ b → γ '' Icc s t ⊆ e.source →
      (e (γ s)).re < (e (γ t)).re) ∧
    ∀ t ∈ Icc a b, γ t ∈ e.source → ε e (γ t) = 1}

section ChartSign

variable {ε : OpenPartialHomeomorph S ℂ → S → ℝ}
  (hε₁ : ∀ e p, p ∈ e.source → ε e p = 1 ∨ ε e p = -1)
  (hε₂ : ∀ e e' p, p ∈ e.source → p ∈ e'.source →
    Complex.localSign (fun w => e' (e.symm w)) (e p) = ε e' p * ε e p)
  (hε₃ : ∀ e p, p ∈ e.source → ∀ᶠ q in 𝓝 p, ε e q = ε e p)

include hε₁ hε₂ in
/-- Following a chart by the complex conjugation changes its sign. -/
theorem chartSign_eq_neg_of_conj {c c' : OpenPartialHomeomorph S ℂ} {p : S} (hp : p ∈ c.source)
    (hp' : p ∈ c'.source) (hcc' : ∀ w ∈ c.target, c' (c.symm w) = (starRingEnd ℂ) w) :
    ε c' p = -ε c p := by
  have h1 := hε₂ c c' p hp hp'
  have h2 : (fun w => c' (c.symm w)) =ᶠ[𝓝 (c p)] fun w => (starRingEnd ℂ) w :=
    Filter.eventuallyEq_of_mem (c.open_target.mem_nhds (c.map_source hp)) hcc'
  rw [Complex.localSign_congr h2, Complex.localSign_conj] at h1
  have hsq : ε c p * ε c p = 1 := by rcases hε₁ c p hp with h | h <;> norm_num [h]
  calc ε c' p = ε c' p * ε c p * ε c p := by rw [mul_assoc, hsq, mul_one]
    _ = -ε c p := by rw [← h1]; ring

include hε₁ hε₂ hε₃ in
/-- **Restrictions of flat charts in the admissible family.**  Around a point of the path, every
chart that carries `K` to the real axis has a restriction which, after a change of the signs of
the two coordinates, belongs to the family `admissibleFamily ε K γ a b`. -/
theorem exists_mem_admissibleFamily_restrict [T2Space S] {K : Set S} {γ : ℝ → S} {a b : ℝ}
    (hab : a < b) (hγ : ContinuousOn γ (Icc a b)) (hinj : InjOn γ (Icc a b))
    (hK : γ '' Icc a b ⊆ K) {e : OpenPartialHomeomorph S ℂ}
    (he : e '' (K ∩ e.source) = {w : ℂ | w.im = 0} ∩ e.target) {t : ℝ} (ht : t ∈ Icc a b)
    (hte : γ t ∈ e.source) :
    ∃ e' ∈ admissibleFamily ε K γ a b, γ t ∈ e'.source ∧ e'.source ⊆ e.source ∧
      ∃ u v : ℝ, (u = 1 ∨ u = -1) ∧ (v = 1 ∨ v = -1) ∧ ∀ q ∈ e'.source,
        e' q = ((u * (e q).re : ℝ) : ℂ) + ((v * (e q).im : ℝ) : ℂ) * Complex.I := by
  have he' : ∀ q ∈ e.source, (q ∈ K ↔ (e q).im = 0) := (image_inter_source_eq_iff e).1 he
  -- a parameter interval round `t` that the path maps into the domain of the chart
  obtain ⟨s₁, s₂, δ, hs₁, hs₁₂, hs₂, -, hsV, hδ, hnb⟩ :=
    exists_Icc_image_subset_of_mem_nhds hab hγ ht (e.open_source.mem_nhds hte)
  have hsub : Icc s₁ s₂ ⊆ Icc a b := Icc_subset_Icc hs₁ hs₂
  have hφc : ContinuousOn (fun s => (e (γ s)).re) (Icc s₁ s₂) :=
    Complex.continuous_re.comp_continuousOn
      (e.continuousOn.comp (hγ.mono hsub) fun s hs => hsV (mem_image_of_mem γ hs))
  have hφi : InjOn (fun s => (e (γ s)).re) (Icc s₁ s₂) := by
    intro s hs s' hs' h
    have hq := hsV (mem_image_of_mem γ hs)
    have hq' := hsV (mem_image_of_mem γ hs')
    have h0 : (e (γ s)).im = 0 := (he' _ hq).1 (hK (mem_image_of_mem γ (hsub hs)))
    have h0' : (e (γ s')).im = 0 := (he' _ hq').1 (hK (mem_image_of_mem γ (hsub hs')))
    exact hinj (hsub hs) (hsub hs') (e.injOn hq hq' (Complex.ext h (h0.trans h0'.symm)))
  -- the sign of the first coordinate that makes the path run to the right
  obtain ⟨u, hu, hmono⟩ : ∃ u : ℝ, (u = 1 ∨ u = -1) ∧
      StrictMonoOn (fun s => u * (e (γ s)).re) (Icc s₁ s₂) := by
    rcases hφc.strictMonoOn_of_injOn_Icc' hs₁₂.le hφi with h | h
    · exact ⟨1, Or.inl rfl, fun s hs s' hs' hss' => by simpa using h hs hs' hss'⟩
    · refine ⟨-1, Or.inr rfl, fun s hs s' hs' hss' => ?_⟩
      have h1 := h hs hs' hss'
      simp only at h1 ⊢
      linarith
  have huu : u * u = 1 := by rcases hu with rfl | rfl <;> norm_num
  -- a disc round `e (γ t)` off the other points of the path
  have hCc : IsClosed (γ '' (Icc a b \ Ioo (t - δ) (t + δ))) :=
    ((isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn (hγ.mono sdiff_subset)).isClosed
  have hpC : γ t ∉ γ '' (Icc a b \ Ioo (t - δ) (t + δ)) := by
    rintro ⟨s, ⟨hs, hsn⟩, hsp⟩
    obtain rfl := hinj hs ht hsp
    exact hsn ⟨by linarith, by linarith⟩
  have hO : IsOpen (e.target ∩ e.symm ⁻¹' (γ '' (Icc a b \ Ioo (t - δ) (t + δ)))ᶜ) :=
    e.symm.isOpen_inter_preimage hCc.isOpen_compl
  have hxO : e (γ t) ∈ e.target ∩ e.symm ⁻¹' (γ '' (Icc a b \ Ioo (t - δ) (t + δ)))ᶜ :=
    ⟨e.map_source hte, by rw [mem_preimage, e.left_inv hte]; exact hpC⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO _ hxO
  have hpar : ∀ s ∈ Icc a b, γ s ∈ e.source → e (γ s) ∈ ball (e (γ t)) r → s ∈ Icc s₁ s₂ := by
    intro s hs hsrc hsb
    refine hnb s hs ?_
    by_contra hsn
    have h1 := (hball hsb).2
    rw [mem_preimage, e.left_inv hsrc] at h1
    exact h1 ⟨s, ⟨hs, hsn⟩, rfl⟩
  -- the restricted charts, for both signs of the second coordinate
  have h11 : (1 : ℝ) * 1 = 1 := one_mul 1
  have hnn : (-1 : ℝ) * -1 = 1 := by norm_num
  have hsrc : ∀ (v : ℝ) (hv : v * v = 1),
      (flipRestr e (ball (e (γ t)) r) isOpen_ball u v huu hv).source =
        e.source ∩ e ⁻¹' ball (e (γ t)) r := fun v hv => flipRestr_source _ _ _ _ _ _ _
  have hmemsrc : ∀ (v : ℝ) (hv : v * v = 1),
      γ t ∈ (flipRestr e (ball (e (γ t)) r) isOpen_ball u v huu hv).source := fun v hv => by
    rw [hsrc]
    exact ⟨hte, mem_ball_self hr⟩
  -- their domain is connected
  have hconn : IsPreconnected (e.source ∩ e ⁻¹' ball (e (γ t)) r) := by
    have h1 : e.source ∩ e ⁻¹' ball (e (γ t)) r = e.symm '' ball (e (γ t)) r := by
      ext q
      constructor
      · rintro ⟨hq, hqb⟩
        exact ⟨e q, hqb, e.left_inv hq⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨e.map_target (hball hw).1, by rwa [mem_preimage, e.right_inv (hball hw).1]⟩
    rw [h1]
    exact (convex_ball _ _).isPreconnected.image _
      (e.continuousOn_symm.mono fun w hw => (hball hw).1)
  -- flatness and direction, for both signs
  have hflat : ∀ (v : ℝ) (hv : v * v = 1),
      flipRestr e (ball (e (γ t)) r) isOpen_ball u v huu hv ''
          (K ∩ (flipRestr e (ball (e (γ t)) r) isOpen_ball u v huu hv).source) =
        {w : ℂ | w.im = 0} ∩ (flipRestr e (ball (e (γ t)) r) isOpen_ball u v huu hv).target :=
    fun v hv => (image_inter_source_eq_iff _).2 (flipRestr_mem_iff e _ _ u v huu hv he')
  have hdir : ∀ (v : ℝ) (hv : v * v = 1) (s s' : ℝ), a ≤ s → s < s' → s' ≤ b →
      γ '' Icc s s' ⊆ (flipRestr e (ball (e (γ t)) r) isOpen_ball u v huu hv).source →
      (flipRestr e (ball (e (γ t)) r) isOpen_ball u v huu hv (γ s)).re <
        (flipRestr e (ball (e (γ t)) r) isOpen_ball u v huu hv (γ s')).re := by
    intro v hv s s' has hss' hs'b himg
    rw [hsrc] at himg
    have h1 := himg (mem_image_of_mem γ (left_mem_Icc.2 hss'.le))
    have h2 := himg (mem_image_of_mem γ (right_mem_Icc.2 hss'.le))
    rw [flipRestr_apply, flipRestr_apply, axisFlip_apply_re, axisFlip_apply_re]
    exact hmono (hpar s ⟨has, hss'.le.trans hs'b⟩ h1.1 h1.2)
      (hpar s' ⟨has.trans hss'.le, hs'b⟩ h2.1 h2.2) hss'
  -- one of the two has sign `1` at `γ t`, hence along the path
  obtain ⟨v, hv, hvv, hsgn⟩ : ∃ (v : ℝ) (_ : v = 1 ∨ v = -1) (hvv : v * v = 1),
      ε (flipRestr e (ball (e (γ t)) r) isOpen_ball u v huu hvv) (γ t) = 1 := by
    rcases hε₁ _ _ (hmemsrc 1 h11) with h | h
    · exact ⟨1, Or.inl rfl, h11, h⟩
    · refine ⟨-1, Or.inr rfl, hnn, ?_⟩
      have h2 := chartSign_eq_neg_of_conj hε₁ hε₂ (hmemsrc 1 h11) (hmemsrc (-1) hnn)
        (flipRestr_neg_symm_apply e _ isOpen_ball u 1 huu h11 hnn)
      rw [h2, h, neg_neg]
  refine ⟨flipRestr e (ball (e (γ t)) r) isOpen_ball u v huu hvv,
    ⟨hflat v hvv, hdir v hvv, fun s hs hsγ => ?_⟩, hmemsrc v hvv, ?_, u, v, hu, hv, fun q _ => ?_⟩
  · rw [← hsgn]
    refine eq_of_isPreconnected_of_eventually_eq
      (U := (flipRestr e (ball (e (γ t)) r) isOpen_ball u v huu hvv).source)
      (fun p hp => hε₃ _ p hp) hconn (hsrc v hvv).ge ?_ ?_
    · exact (hsrc v hvv).le hsγ
    · exact (hsrc v hvv).le (hmemsrc v hvv)
  · rw [hsrc]
    exact inter_subset_left
  · rw [flipRestr_apply, axisFlip_apply]

include hε₁ hε₂ hε₃ in
/-- **Flat charts in the admissible family.**  A chart that carries `K` to the real axis, with
`K` connected in its domain, in which the path runs to the right, belongs to the family
`admissibleFamily ε K γ a b` itself or after complex conjugation. -/
theorem mem_admissibleFamily_or_conj {K : Set S} {γ : ℝ → S} {a b : ℝ} (hK : γ '' Icc a b ⊆ K)
    {e : OpenPartialHomeomorph S ℂ}
    (he : e '' (K ∩ e.source) = {w : ℂ | w.im = 0} ∩ e.target)
    (hpre : IsPreconnected (K ∩ e.source))
    (hdir : ∀ s t : ℝ, a ≤ s → s < t → t ≤ b → γ '' Icc s t ⊆ e.source →
      (e (γ s)).re < (e (γ t)).re) :
    e ∈ admissibleFamily ε K γ a b ∨
      e.transHomeomorph Complex.conjLIE.toHomeomorph ∈ admissibleFamily ε K γ a b := by
  by_cases h : ∀ t ∈ Icc a b, γ t ∈ e.source → ε e (γ t) = 1
  · exact Or.inl ⟨he, hdir, h⟩
  · right
    push Not at h
    obtain ⟨t₀, ht₀, ht₀e, hne⟩ := h
    have hneg : ε e (γ t₀) = -1 := (hε₁ e _ ht₀e).resolve_left hne
    have he' := (image_inter_source_eq_iff e).1 he
    refine ⟨(image_inter_source_eq_iff _).2 fun q hq => ?_, fun s t has hst htb himg => ?_,
      fun t ht hte => ?_⟩
    · change q ∈ K ↔ ((starRingEnd ℂ) (e q)).im = 0
      rw [Complex.conj_im, neg_eq_zero]
      exact he' q hq
    · change ((starRingEnd ℂ) (e (γ s))).re < ((starRingEnd ℂ) (e (γ t))).re
      rw [Complex.conj_re, Complex.conj_re]
      exact hdir s t has hst htb himg
    · have hconst : ε e (γ t) = -1 := by
        rw [← hneg]
        exact eq_of_isPreconnected_of_eventually_eq (fun p hp => hε₃ e p hp) hpre
          inter_subset_right ⟨hK (mem_image_of_mem γ ht), hte⟩
          ⟨hK (mem_image_of_mem γ ht₀), ht₀e⟩
      have h2 := chartSign_eq_neg_of_conj hε₁ hε₂ (c := e)
        (c' := e.transHomeomorph Complex.conjLIE.toHomeomorph) hte hte fun w hw => by
          change (starRingEnd ℂ) (e (e.symm w)) = _
          rw [e.right_inv hw]
      rw [h2, hconst, neg_neg]

include hε₁ hε₂ hε₃ in
/-- **The admissible family of an oriented surface**, from the signs of the charts.  Let `ε`
give every chart with values in `ℂ` a sign `±1` at the points of its domain, locally constant,
such that the local sign of a change of charts is the product of the signs.  Along an injective
path in `K` on a nondegenerate interval, the charts that carry `K` to the real axis, in which
the path runs to the right and whose sign is `1` along the path, form an admissible family; it
contains a restriction of every chart that carries `K` to the real axis, up to the signs of the
two coordinates, and every such chart with `K` connected in its domain in which the path runs
to the right, up to complex conjugation. -/
theorem exists_isAdmissible_of_chartSign [T2Space S]
    {K : Set S} {γ : ℝ → S} {a b : ℝ} (hab : a < b) (hγ : ContinuousOn γ (Icc a b))
    (hinj : InjOn γ (Icc a b)) (hK : γ '' Icc a b ⊆ K) :
    ∃ 𝒜 : Set (OpenPartialHomeomorph S ℂ), IsAdmissible K γ a b 𝒜 ∧
      (∀ e : OpenPartialHomeomorph S ℂ, e '' (K ∩ e.source) = {w : ℂ | w.im = 0} ∩ e.target →
        ∀ t ∈ Icc a b, γ t ∈ e.source → ∃ e' ∈ 𝒜, γ t ∈ e'.source ∧ e'.source ⊆ e.source ∧
          ∃ u v : ℝ, (u = 1 ∨ u = -1) ∧ (v = 1 ∨ v = -1) ∧ ∀ q ∈ e'.source,
            e' q = ((u * (e q).re : ℝ) : ℂ) + ((v * (e q).im : ℝ) : ℂ) * Complex.I) ∧
      ∀ e : OpenPartialHomeomorph S ℂ, e '' (K ∩ e.source) = {w : ℂ | w.im = 0} ∩ e.target →
        IsPreconnected (K ∩ e.source) →
        (∀ s t : ℝ, a ≤ s → s < t → t ≤ b → γ '' Icc s t ⊆ e.source →
          (e (γ s)).re < (e (γ t)).re) →
        e ∈ 𝒜 ∨ e.transHomeomorph Complex.conjLIE.toHomeomorph ∈ 𝒜 := by
  refine ⟨admissibleFamily ε K γ a b, ⟨fun e he => he.1, fun e he => he.2.1, ?_⟩,
    fun e he t ht hte => exists_mem_admissibleFamily_restrict hε₁ hε₂ hε₃ hab hγ hinj hK he ht hte,
    fun e he hpre hdir => mem_admissibleFamily_or_conj hε₁ hε₂ hε₃ hK he hpre hdir⟩
  intro e he e' he' t ht hte hte'
  refine exists_mem_nhds_forall_im_pos_of_localSign_eq_one hab hγ hK
    ((image_inter_source_eq_iff e).1 he.1) ((image_inter_source_eq_iff e').1 he'.1) he.2.1
    he'.2.1 ht hte hte' ?_
  rw [hε₂ e e' _ hte hte', he.2.2 t ht hte, he'.2.2 t ht hte', mul_one]

end ChartSign

section Oriented

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [T2Space S] [ChartedSpace H S] [IsManifold I 1 S]

/-- **An admissible family of charts along a path on an oriented surface.**  Along an injective
path in a set `K` of an oriented surface, on a nondegenerate interval, there is an admissible
family of charts which contains a restriction of every chart that carries `K` to the real axis,
around every point of the path in its domain and up to the signs of the two coordinates, and
which contains every such chart with `K` connected in its domain in which the path runs to the
right, up to complex conjugation. -/
theorem exists_isAdmissible (o : Manifold.Orientation I S) (hE : Module.finrank ℝ E = 2)
    {K : Set S} {γ : ℝ → S} {a b : ℝ} (hab : a < b) (hγ : ContinuousOn γ (Icc a b))
    (hinj : InjOn γ (Icc a b)) (hK : γ '' Icc a b ⊆ K) :
    ∃ 𝒜 : Set (OpenPartialHomeomorph S ℂ), IsAdmissible K γ a b 𝒜 ∧
      (∀ e : OpenPartialHomeomorph S ℂ, e '' (K ∩ e.source) = {w : ℂ | w.im = 0} ∩ e.target →
        ∀ t ∈ Icc a b, γ t ∈ e.source → ∃ e' ∈ 𝒜, γ t ∈ e'.source ∧ e'.source ⊆ e.source ∧
          ∃ u v : ℝ, (u = 1 ∨ u = -1) ∧ (v = 1 ∨ v = -1) ∧ ∀ q ∈ e'.source,
            e' q = ((u * (e q).re : ℝ) : ℂ) + ((v * (e q).im : ℝ) : ℂ) * Complex.I) ∧
      ∀ e : OpenPartialHomeomorph S ℂ, e '' (K ∩ e.source) = {w : ℂ | w.im = 0} ∩ e.target →
        IsPreconnected (K ∩ e.source) →
        (∀ s t : ℝ, a ≤ s → s < t → t ≤ b → γ '' Icc s t ⊆ e.source →
          (e (γ s)).re < (e (γ t)).re) →
        e ∈ 𝒜 ∨ e.transHomeomorph Complex.conjLIE.toHomeomorph ∈ 𝒜 := by
  obtain ⟨ε, hε₁, hε₂, hε₃⟩ := exists_chartSign o hE
  exact exists_isAdmissible_of_chartSign hε₁ hε₂ hε₃ hab hγ hinj hK

end Oriented

end MarkedSurface
