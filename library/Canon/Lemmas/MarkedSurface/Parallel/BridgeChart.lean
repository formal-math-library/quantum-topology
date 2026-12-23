/-
The bridge between two strips on a surface, read in one chart.
-/
import Canon.Lemmas.MarkedSurface.Parallel.Strip
import Mathlib.Topology.Order.IntermediateValue

/-!
# The bridge between two strips in a chart

Two disjoint strips along a path on a surface, inside the domain of one chart in which the path
runs to the right along the real axis and the upper halves of the strips lie above the axis, are
strips in the plane when read in the chart.  A bridge between them in the plane is carried back
to the surface by the chart.

## Main results

* `MarkedSurface.isPlaneStrip_chart`: a strip on the surface read in a chart is a strip in the
  plane.
* `MarkedSurface.exists_bridge_of_chart_of_exists_bridge`: the bridge on the surface, from the
  bridge in the plane.
-/

open Set Topology

namespace MarkedSurface

/-! ### The affine change of the first coordinate -/

theorem image_affine_prod {p p' : ℝ} (h : p < p') (T : Set ℝ) :
    (fun q : ℝ × ℝ => (p + q.1 * (p' - p), q.2)) '' (Icc 0 1 ×ˢ T) = Icc p p' ×ˢ T := by
  ext ⟨t, y⟩
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, h'⟩
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    have h1 : 0 ≤ u * (p' - p) := mul_nonneg hu.1 (by linarith)
    have h2 : u * (p' - p) ≤ 1 * (p' - p) := mul_le_mul_of_nonneg_right hu.2 (by linarith)
    exact ⟨⟨by linarith, by linarith⟩, hv⟩
  · rintro ⟨ht, hy⟩
    have hpp : 0 < p' - p := by linarith
    refine ⟨((t - p) / (p' - p), y), ⟨⟨div_nonneg (by linarith [ht.1]) hpp.le,
      (div_le_one hpp).2 (by linarith [ht.2])⟩, hy⟩, ?_⟩
    simp only [Prod.mk.injEq, and_true]
    rw [div_mul_cancel₀ _ hpp.ne']
    ring

theorem image_affine_prod_zero (p p' : ℝ) (T : Set ℝ) :
    (fun q : ℝ × ℝ => (p + q.1 * (p' - p), q.2)) '' ({0} ×ˢ T) = {p} ×ˢ T := by
  ext ⟨t, y⟩
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, h'⟩
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    obtain rfl : u = 0 := hu
    exact ⟨by simp, hv⟩
  · rintro ⟨ht, hy⟩
    obtain rfl : t = p := ht
    exact ⟨(0, y), ⟨rfl, hy⟩, by simp⟩

theorem image_affine_prod_one (p p' : ℝ) (T : Set ℝ) :
    (fun q : ℝ × ℝ => (p + q.1 * (p' - p), q.2)) '' ({1} ×ˢ T) = {p'} ×ˢ T := by
  ext ⟨t, y⟩
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, h'⟩
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    obtain rfl : u = 1 := hu
    exact ⟨by simp, hv⟩
  · rintro ⟨ht, hy⟩
    obtain rfl : t = p' := ht
    exact ⟨(1, y), ⟨rfl, hy⟩, by simp⟩

variable {S : Type*} [TopologicalSpace S]

/-! ### Strips in a chart -/

/-- A strip along a path on a surface, inside the domain of a chart in which the path runs to
the right and the upper and the lower half of the strip lie above and below the real axis, is a
strip in the plane when read in the chart. -/
theorem isPlaneStrip_chart {γ : ℝ → S} {p p' : ℝ} (hpp : p < p')
    {e : OpenPartialHomeomorph S ℂ} {β : ℝ × ℝ → S}
    (hc : ContinuousOn β (Icc p p' ×ˢ Icc (-1) 1)) (hi : InjOn β (Icc p p' ×ˢ Icc (-1) 1))
    (hβγ : ∀ t ∈ Icc p p', β (t, 0) = γ t) (hs : β '' (Icc p p' ×ˢ Icc (-1) 1) ⊆ e.source)
    (hside : ∀ t ∈ Icc p p', ∀ y ∈ Icc (-1 : ℝ) 1,
      (0 < (e (β (t, y))).im ↔ 0 < y) ∧ ((e (β (t, y))).im < 0 ↔ y < 0))
    (hdir : StrictMonoOn (fun t : ℝ => (e (γ t)).re) (Icc p p')) :
    IsPlaneStrip fun q : ℝ × ℝ => e (β (p + q.1 * (p' - p), q.2)) := by
  have hmaps : MapsTo (fun q : ℝ × ℝ => (p + q.1 * (p' - p), q.2)) (Icc 0 1 ×ˢ Icc (-1) 1)
      (Icc p p' ×ˢ Icc (-1) 1) := fun q hq => by
    rw [← image_affine_prod hpp]
    exact mem_image_of_mem _ hq
  have hmaps' : ∀ t ∈ Icc (0 : ℝ) 1, p + t * (p' - p) ∈ Icc p p' := fun t ht =>
    (hmaps (x := (t, 0)) ⟨ht, ⟨by norm_num, by norm_num⟩⟩).1
  have hpp' : p' - p ≠ 0 := by linarith
  refine ⟨?_, ?_, fun t ht y hy => (hside _ (hmaps' t ht) y hy).1,
    fun t ht y hy => (hside _ (hmaps' t ht) y hy).2, ?_⟩
  · refine e.continuousOn.comp (hc.comp (by fun_prop) hmaps) fun q hq => ?_
    exact hs (mem_image_of_mem β (hmaps hq))
  · intro q hq q' hq' h
    have h1 := e.injOn (hs (mem_image_of_mem β (hmaps hq))) (hs (mem_image_of_mem β (hmaps hq'))) h
    have h2 := hi (hmaps hq) (hmaps hq') h1
    simp only [Prod.mk.injEq, add_right_inj] at h2
    exact Prod.ext (mul_right_cancel₀ hpp' h2.1) h2.2
  · intro t ht t' ht' htt'
    have h1 : p + t * (p' - p) < p + t' * (p' - p) := by
      have := mul_lt_mul_of_pos_right htt' (show 0 < p' - p by linarith)
      linarith
    have h2 := hdir (hmaps' t ht) (hmaps' t' ht') h1
    simp only at h2 ⊢
    rwa [hβγ _ (hmaps' t ht), hβγ _ (hmaps' t' ht')]

/-- Two subsets of the domain of a chart meet in a common subset of theirs, if the image of the
first lies in a set which meets the image of the second in the image of that subset. -/
theorem inter_eq_of_image_inter_eq (e : OpenPartialHomeomorph S ℂ) {A B C : Set S} {P : Set ℂ}
    (hA : A ⊆ e.source) (hB : B ⊆ e.source) (hCA : C ⊆ A) (hCB : C ⊆ B) (hAP : e '' A ⊆ P)
    (h : P ∩ e '' B = e '' C) : A ∩ B = C := by
  refine Subset.antisymm ?_ (subset_inter hCA hCB)
  rintro q ⟨hqA, hqB⟩
  have hq : e q ∈ e '' C := by
    rw [← h]
    exact ⟨hAP (mem_image_of_mem e hqA), mem_image_of_mem e hqB⟩
  obtain ⟨q', hq', hqq'⟩ := hq
  rwa [← e.injOn (hB (hCB hq')) (hA hqA) hqq']

/-! ### The bridge -/

/-- **The bridge on the surface, from the bridge in the plane.**  Two disjoint strips `β₀` over
`[c₀, c]` and `β₂` over `[d, d₂]` along a path `γ`, inside the domain of one chart `e` in which
the path runs to the right along the real axis and the upper halves of the two strips lie above
the axis, are joined, after thinning by any small enough `η`, by a strip `τ` over `[c, d]`
inside a given open set round `γ [c, d]`, which meets the thinned strips exactly in their end
edges.  The bridge between two strips in the plane is taken as a hypothesis. -/
theorem exists_bridge_of_chart_of_exists_bridge
    (hbridge : ∀ {ψ₀ ψ₂ : ℝ × ℝ → ℂ} {Ω : Set ℂ}, IsPlaneStrip ψ₀ → IsPlaneStrip ψ₂ →
      (ψ₀ (1, 0)).re < (ψ₂ (0, 0)).re →
      Disjoint (ψ₀ '' (Icc 0 1 ×ˢ Icc (-1) 1)) (ψ₂ '' (Icc 0 1 ×ˢ Icc (-1) 1)) → IsOpen Ω →
      (∀ x : ℝ, (ψ₀ (1, 0)).re ≤ x → x ≤ (ψ₂ (0, 0)).re → (x : ℂ) ∈ Ω) →
      ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ ∀ η ∈ Ioc 0 η₀, ∃ Ψ : ℝ × ℝ → ℂ,
        ContinuousOn Ψ (Icc 0 1 ×ˢ Icc (-1) 1) ∧ InjOn Ψ (Icc 0 1 ×ˢ Icc (-1) 1) ∧
        (∀ y ∈ Icc (-1 : ℝ) 1, Ψ (0, y) = ψ₀ (1, η * y) ∧ Ψ (1, y) = ψ₂ (0, η * y)) ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          Ψ (t, 0) = (((1 - t) * (ψ₀ (1, 0)).re + t * (ψ₂ (0, 0)).re : ℝ) : ℂ)) ∧
        Ψ '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆ Ω ∧
        Ψ '' (Icc 0 1 ×ˢ Icc (-1) 1) ∩ ψ₀ '' (Icc 0 1 ×ˢ Icc (-η) η) =
          ψ₀ '' ({1} ×ˢ Icc (-η) η) ∧
        Ψ '' (Icc 0 1 ×ˢ Icc (-1) 1) ∩ ψ₂ '' (Icc 0 1 ×ˢ Icc (-η) η) =
          ψ₂ '' ({0} ×ˢ Icc (-η) η))
    {γ : ℝ → S} {c₀ c d d₂ : ℝ} (hc₀ : c₀ < c) (hcd : c < d)
    (hd₂ : d < d₂) (hγ : ContinuousOn γ (Icc c₀ d₂)) {e : OpenPartialHomeomorph S ℂ}
    (hsrc : γ '' Icc c₀ d₂ ⊆ e.source)
    (hdir : StrictMonoOn (fun t : ℝ => (e (γ t)).re) (Icc c₀ d₂))
    (hflat : ∀ t ∈ Icc c d, (e (γ t)).im = 0)
    {β₀ β₂ : ℝ × ℝ → S}
    (h₀c : ContinuousOn β₀ (Icc c₀ c ×ˢ Icc (-1) 1)) (h₀i : InjOn β₀ (Icc c₀ c ×ˢ Icc (-1) 1))
    (h₀γ : ∀ t ∈ Icc c₀ c, β₀ (t, 0) = γ t) (h₀s : β₀ '' (Icc c₀ c ×ˢ Icc (-1) 1) ⊆ e.source)
    (h₀p : ∀ t ∈ Icc c₀ c, ∀ y ∈ Icc (-1 : ℝ) 1,
      (0 < (e (β₀ (t, y))).im ↔ 0 < y) ∧ ((e (β₀ (t, y))).im < 0 ↔ y < 0))
    (h₂c : ContinuousOn β₂ (Icc d d₂ ×ˢ Icc (-1) 1)) (h₂i : InjOn β₂ (Icc d d₂ ×ˢ Icc (-1) 1))
    (h₂γ : ∀ t ∈ Icc d d₂, β₂ (t, 0) = γ t) (h₂s : β₂ '' (Icc d d₂ ×ˢ Icc (-1) 1) ⊆ e.source)
    (h₂p : ∀ t ∈ Icc d d₂, ∀ y ∈ Icc (-1 : ℝ) 1,
      (0 < (e (β₂ (t, y))).im ↔ 0 < y) ∧ ((e (β₂ (t, y))).im < 0 ↔ y < 0))
    (hdisj : Disjoint (β₀ '' (Icc c₀ c ×ˢ Icc (-1) 1)) (β₂ '' (Icc d d₂ ×ˢ Icc (-1) 1)))
    {O : Set S} (hO : IsOpen O) (hγO : γ '' Icc c d ⊆ O) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ ∀ η ∈ Ioc 0 η₀, ∃ τ : ℝ × ℝ → S,
      ContinuousOn τ (Icc c d ×ˢ Icc (-1) 1) ∧ InjOn τ (Icc c d ×ˢ Icc (-1) 1) ∧
      (∀ t ∈ Icc c d, τ (t, 0) = γ t) ∧
      (∀ y ∈ Icc (-1 : ℝ) 1, τ (c, y) = β₀ (c, η * y) ∧ τ (d, y) = β₂ (d, η * y)) ∧
      τ '' (Icc c d ×ˢ Icc (-1) 1) ⊆ O ∩ e.source ∧
      τ '' (Icc c d ×ˢ Icc (-1) 1) ∩ β₀ '' (Icc c₀ c ×ˢ Icc (-η) η) =
        β₀ '' ({c} ×ˢ Icc (-η) η) ∧
      τ '' (Icc c d ×ˢ Icc (-1) 1) ∩ β₂ '' (Icc d d₂ ×ˢ Icc (-η) η) =
        β₂ '' ({d} ×ˢ Icc (-η) η) := by
  have hp0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hcm : c ∈ Icc c₀ c := ⟨hc₀.le, le_rfl⟩
  have hdm : d ∈ Icc d d₂ := ⟨le_rfl, hd₂.le⟩
  have hcd' : Icc c d ⊆ Icc c₀ d₂ := Icc_subset_Icc hc₀.le hd₂.le
  -- the path lies on the real axis of the chart
  have him₀ : ∀ t ∈ Icc c₀ c, (e (γ t)).im = 0 := fun t ht => by
    have h := h₀p t ht 0 hp0
    rw [h₀γ t ht] at h
    exact le_antisymm (not_lt.1 (h.1.not.2 (lt_irrefl 0))) (not_lt.1 (h.2.not.2 (lt_irrefl 0)))
  have him₂ : ∀ t ∈ Icc d d₂, (e (γ t)).im = 0 := fun t ht => by
    have h := h₂p t ht 0 hp0
    rw [h₂γ t ht] at h
    exact le_antisymm (not_lt.1 (h.1.not.2 (lt_irrefl 0))) (not_lt.1 (h.2.not.2 (lt_irrefl 0)))
  obtain ⟨x, hx⟩ : ∃ x : ℝ → ℝ, x = fun t => (e (γ t)).re := ⟨_, rfl⟩
  have hxe : ∀ t ∈ Icc c d, e (γ t) = (x t : ℂ) := fun t ht =>
    Complex.ext (by simp [hx]) (by simp [hflat t ht])
  have hxc : ContinuousOn x (Icc c d) := by
    rw [hx]
    exact Complex.continuous_re.comp_continuousOn
      (e.continuousOn.comp (hγ.mono hcd') fun t ht => hsrc (mem_image_of_mem γ (hcd' ht)))
  have hxm : StrictMonoOn x (Icc c d) := by
    rw [hx]
    exact hdir.mono hcd'
  -- the two strips in the chart
  obtain ⟨ψ₀, hψ₀⟩ : ∃ ψ₀ : ℝ × ℝ → ℂ, ψ₀ = fun q => e (β₀ (c₀ + q.1 * (c - c₀), q.2)) :=
    ⟨_, rfl⟩
  obtain ⟨ψ₂, hψ₂⟩ : ∃ ψ₂ : ℝ × ℝ → ℂ, ψ₂ = fun q => e (β₂ (d + q.1 * (d₂ - d), q.2)) :=
    ⟨_, rfl⟩
  have hS₀ : IsPlaneStrip ψ₀ := by
    rw [hψ₀]
    exact isPlaneStrip_chart hc₀ h₀c h₀i h₀γ h₀s h₀p (hdir.mono (Icc_subset_Icc le_rfl
      (hcd.le.trans hd₂.le)))
  have hS₂ : IsPlaneStrip ψ₂ := by
    rw [hψ₂]
    exact isPlaneStrip_chart hd₂ h₂c h₂i h₂γ h₂s h₂p (hdir.mono (Icc_subset_Icc
      (hc₀.le.trans hcd.le) le_rfl))
  have hψ₀1 : ∀ y, ψ₀ (1, y) = e (β₀ (c, y)) := fun y => by
    rw [hψ₀]
    simp
  have hψ₂0 : ∀ y, ψ₂ (0, y) = e (β₂ (d, y)) := fun y => by
    rw [hψ₂]
    simp
  have hψ₀10 : ψ₀ (1, 0) = (x c : ℂ) := by
    rw [hψ₀1, h₀γ c hcm, hxe c ⟨le_rfl, hcd.le⟩]
  have hψ₂00 : ψ₂ (0, 0) = (x d : ℂ) := by
    rw [hψ₂0, h₂γ d hdm, hxe d ⟨hcd.le, le_rfl⟩]
  have himg₀ : ∀ T : Set ℝ, ψ₀ '' (Icc 0 1 ×ˢ T) = e '' (β₀ '' (Icc c₀ c ×ˢ T)) := fun T => by
    rw [hψ₀, ← image_affine_prod hc₀ T, image_image, image_image]
  have himg₂ : ∀ T : Set ℝ, ψ₂ '' (Icc 0 1 ×ˢ T) = e '' (β₂ '' (Icc d d₂ ×ˢ T)) := fun T => by
    rw [hψ₂, ← image_affine_prod hd₂ T, image_image, image_image]
  have hend₀ : ∀ T : Set ℝ, ψ₀ '' ({1} ×ˢ T) = e '' (β₀ '' ({c} ×ˢ T)) := fun T => by
    rw [hψ₀, ← image_affine_prod_one c₀ c T, image_image, image_image]
  have hend₂ : ∀ T : Set ℝ, ψ₂ '' ({0} ×ˢ T) = e '' (β₂ '' ({d} ×ˢ T)) := fun T => by
    rw [hψ₂, ← image_affine_prod_zero d d₂ T, image_image, image_image]
  have hxcd : x c < x d := hxm ⟨le_rfl, hcd.le⟩ ⟨hcd.le, le_rfl⟩ hcd
  have hdisj' : Disjoint (ψ₀ '' (Icc 0 1 ×ˢ Icc (-1) 1)) (ψ₂ '' (Icc 0 1 ×ˢ Icc (-1) 1)) := by
    rw [himg₀, himg₂, Set.disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', hqq'⟩
    rw [e.injOn (h₂s hq') (h₀s hq) hqq'] at hq'
    exact Set.disjoint_left.1 hdisj hq hq'
  have hΩ : IsOpen (e '' (O ∩ e.source)) :=
    e.isOpen_image_of_subset_source (hO.inter e.open_source) inter_subset_right
  have hseg : ∀ x' : ℝ, (ψ₀ (1, 0)).re ≤ x' → x' ≤ (ψ₂ (0, 0)).re →
      (x' : ℂ) ∈ e '' (O ∩ e.source) := by
    intro x' h1 h2
    rw [hψ₀10, Complex.ofReal_re] at h1
    rw [hψ₂00, Complex.ofReal_re] at h2
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hcd.le hxc ⟨h1, h2⟩
    exact ⟨γ t, ⟨hγO (mem_image_of_mem γ ht), hsrc (mem_image_of_mem γ (hcd' ht))⟩, hxe t ht⟩
  obtain ⟨η₀, hη₀, hη₀1, hΨ⟩ := hbridge hS₀ hS₂
    (by rw [hψ₀10, hψ₂00, Complex.ofReal_re, Complex.ofReal_re]; exact hxcd) hdisj' hΩ hseg
  refine ⟨η₀, hη₀, hη₀1, fun η hη => ?_⟩
  obtain ⟨Ψ, hΨc, hΨi, hΨe, hΨa, hΨΩ, hΨ₀, hΨ₂⟩ := hΨ η hη
  have hη1 : η ≤ 1 := hη.2.trans hη₀1
  -- the affine coordinate of the path on the segment
  obtain ⟨s, hs⟩ : ∃ s : ℝ → ℝ, s = fun t => (x t - x c) / (x d - x c) := ⟨_, rfl⟩
  have hpos : 0 < x d - x c := by linarith
  have hsc : s c = 0 := by simp [hs]
  have hsd : s d = 1 := by
    rw [hs]
    exact div_self hpos.ne'
  have hsm : ∀ t ∈ Icc c d, s t ∈ Icc (0 : ℝ) 1 := fun t ht => by
    have h1 : x c ≤ x t := hxm.monotoneOn ⟨le_rfl, hcd.le⟩ ht ht.1
    have h2 : x t ≤ x d := hxm.monotoneOn ht ⟨hcd.le, le_rfl⟩ ht.2
    rw [hs]
    exact ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).2 (by linarith)⟩
  have hscont : ContinuousOn s (Icc c d) := by
    rw [hs]
    exact (hxc.sub continuousOn_const).div_const _
  have hsinj : InjOn s (Icc c d) := by
    intro t ht t' ht' h
    rw [hs] at h
    simp only at h
    rw [div_left_inj' hpos.ne'] at h
    exact hxm.injOn ht ht' (by linarith)
  have hsx : ∀ t, (1 - s t) * x c + s t * x d = x t := fun t => by
    rw [hs]
    field_simp
    ring
  have hmaps : MapsTo (fun q : ℝ × ℝ => (s q.1, q.2)) (Icc c d ×ˢ Icc (-1) 1)
      (Icc 0 1 ×ˢ Icc (-1) 1) := fun q hq => ⟨hsm q.1 hq.1, hq.2⟩
  have hΨt : ∀ q ∈ Icc c d ×ˢ Icc (-1 : ℝ) 1, Ψ (s q.1, q.2) ∈ e.target := fun q hq => by
    obtain ⟨q', hq', hqq'⟩ := hΨΩ (mem_image_of_mem Ψ (hmaps hq))
    rw [← hqq']
    exact e.map_source hq'.2
  have hτimg : ∀ q ∈ Icc c d ×ˢ Icc (-1 : ℝ) 1, e.symm (Ψ (s q.1, q.2)) ∈ O ∩ e.source :=
    fun q hq => by
      obtain ⟨q', hq', hqq'⟩ := hΨΩ (mem_image_of_mem Ψ (hmaps hq))
      rw [← hqq', e.left_inv hq'.2]
      exact hq'
  have hηy : ∀ y ∈ Icc (-1 : ℝ) 1, η * y ∈ Icc (-1 : ℝ) 1 := fun y hy => by
    have h1 : η * y ≤ η * 1 := mul_le_mul_of_nonneg_left hy.2 hη.1.le
    have h2 : η * (-1) ≤ η * y := mul_le_mul_of_nonneg_left hy.1 hη.1.le
    exact ⟨by linarith, by linarith⟩
  have hτc : ∀ y ∈ Icc (-1 : ℝ) 1, e.symm (Ψ (s c, y)) = β₀ (c, η * y) := fun y hy => by
    rw [hsc, (hΨe y hy).1, hψ₀1, e.left_inv (h₀s (mem_image_of_mem β₀ ⟨hcm, hηy y hy⟩))]
  have hτd : ∀ y ∈ Icc (-1 : ℝ) 1, e.symm (Ψ (s d, y)) = β₂ (d, η * y) := fun y hy => by
    rw [hsd, (hΨe y hy).2, hψ₂0, e.left_inv (h₂s (mem_image_of_mem β₂ ⟨hdm, hηy y hy⟩))]
  have hyη : ∀ y ∈ Icc (-η) η, y / η ∈ Icc (-1 : ℝ) 1 ∧ η * (y / η) = y := fun y hy =>
    ⟨⟨by rw [le_div_iff₀ hη.1]; linarith [hy.1], by rw [div_le_one hη.1]; exact hy.2⟩,
      mul_div_cancel₀ y hη.1.ne'⟩
  have hsub : Icc (-η) η ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (by linarith) hη1
  have hτe : e '' ((fun q : ℝ × ℝ => e.symm (Ψ (s q.1, q.2))) '' (Icc c d ×ˢ Icc (-1) 1)) ⊆
      Ψ '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    rw [e.right_inv (hΨt q hq)]
    exact mem_image_of_mem Ψ (hmaps hq)
  refine ⟨fun q => e.symm (Ψ (s q.1, q.2)), ?_, ?_, fun t ht => ?_,
    fun y hy => ⟨hτc y hy, hτd y hy⟩, ?_, ?_, ?_⟩
  · refine e.continuousOn_symm.comp (hΨc.comp ?_ hmaps) hΨt
    exact (hscont.comp continuousOn_fst fun q hq => hq.1).prodMk continuousOn_snd
  · intro q hq q' hq' h
    have h1 := e.symm.injOn (hΨt q hq) (hΨt q' hq') h
    have h2 := hΨi (hmaps hq) (hmaps hq') h1
    simp only [Prod.mk.injEq] at h2
    exact Prod.ext (hsinj hq.1 hq'.1 h2.1) h2.2
  · show e.symm (Ψ (s t, 0)) = γ t
    rw [hΨa (s t) (hsm t ht), hψ₀10, hψ₂00, Complex.ofReal_re, Complex.ofReal_re, hsx, ← hxe t ht,
      e.left_inv (hsrc (mem_image_of_mem γ (hcd' ht)))]
  · rintro _ ⟨q, hq, rfl⟩
    exact hτimg q hq
  · refine inter_eq_of_image_inter_eq e ?_ ?_ ?_ ?_ hτe ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact (hτimg q hq).2
    · exact (image_mono (prod_mono_right hsub)).trans h₀s
    · rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
      rw [mem_singleton_iff] at ht
      subst ht
      refine ⟨(t, y / η), ⟨⟨le_rfl, hcd.le⟩, (hyη y hy).1⟩, ?_⟩
      show e.symm (Ψ (s t, y / η)) = β₀ (t, y)
      rw [hτc _ (hyη y hy).1, (hyη y hy).2]
    · exact image_mono (prod_mono_left (singleton_subset_iff.2 hcm))
    · rw [← himg₀, ← hend₀]
      exact hΨ₀
  · refine inter_eq_of_image_inter_eq e ?_ ?_ ?_ ?_ hτe ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact (hτimg q hq).2
    · exact (image_mono (prod_mono_right hsub)).trans h₂s
    · rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
      rw [mem_singleton_iff] at ht
      subst ht
      refine ⟨(t, y / η), ⟨⟨hcd.le, le_rfl⟩, (hyη y hy).1⟩, ?_⟩
      show e.symm (Ψ (s t, y / η)) = β₂ (t, y)
      rw [hτd _ (hyη y hy).1, (hyη y hy).2]
    · exact image_mono (prod_mono_left (singleton_subset_iff.2 hdm))
    · rw [← himg₂, ← hend₂]
      exact hΨ₂

end MarkedSurface
