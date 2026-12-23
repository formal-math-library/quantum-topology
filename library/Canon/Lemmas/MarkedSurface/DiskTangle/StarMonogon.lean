/-
The smoothing of the crossing of a ray across a lens that has a monogon at the corner.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.RayPush
import Canon.Lemmas.Jordan.ArcChain

/-!
# The monogon of a ray across a lens

In a sweep let exactly one ray `ρ` of the rest `K₀` of the diagram start into the lens at the
marked corner `p` and leave it through the arc `β` at the point `y`, with the working data of
`MarkedSurface.IsRayChart`.  One of the two smoothings of the crossing `y` of the diagram
`K₀ ∪ β` joins the ray to the part `β₁` of `β` between `p` and `y`: they form a loop through the
marked point `p`, which bounds a pushed copy of the disc `E₁` that `ρ` and `β₁` cut out of the
lens.  The rest of the smoothed diagram meets this disc only in `p`, so the smoothed diagram has
a monogon.

## Main statement

* `MarkedSurface.IsRayChart.hasMonogon`: the smoothing with sign `1` of the crossing of a ray
  across a lens has a monogon at the corner.
-/

open Set Topology Metric

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- The part of the smoothing with sign `1` of the cross that lies on the upper and on the right
arm: the imaginary axis above the square and the tent over the nonnegative real half axis. -/
private def upperTent : Set ℂ :=
  {z | z.re = 0 ∧ 1 ≤ z.im ∨ 0 ≤ z.re ∧ z.im = max 0 (1 - |z.re|)}

/-- The upper part of the smoothing of the cross is closed. -/
private theorem isClosed_upperTent : IsClosed upperTent := by
  have h1 : IsClosed {z : ℂ | z.re = 0 ∧ 1 ≤ z.im} :=
    (isClosed_eq Complex.continuous_re continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_im)
  have h2 : IsClosed {z : ℂ | 0 ≤ z.re ∧ z.im = max 0 (1 - |z.re|)} :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_eq Complex.continuous_im (by fun_prop))
  exact h1.union h2

namespace IsRayChart

variable {M B K₀ α β ρ β₁ β₂ E₁ E₂ : Set S} {p b y : S} {e : OpenPartialHomeomorph S ℂ}

/-- In the chart of a ray across a lens, the rest of the diagram without the interior of the
lens, together with the second part of the second arc, is the union of the two nonnegative half
axes. -/
private theorem mem_rest_iff (hR : IsRayChart M B K₀ α β ρ β₁ β₂ E₁ E₂ p b y e) {x : S}
    (hx : x ∈ e.source) :
    x ∈ K₀ \ (B \ (α ∪ β)) ∪ β₂ ↔
      (e x).re = 0 ∧ 0 ≤ (e x).im ∨ (e x).im = 0 ∧ 0 ≤ (e x).re := by
  rw [mem_union, mem_sdiff, hR.mem_iff x hx, hR.mem_interior_iff hx, hR.mem_right_iff x hx,
    not_lt]

/-- **The smoothing with sign `1` of the crossing of a ray across a lens has a monogon at the
corner**: the ray and the part of the second arc between the corner and the crossing are joined
to a loop through the corner, which bounds a pushed copy of the disc that they cut out of the
lens. -/
theorem hasMonogon [T2Space S] (hR : IsRayChart M B K₀ α β ρ β₁ β₂ E₁ E₂ p b y e)
    (hp : p ∈ M) : HasMonogon M (implant e (K₀ ∪ β) (smoothing 1)) := by
  obtain ⟨g, hg, hd⟩ := hR.exists_pushDown
  have hps : p ∉ e.source := hR.left_notMem_source
  have hpρ : p ∈ ρ := hR.ray.left_mem
  have hmax0 : max (0 : ℝ) (1 - |(0 : ℝ)|) = 1 := by norm_num
  refine ⟨g '' E₁, g '' (ρ ∪ β₁), implant e (K₀ \ (B \ (α ∪ β)) ∪ β₂) upperTent, p,
    hR.disk_left.image g, ?_, ?_, ?_, ?_, ?_⟩
  · -- the rest is closed
    refine isClosed_implant ((hR.sweep.closed.sdiff hR.sweep.isOpen).union hR.right.isClosed)
      isClosed_upperTent hR.subset_target fun x hx hr => ?_
    rw [hR.mem_rest_iff hx]
    have hn : ‖e x‖ ≤ |(e x).re| + |(e x).im| := Complex.norm_le_abs_re_add_abs_im _
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine Or.inl ⟨h1, ?_⟩
        rw [h1, abs_zero, zero_add, abs_of_nonneg h2] at hn
        linarith
      · refine Or.inr ⟨h2, ?_⟩
        rw [h1, abs_zero, add_zero, abs_of_nonneg h2] at hn
        rw [h1, abs_of_nonneg h2, max_eq_left (by linarith)]
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨h1, by linarith⟩
      · rw [abs_of_nonneg h1] at h2 hn
        rcases le_total 0 (1 - (e x).re) with h3 | h3
        · rw [max_eq_right h3] at h2
          rw [h2, abs_of_nonneg h3] at hn
          linarith
        · rw [max_eq_left h3] at h2
          exact Or.inr ⟨h2, h1⟩
  · -- the smoothed diagram is the rest together with the loop
    ext x
    rw [mem_union, image_union, mem_union]
    by_cases hx : x ∈ e.source
    · rw [mem_implant_iff_of_mem hx, mem_implant_iff_of_mem hx, mem_smoothing_one_iff_tent,
        hR.mem_down_ray_iff hg hd hx, hR.mem_down_left_iff hg hd hx]
      constructor
      · rintro (h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr ⟨h2, h1⟩)
      · rintro ((h | h) | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))
    · rw [mem_implant_iff_of_notMem hx, mem_implant_iff_of_notMem hx,
        mem_image_iff_of_notMem_source hg hd ρ hx, mem_image_iff_of_notMem_source hg hd β₁ hx]
      constructor
      · rintro (h | h)
        · by_cases hi : x ∈ B \ (α ∪ β)
          · exact Or.inr (Or.inl (hR.mem_ray_of_mem_of_mem_interior h hi))
          · exact Or.inl (Or.inl ⟨h, hi⟩)
        · rw [← hR.union] at h
          rcases h with h | h
          · exact Or.inr (Or.inr h)
          · exact Or.inl (Or.inr h)
      · rintro ((h | h) | h | h)
        · exact Or.inl h.1
        · exact Or.inr (hR.right_subset h)
        · exact Or.inl (hR.ray_subset h)
        · exact Or.inr (hR.left_subset h)
  · -- the rest meets the disc at most in the corner
    rintro x ⟨hx₁, hx₂⟩
    by_cases hx : x ∈ e.source
    · exfalso
      rw [hR.mem_down_disk_left_iff hg hd hx] at hx₁
      rw [mem_implant_iff_of_mem hx] at hx₂
      have h0 : (0 : ℝ) ≤ max 0 (1 - |(e x).re|) := le_max_left _ _
      rcases hx₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · linarith [hx₁.2]
      · have h3 : (e x).re = 0 := le_antisymm hx₁.1 h1
        rw [h3, hmax0] at h2
        have h4 := hx₁.2
        rw [h3, hmax0] at h4
        linarith
    · rw [mem_image_iff_of_notMem_source hg hd E₁ hx] at hx₁
      rw [mem_implant_iff_of_notMem hx] at hx₂
      rcases hx₂ with ⟨h1, h2⟩ | h1
      · have h3 : x ∈ α ∪ β := by
          by_contra h3
          exact h2 ⟨hR.disk_left_subset hx₁, h3⟩
        rcases hR.eq_of_mem_of_mem_boundary h1 h3 with h4 | h4 | h4
        · exact h4
        · exact absurd (h4 ▸ hR.mem_source) hx
        · exact absurd (h4 ▸ hx₁) hR.right_notMem_disk_left
      · exact absurd (hR.eq_of_mem_right_of_mem_disk_left h1 hx₁ ▸ hR.mem_source) hx
  · -- the corner is the only marked point of the disc
    ext x
    rw [mem_singleton_iff]
    constructor
    · rintro ⟨hx₁, hx₂⟩
      have hx : x ∉ e.source := fun hx => hR.notMem_marked_of_mem_source hx hx₂
      rw [mem_image_iff_of_notMem_source hg hd E₁ hx] at hx₁
      rcases hR.sweep.marked ⟨hR.disk_left_subset hx₁, hx₂⟩ with h | h
      · exact h
      · exact absurd (h ▸ hx₁) hR.right_notMem_disk_left
    · rintro rfl
      exact ⟨(mem_image_iff_of_notMem_source hg hd E₁ hps).2 (hR.ray_subset_left hpρ), hp⟩
  · -- the corner lies on the loop
    exact (mem_image_iff_of_notMem_source hg hd (ρ ∪ β₁) hps).2 (Or.inl hpρ)

end IsRayChart

end MarkedSurface
