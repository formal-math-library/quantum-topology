/-
The lens of a sweep at a corner on the boundary of the surface.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.Arcs
import Canon.Lemmas.MarkedSurface.DiskTangle.Crosscut
import Canon.Lemmas.MarkedSurface.GeneralPosition.PlanarHalfPlanar
import Canon.Lemmas.MarkedSurface.StateSum.TransverseParts

/-!
# The lens at a corner on the boundary

Let `a` be a corner of a sweep (`MarkedSurface.IsSweep`) that has a half-planar chart onto a half
disc in which the two arcs `α`, `β` of the sweep are the rays `re z = im z` and `re z = -im z`.
Then in the chart the lens `B` is the cone `|re z| ≤ im z` between the two rays
(`MarkedSurface.IsSweep.mem_iff_of_halfPlane_chart`).

The half disc without the two rays has three convex parts.  The interior `B \ (α ∪ β)` of the
lens is open, and closed in the complement of `α ∪ β`, so each part lies in it or misses `B`.
The two outer parts contain points of the real axis, which are not interior points of the lens:
the interior of a disc is the domain of a planar chart (`MarkedSurface.IsDisk.exists_chart_diff`),
and a point of the real axis of a half-planar chart has no planar chart
(`MarkedSurface.IsDisk.notMem_diff_of_im_eq_zero`).  The middle part meets the lens, because the
corner is a limit of interior points.

## Main results

* `MarkedSurface.IsDisk.exists_chart_diff`: the interior of a disc with open interior is the
  domain of a planar chart onto the open unit disc.
* `MarkedSurface.IsDisk.notMem_diff_of_im_eq_zero`: a point on the real axis of a half-planar
  chart is not an interior point of a disc with open interior.
* `MarkedSurface.IsSweep.mem_iff_of_halfPlane_chart`: the lens at a corner on the boundary.
-/

open Set Topology Metric

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-! ### Interior points of a disc and the boundary of the surface -/

/-- The interior of a closed disc with open interior is the domain of a planar chart, onto the
open unit disc. -/
theorem IsDisk.exists_chart_diff {B Γ : Set S} (hB : IsDisk B Γ) (hBo : IsOpen (B \ Γ)) :
    ∃ f : OpenPartialHomeomorph S ℂ, f.source = B \ Γ ∧ f.target = ball 0 1 := by
  obtain ⟨φ, ψ, hφc, hψc, hψφ, hφψ, hψmem, hφB, hφΓ, -⟩ := hB.exists_param
  refine ⟨
    { toFun := ψ
      invFun := φ
      source := B \ Γ
      target := ball 0 1
      map_source' := fun x hx => ?_
      map_target' := fun z hz => ?_
      left_inv' := fun x hx => hφψ x hx.1
      right_inv' := fun z hz => hψφ z (ball_subset_closedBall hz)
      open_source := hBo
      open_target := isOpen_ball
      continuousOn_toFun := hψc.mono sdiff_subset
      continuousOn_invFun := hφc.mono ball_subset_closedBall }, rfl, rfl⟩
  · -- an interior point of the disc has a parameter of norm less than one
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 (hψmem x hx.1)) fun h1 => hx.2 ?_
    rw [← hφΓ, ← hφψ x hx.1]
    exact mem_image_of_mem φ (mem_sphere_zero_iff_norm.2 h1)
  · -- a parameter of norm less than one gives an interior point of the disc
    have hz' : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    refine ⟨hφB ▸ mem_image_of_mem φ hz', fun hzΓ => ?_⟩
    rw [← hφΓ] at hzΓ
    obtain ⟨w, hw, hwz⟩ := hzΓ
    have h1 : w = z := by
      rw [← hψφ w (sphere_subset_closedBall hw), hwz, hψφ z hz']
    rw [h1, mem_sphere_zero_iff_norm] at hw
    exact (mem_ball_zero_iff.1 hz).ne hw

/-- A point on the real axis of a half-planar chart is not an interior point of a closed disc
with open interior: it has no planar chart. -/
theorem IsDisk.notMem_diff_of_im_eq_zero {B Γ : Set S} (hB : IsDisk B Γ) (hBo : IsOpen (B \ Γ))
    (e : OpenPartialHomeomorph S halfPlane) {x : S} (hx : x ∈ e.source)
    (him : (e x : ℂ).im = 0) : x ∉ B \ Γ := by
  intro hxB
  obtain ⟨f, hfs, -⟩ := hB.exists_chart_diff hBo
  have hopen := isOpen_image_halfPlane_of_charts f e
  have hmem : (e x : ℂ) ∈ (fun y : S => ((e y : halfPlane) : ℂ)) '' (e.source ∩ f.source) :=
    ⟨x, ⟨hx, hfs ▸ hxB⟩, rfl⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen _ hmem
  -- a point below the real axis in the image
  have hw : (e x : ℂ) - ((δ / 2 : ℝ) : ℂ) * Complex.I ∈ ball (e x : ℂ) δ := by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_one]
    linarith
  obtain ⟨y, -, hy⟩ := hball hw
  have h1 : 0 ≤ ((e y : halfPlane) : ℂ).im := (e y).2
  have h2 : ((e y : halfPlane) : ℂ).im = -(δ / 2) := by
    have h3 := congrArg Complex.im hy
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, him, zero_sub] at h3
    exact h3
  linarith

/-! ### The parts of a half disc cut off by two lines through the origin -/

/-- The part of the half disc of radius `r` on the positive side of two lines through the origin
is convex. -/
private theorem convex_halfDisc_part (r p₁ q₁ p₂ q₂ : ℝ) :
    Convex ℝ {w : ℂ | (0 ≤ w.im ∧ ‖w‖ < r) ∧
      0 < p₁ * w.re + q₁ * w.im ∧ 0 < p₂ * w.re + q₂ * w.im} := by
  have hlin : ∀ p q : ℝ, IsLinearMap ℝ (fun w : ℂ => p * w.re + q * w.im) := fun p q =>
    ⟨fun x y => by simp only [Complex.add_re, Complex.add_im]; ring,
      fun t x => by
        simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, smul_eq_mul]
        ring⟩
  have him : IsLinearMap ℝ (fun w : ℂ => w.im) :=
    ⟨fun x y => Complex.add_im x y, fun t x => by simp⟩
  have h1 : Convex ℝ {w : ℂ | 0 ≤ w.im} := convex_halfSpace_ge him 0
  have h2 : Convex ℝ {w : ℂ | ‖w‖ < r} := by
    have h3 := convex_ball (0 : ℂ) r
    rwa [show ball (0 : ℂ) r = {w : ℂ | ‖w‖ < r} from by ext w; simp] at h3
  exact (h1.inter h2).inter
    ((convex_halfSpace_gt (hlin p₁ q₁) 0).inter (convex_halfSpace_gt (hlin p₂ q₂) 0))

/-- The part of the half disc of radius `r` of the closed upper half-plane on the positive side
of two lines through the origin is connected. -/
private theorem isPreconnected_halfDisc_part (r p₁ q₁ p₂ q₂ : ℝ) :
    IsPreconnected {z : halfPlane | ‖(z : ℂ)‖ < r ∧
      0 < p₁ * (z : ℂ).re + q₁ * (z : ℂ).im ∧ 0 < p₂ * (z : ℂ).re + q₂ * (z : ℂ).im} := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  convert (convex_halfDisc_part r p₁ q₁ p₂ q₂).isPreconnected using 1
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z.2, hz.1⟩, hz.2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨w, h1⟩, ⟨h2, h3⟩, rfl⟩

/-! ### The lens at a corner on the boundary -/

variable [T2Space S] {M : Set S}

/-- **The lens at a corner on the boundary of the surface.**  In a half-planar chart around the
corner `a` of a sweep, onto the half disc of radius `r` about the origin of the closed upper
half-plane, in which the arcs `α`, `β` are the rays `re z = im z` and `re z = -im z`, the lens is
the cone `|re z| ≤ im z`. -/
theorem IsSweep.mem_iff_of_halfPlane_chart {B K₀ α β : Set S} {a b : S}
    (h : IsSweep M B K₀ α β a b) (e : OpenPartialHomeomorph S halfPlane) (hae : a ∈ e.source)
    {r : ℝ} (hr : 0 < r) (htgt : e.target = {z : halfPlane | ‖(z : ℂ)‖ < r})
    (hα : ∀ x ∈ e.source, (x ∈ α ↔ (e x : ℂ).re = (e x : ℂ).im))
    (hβ : ∀ x ∈ e.source, (x ∈ β ↔ (e x : ℂ).re = -(e x : ℂ).im)) :
    ∀ x ∈ e.source, (x ∈ B ↔ |(e x : ℂ).re| ≤ (e x : ℂ).im) := by
  have hB := h.disk
  have hBo := h.isOpen
  have hΓB : α ∪ β ⊆ B := hB.circle_subset_disc
  have hnorm : ∀ x ∈ e.source, ‖(e x : ℂ)‖ < r := fun x hx => by
    have h1 := e.map_source hx
    rwa [htgt] at h1
  have him : ∀ z : halfPlane, 0 ≤ (z : ℂ).im := fun z => z.2
  -- a connected set off the boundary of the lens that meets the lens lies in its interior
  have hclopen : ∀ Q : Set S, IsPreconnected Q → Disjoint Q (α ∪ β) → (Q ∩ B).Nonempty →
      Q ⊆ B \ (α ∪ β) := by
    intro Q hQ hQΓ hQB
    refine hQ.subset_left_of_subset_union hBo hB.isClosed_disc.isOpen_compl
      (disjoint_left.2 fun x hx hx' => hx' hx.1) (fun x hx => ?_) ?_
    · by_cases hxB : x ∈ B
      · exact Or.inl ⟨hxB, fun h1 => disjoint_left.1 hQΓ hx h1⟩
      · exact Or.inr hxB
    · obtain ⟨x, hxQ, hxB⟩ := hQB
      exact ⟨x, hxQ, hxB, fun h1 => disjoint_left.1 hQΓ hxQ h1⟩
  -- so does each part of the chart off the two rays, if it meets the lens
  have hpart : ∀ p₁ q₁ p₂ q₂ : ℝ,
      (∀ z : halfPlane, 0 < p₁ * (z : ℂ).re + q₁ * (z : ℂ).im →
        0 < p₂ * (z : ℂ).re + q₂ * (z : ℂ).im →
        (z : ℂ).re ≠ (z : ℂ).im ∧ (z : ℂ).re ≠ -(z : ℂ).im) →
      ∀ x ∈ e.source, x ∈ B → 0 < p₁ * (e x : ℂ).re + q₁ * (e x : ℂ).im →
        0 < p₂ * (e x : ℂ).re + q₂ * (e x : ℂ).im →
      ∀ y ∈ e.source, 0 < p₁ * (e y : ℂ).re + q₁ * (e y : ℂ).im →
        0 < p₂ * (e y : ℂ).re + q₂ * (e y : ℂ).im → y ∈ B \ (α ∪ β) := by
    intro p₁ q₁ p₂ q₂ hoff x hx hxB hx1 hx2 y hy hy1 hy2
    have hsub : {z : halfPlane | ‖(z : ℂ)‖ < r ∧ 0 < p₁ * (z : ℂ).re + q₁ * (z : ℂ).im ∧
        0 < p₂ * (z : ℂ).re + q₂ * (z : ℂ).im} ⊆ e.target := fun z hz => by
      rw [htgt]
      exact hz.1
    have hQ := (isPreconnected_halfDisc_part r p₁ q₁ p₂ q₂).image e.symm
      (e.continuousOn_symm.mono hsub)
    have hmem : ∀ w ∈ e.source, 0 < p₁ * (e w : ℂ).re + q₁ * (e w : ℂ).im →
        0 < p₂ * (e w : ℂ).re + q₂ * (e w : ℂ).im →
        w ∈ e.symm '' {z : halfPlane | ‖(z : ℂ)‖ < r ∧
          0 < p₁ * (z : ℂ).re + q₁ * (z : ℂ).im ∧ 0 < p₂ * (z : ℂ).re + q₂ * (z : ℂ).im} :=
      fun w hw hw1 hw2 => ⟨e w, ⟨hnorm w hw, hw1, hw2⟩, e.left_inv hw⟩
    refine hclopen _ hQ ?_ ⟨x, hmem x hx hx1 hx2, hxB⟩ (hmem y hy hy1 hy2)
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hzΓ
    have hzs : e.symm z ∈ e.source := e.map_target (hsub hz)
    have hez : e (e.symm z) = z := e.right_inv (hsub hz)
    obtain ⟨h1, h2⟩ := hoff z hz.2.1 hz.2.2
    rcases hzΓ with hzα | hzβ
    · exact h1 (by simpa only [hez] using (hα _ hzs).1 hzα)
    · exact h2 (by simpa only [hez] using (hβ _ hzs).1 hzβ)
  -- the two outer parts contain points of the real axis and so miss the lens
  have houter : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ x ∈ e.source, x ∈ B →
      ¬ 0 < s * (e x : ℂ).re + -1 * (e x : ℂ).im := by
    intro s hs x hx hxB hpos
    have hz : ((s * (r / 2) : ℝ) : ℂ) ∈ halfPlane := by
      show 0 ≤ ((s * (r / 2) : ℝ) : ℂ).im
      rw [Complex.ofReal_im]
    have hzt : (⟨((s * (r / 2) : ℝ) : ℂ), hz⟩ : halfPlane) ∈ e.target := by
      rw [htgt]
      show ‖((s * (r / 2) : ℝ) : ℂ)‖ < r
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hr)]
      rcases hs with rfl | rfl
      · rw [abs_one]; linarith
      · rw [abs_neg, abs_one]; linarith
    have hys : e.symm ⟨((s * (r / 2) : ℝ) : ℂ), hz⟩ ∈ e.source := e.map_target hzt
    have hey : e (e.symm ⟨((s * (r / 2) : ℝ) : ℂ), hz⟩) = ⟨((s * (r / 2) : ℝ) : ℂ), hz⟩ :=
      e.right_inv hzt
    have hpos' : 0 < s * (e (e.symm ⟨((s * (r / 2) : ℝ) : ℂ), hz⟩) : ℂ).re +
        -1 * (e (e.symm ⟨((s * (r / 2) : ℝ) : ℂ), hz⟩) : ℂ).im := by
      rw [hey]
      show 0 < s * ((s * (r / 2) : ℝ) : ℂ).re + -1 * ((s * (r / 2) : ℝ) : ℂ).im
      rw [Complex.ofReal_re, Complex.ofReal_im]
      rcases hs with rfl | rfl <;> linarith
    refine hB.notMem_diff_of_im_eq_zero hBo e hys ?_
      (hpart s (-1) s (-1) (fun z h1 _ => ?_) x hx hxB hpos hpos _ hys hpos' hpos')
    · rw [hey]
      exact Complex.ofReal_im _
    · have h2 := him z
      rcases hs with rfl | rfl
      · exact ⟨fun h3 => by linarith, fun h3 => by linarith⟩
      · exact ⟨fun h3 => by linarith, fun h3 => by linarith⟩
  -- an interior point of the lens in the chart lies in the middle part
  have hmid : ∀ x ∈ e.source, x ∈ B \ (α ∪ β) →
      0 < -1 * (e x : ℂ).re + 1 * (e x : ℂ).im ∧ 0 < 1 * (e x : ℂ).re + 1 * (e x : ℂ).im := by
    intro x hx hxB
    have h1 : (e x : ℂ).re ≠ (e x : ℂ).im := fun h1 => hxB.2 (Or.inl ((hα x hx).2 h1))
    have h2 : (e x : ℂ).re ≠ -(e x : ℂ).im := fun h2 => hxB.2 (Or.inr ((hβ x hx).2 h2))
    have h3 := houter 1 (Or.inl rfl) x hx hxB.1
    have h4 := houter (-1) (Or.inr rfl) x hx hxB.1
    constructor
    · rcases lt_or_gt_of_ne h1 with h5 | h5
      · linarith
      · exact absurd (by linarith) h3
    · rcases lt_or_gt_of_ne h2 with h5 | h5
      · exact absurd (by linarith) h4
      · linarith
  -- the corner is a limit of interior points of the lens, so the middle part meets the lens
  obtain ⟨x₀, hx₀e, hx₀B⟩ : (e.source ∩ (B \ (α ∪ β))).Nonempty :=
    _root_.mem_closure_iff.1 (hB.circle_subset_closure_diff (Or.inl h.left.left_mem)) _
      e.open_source hae
  obtain ⟨hx₀1, hx₀2⟩ := hmid x₀ hx₀e hx₀B
  have hoff : ∀ z : halfPlane, 0 < -1 * (z : ℂ).re + 1 * (z : ℂ).im →
      0 < 1 * (z : ℂ).re + 1 * (z : ℂ).im →
      (z : ℂ).re ≠ (z : ℂ).im ∧ (z : ℂ).re ≠ -(z : ℂ).im := fun z h1 h2 =>
    ⟨fun h3 => by linarith, fun h3 => by linarith⟩
  intro x hx
  constructor
  · intro hxB
    by_cases hxΓ : x ∈ α ∪ β
    · rcases hxΓ with hxα | hxβ
      · have h1 := (hα x hx).1 hxα
        rw [h1, abs_of_nonneg (him _)]
      · have h1 := (hβ x hx).1 hxβ
        rw [h1, abs_neg, abs_of_nonneg (him _)]
    · obtain ⟨h1, h2⟩ := hmid x hx ⟨hxB, hxΓ⟩
      rw [abs_le]
      constructor <;> linarith
  · intro hle
    obtain ⟨h1, h2⟩ := abs_le.1 hle
    by_cases h3 : (e x : ℂ).re = (e x : ℂ).im
    · exact hΓB (Or.inl ((hα x hx).2 h3))
    by_cases h4 : (e x : ℂ).re = -(e x : ℂ).im
    · exact hΓB (Or.inr ((hβ x hx).2 h4))
    have h5 : (e x : ℂ).re < (e x : ℂ).im := lt_of_le_of_ne h2 h3
    have h6 : -(e x : ℂ).im < (e x : ℂ).re := lt_of_le_of_ne h1 (Ne.symm h4)
    exact (hpart (-1) 1 1 1 hoff x₀ hx₀e hx₀B.1 hx₀1 hx₀2 x hx (by linarith) (by linarith)).1

end MarkedSurface
