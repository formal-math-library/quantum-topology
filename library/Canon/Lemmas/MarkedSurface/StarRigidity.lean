/-
The number of rays of a star in the plane is a local topological invariant.
-/
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Rigidity of stars

A star is the union of the closed rays that leave the origin of `ℂ` in the directions of a finite
set `D` of unit vectors, written here as the set `{z | ∃ u ∈ D, ∃ t : ℝ, 0 ≤ t ∧ z = t * u}`.
A homeomorphism between open neighbourhoods of the origin that fixes the origin and matches a
star with a star forces the two stars to have the same number of rays.  Hence a point of a
curve diagram cannot look both like a line and like a crossing, and the number of strands that
end at a marked point does not depend on the chart.

* `MarkedSurface.card_le_of_image_rays`, `MarkedSurface.card_eq_of_image_rays`: the rigidity
  statement for a local homeomorphism of the plane at the origin.
* `MarkedSurface.image_transition`: two planar charts of a space at a point, in which a subset
  looks like `A` and like `A'`, give a local homeomorphism of the plane matching `A` with `A'`.
* `MarkedSurface.card_eq_of_charts`: the number of rays is the same in all planar charts.
* `MarkedSurface.line_eq_rays`, `MarkedSurface.cross_eq_rays`: the real axis is the star with
  two rays and the union of the two axes is the star with four rays.
* `MarkedSurface.not_line_and_cross`, `MarkedSurface.card_eq_two_of_line`: the two corollaries
  named above.
-/

open Set

namespace MarkedSurface

/-- Let `e` be a homeomorphism between open subsets of the plane that contain the origin, with
`e 0 = 0`, which maps the part of the star with directions `D` in its domain onto the part of the
star with directions `D'` in its image.  Then `D'` has at most as many directions as `D`. -/
theorem card_le_of_image_rays {D D' : Finset ℂ} (hD : ∀ u ∈ D, ‖u‖ = 1)
    (hD' : ∀ u ∈ D', ‖u‖ = 1) (e : OpenPartialHomeomorph ℂ ℂ) (h0 : (0 : ℂ) ∈ e.source)
    (he0 : e 0 = 0)
    (h : e '' ({z | ∃ u ∈ D, ∃ t : ℝ, 0 ≤ t ∧ z = t * u} ∩ e.source) =
      {z | ∃ u ∈ D', ∃ t : ℝ, 0 ≤ t ∧ z = t * u} ∩ e.target) :
    D'.card ≤ D.card := by
  by_contra hlt
  rw [not_le] at hlt
  -- a ball around the origin inside the source, one inside the target
  obtain ⟨ρ, hρ, hρs⟩ := Metric.isOpen_iff.1 e.open_source 0 h0
  have h0t : (0 : ℂ) ∈ e.target := he0 ▸ e.map_source h0
  obtain ⟨δ, hδ, hδt⟩ := Metric.isOpen_iff.1 e.open_target 0 h0t
  have hsymm0 : e.symm 0 = 0 := by
    have := e.left_inv h0
    rwa [he0] at this
  obtain ⟨δ', hδ', hδ'b⟩ := Metric.continuousAt_iff.1 (e.continuousAt_symm h0t) ρ hρ
  -- the radius at which the rays of `D'` are sampled
  obtain ⟨r, hr0, hrδ, hrδ'⟩ : ∃ r : ℝ, 0 < r ∧ r < δ ∧ r < δ' :=
    ⟨min δ δ' / 2, by positivity, by
      have := min_le_left δ δ'
      have : 0 < min δ δ' := lt_min hδ hδ'
      linarith, by
      have := min_le_right δ δ'
      have : 0 < min δ δ' := lt_min hδ hδ'
      linarith⟩
  -- each sampled point comes from a point on a ray of `D`, close to the origin
  have key : ∀ u' ∈ D', ∃ u ∈ D, ∃ t : ℝ, 0 < t ∧ t < ρ ∧ e ((t : ℂ) * u) = (r : ℂ) * u' := by
    intro u' hu'
    have hnorm : ‖(r : ℂ) * u'‖ = r := by
      rw [norm_mul, hD' u' hu', mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have hw : (r : ℂ) * u' ∈ {z | ∃ u ∈ D', ∃ t : ℝ, 0 ≤ t ∧ z = t * u} ∩ e.target :=
      ⟨⟨u', hu', r, hr0.le, rfl⟩, hδt (by rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hrδ)⟩
    rw [← h] at hw
    obtain ⟨z, ⟨⟨u, hu, t, ht, rfl⟩, hzs⟩, hz⟩ := hw
    have hzsymm : e.symm ((r : ℂ) * u') = (t : ℂ) * u := by rw [← hz]; exact e.left_inv hzs
    have htnorm : ‖(t : ℂ) * u‖ = t := by
      rw [norm_mul, hD u hu, mul_one, Complex.norm_real, Real.norm_of_nonneg ht]
    refine ⟨u, hu, t, ?_, ?_, hz⟩
    · rcases ht.lt_or_eq with h' | h'
      · exact h'
      · exfalso
        rw [← h'] at hz
        simp only [Complex.ofReal_zero, zero_mul] at hz
        rw [he0] at hz
        have : ‖(r : ℂ) * u'‖ = 0 := by rw [← hz, norm_zero]
        rw [hnorm] at this
        exact hr0.ne' this
    · have := hδ'b (x := (r : ℂ) * u') (by rw [dist_zero_right, hnorm]; exact hrδ')
      rw [hsymm0, dist_zero_right, hzsymm, htnorm] at this
      exact this
  choose! φ hφ using key
  obtain ⟨u₁, hu₁, u₂, hu₂, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (fun u' hu' => (hφ u' hu').1)
  obtain ⟨t₁, ht₁, ht₁ρ, he₁⟩ := (hφ u₁ hu₁).2
  obtain ⟨t₂, ht₂, ht₂ρ, he₂⟩ := (hφ u₂ hu₂).2
  rw [heq] at he₁
  have hu : φ u₂ ∈ D := (hφ u₂ hu₂).1
  have hunorm : ‖φ u₂‖ = 1 := hD _ hu
  -- the piece of the ray between the two points
  have hpos : ∀ t ∈ uIcc t₁ t₂, 0 < t ∧ t < ρ := by
    intro t ht
    rw [mem_uIcc] at ht
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨lt_of_lt_of_le ht₁ h1, lt_of_le_of_lt h2 ht₂ρ⟩
    · exact ⟨lt_of_lt_of_le ht₂ h1, lt_of_le_of_lt h2 ht₁ρ⟩
  have hsegconn : IsPreconnected ((fun t : ℝ => (t : ℂ) * φ u₂) '' uIcc t₁ t₂) :=
    isPreconnected_uIcc.image _ (by fun_prop : Continuous fun t : ℝ => (t : ℂ) * φ u₂).continuousOn
  have hsegsrc : (fun t : ℝ => (t : ℂ) * φ u₂) '' uIcc t₁ t₂ ⊆ e.source := by
    rintro _ ⟨t, ht, rfl⟩
    refine hρs ?_
    rw [Metric.mem_ball, dist_zero_right, norm_mul, hunorm, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hpos t ht).1.le]
    exact (hpos t ht).2
  have himg : IsPreconnected (e '' ((fun t : ℝ => (t : ℂ) * φ u₂) '' uIcc t₁ t₂)) :=
    hsegconn.image e (e.continuousOn.mono hsegsrc)
  -- the image lies on the star of `D'` and misses the origin
  have hmaps : ∀ w ∈ e '' ((fun t : ℝ => (t : ℂ) * φ u₂) '' uIcc t₁ t₂),
      ∃ u' ∈ D', ∃ s : ℝ, 0 < s ∧ w = s * u' := by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    have hzs : (t : ℂ) * φ u₂ ∈ e.source := hsegsrc ⟨t, ht, rfl⟩
    have hmem : e ((t : ℂ) * φ u₂) ∈ {z | ∃ u ∈ D', ∃ t : ℝ, 0 ≤ t ∧ z = t * u} ∩ e.target := by
      rw [← h]
      exact ⟨_, ⟨⟨φ u₂, hu, t, (hpos t ht).1.le, rfl⟩, hzs⟩, rfl⟩
    obtain ⟨⟨u', hu', s, hs, hw⟩, -⟩ := hmem
    refine ⟨u', hu', s, ?_, hw⟩
    rcases hs.lt_or_eq with h' | h'
    · exact h'
    · exfalso
      rw [← h'] at hw
      simp only [Complex.ofReal_zero, zero_mul] at hw
      have h1 : e.symm (e ((t : ℂ) * φ u₂)) = (t : ℂ) * φ u₂ := e.left_inv hzs
      rw [hw, hsymm0] at h1
      have : ‖(t : ℂ) * φ u₂‖ = 0 := by rw [← h1, norm_zero]
      rw [norm_mul, hunorm, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hpos t ht).1.le] at this
      exact (hpos t ht).1.ne' this
  -- the direction of a nonzero complex number
  have hdir : ∀ u' ∈ D', ∀ s : ℝ, 0 < s → ((s : ℂ) * u') / ((‖(s : ℂ) * u'‖ : ℝ) : ℂ) = u' := by
    intro u' hu' s hs
    rw [norm_mul, hD' u' hu', mul_one, Complex.norm_real, Real.norm_of_nonneg hs.le]
    have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    field_simp
  have hdircont : ContinuousOn (fun w : ℂ => w / ((‖w‖ : ℝ) : ℂ))
      (e '' ((fun t : ℝ => (t : ℂ) * φ u₂) '' uIcc t₁ t₂)) := by
    refine ContinuousOn.div continuousOn_id (by fun_prop) ?_
    intro w hw
    obtain ⟨u', hu', s, hs, rfl⟩ := hmaps w hw
    rw [norm_mul, hD' u' hu', mul_one, Complex.norm_real, Real.norm_of_nonneg hs.le]
    exact_mod_cast hs.ne'
  have hdirmaps : MapsTo (fun w : ℂ => w / ((‖w‖ : ℝ) : ℂ))
      (e '' ((fun t : ℝ => (t : ℂ) * φ u₂) '' uIcc t₁ t₂)) (D' : Set ℂ) := by
    intro w hw
    obtain ⟨u', hu', s, hs, rfl⟩ := hmaps w hw
    simp only [hdir u' hu' s hs]
    exact hu'
  have hconst := himg.constant_of_mapsTo (D'.finite_toSet.isDiscrete) hdircont hdirmaps
    (x := (r : ℂ) * u₁) (y := (r : ℂ) * u₂)
    ⟨_, ⟨t₁, left_mem_uIcc, rfl⟩, he₁⟩ ⟨_, ⟨t₂, right_mem_uIcc, rfl⟩, he₂⟩
  simp only [hdir u₁ hu₁ r hr0, hdir u₂ hu₂ r hr0] at hconst
  exact hne hconst

/-- Let `e` be a homeomorphism between open subsets of the plane that contain the origin, with
`e 0 = 0`, which maps the part of the star with directions `D` in its domain onto the part of the
star with directions `D'` in its image.  Then the two stars have the same number of rays. -/
theorem card_eq_of_image_rays {D D' : Finset ℂ} (hD : ∀ u ∈ D, ‖u‖ = 1)
    (hD' : ∀ u ∈ D', ‖u‖ = 1) (e : OpenPartialHomeomorph ℂ ℂ) (h0 : (0 : ℂ) ∈ e.source)
    (he0 : e 0 = 0)
    (h : e '' ({z | ∃ u ∈ D, ∃ t : ℝ, 0 ≤ t ∧ z = t * u} ∩ e.source) =
      {z | ∃ u ∈ D', ∃ t : ℝ, 0 ≤ t ∧ z = t * u} ∩ e.target) :
    D.card = D'.card := by
  refine le_antisymm ?_ (card_le_of_image_rays hD hD' e h0 he0 h)
  have h0t : (0 : ℂ) ∈ e.target := he0 ▸ e.map_source h0
  have hsymm0 : e.symm 0 = 0 := by
    have := e.left_inv h0
    rwa [he0] at this
  refine card_le_of_image_rays hD' hD e.symm h0t hsymm0 ?_
  rw [e.symm_source, e.symm_target, ← h, ← image_comp]
  refine (image_congr fun z hz => ?_).trans (image_id _)
  exact e.left_inv hz.2

variable {S : Type*} [TopologicalSpace S]

/-- Two planar charts `e₁`, `e₂` of a space at a point `p`, both sending `p` to the origin, in
which a subset `K` looks like `A` and like `A'` respectively, give the local homeomorphism
`e₁.symm.trans e₂` of the plane at the origin, which matches `A` with `A'`. -/
theorem image_transition {K : Set S} {p : S} {A A' : Set ℂ} (e₁ e₂ : OpenPartialHomeomorph S ℂ)
    (h₁ : p ∈ e₁.source) (h₁0 : e₁ p = 0) (h₁K : e₁ '' (K ∩ e₁.source) = A ∩ e₁.target)
    (h₂ : p ∈ e₂.source) (h₂0 : e₂ p = 0) (h₂K : e₂ '' (K ∩ e₂.source) = A' ∩ e₂.target) :
    (0 : ℂ) ∈ (e₁.symm.trans e₂).source ∧ (e₁.symm.trans e₂) 0 = 0 ∧
      (e₁.symm.trans e₂) '' (A ∩ (e₁.symm.trans e₂).source) =
        A' ∩ (e₁.symm.trans e₂).target := by
  have hp : e₁.symm 0 = p := by rw [← h₁0]; exact e₁.left_inv h₁
  refine ⟨?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, e₁.symm_source]
    exact ⟨h₁0 ▸ e₁.map_source h₁, by rw [mem_preimage, hp]; exact h₂⟩
  · rw [OpenPartialHomeomorph.trans_apply, hp, h₂0]
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_target, e₁.symm_source,
      e₁.symm_target]
    ext w
    constructor
    · rintro ⟨z, ⟨hzA, hzt, hzs⟩, rfl⟩
      have hz : z ∈ e₁ '' (K ∩ e₁.source) := h₁K ▸ ⟨hzA, hzt⟩
      obtain ⟨x, ⟨hxK, hxs⟩, rfl⟩ := hz
      rw [mem_preimage, e₁.left_inv hxs] at hzs
      rw [OpenPartialHomeomorph.trans_apply, e₁.left_inv hxs]
      have hx : e₂ x ∈ A' ∩ e₂.target := h₂K ▸ ⟨x, ⟨hxK, hzs⟩, rfl⟩
      exact ⟨hx.1, hx.2, by rw [mem_preimage, e₂.left_inv hzs]; exact hxs⟩
    · rintro ⟨hwA, hwt, hws⟩
      have hw : w ∈ e₂ '' (K ∩ e₂.source) := h₂K ▸ ⟨hwA, hwt⟩
      obtain ⟨x, ⟨hxK, hxs⟩, rfl⟩ := hw
      rw [mem_preimage, e₂.left_inv hxs] at hws
      have hx : e₁ x ∈ A ∩ e₁.target := h₁K ▸ ⟨x, ⟨hxK, hws⟩, rfl⟩
      refine ⟨e₁ x, ⟨hx.1, hx.2, ?_⟩, ?_⟩
      · rw [mem_preimage, e₁.left_inv hws]; exact hxs
      · rw [OpenPartialHomeomorph.trans_apply, e₁.left_inv hws]

/-- If a subset `K` of a space looks, in two planar charts at a point `p` that send `p` to the
origin, like the stars with directions `D` and `D'`, then the two stars have the same number of
rays. -/
theorem card_eq_of_charts {K : Set S} {p : S} {D D' : Finset ℂ} (hD : ∀ u ∈ D, ‖u‖ = 1)
    (hD' : ∀ u ∈ D', ‖u‖ = 1) (e₁ e₂ : OpenPartialHomeomorph S ℂ)
    (h₁ : p ∈ e₁.source) (h₁0 : e₁ p = 0)
    (h₁K : e₁ '' (K ∩ e₁.source) = {z | ∃ u ∈ D, ∃ t : ℝ, 0 ≤ t ∧ z = t * u} ∩ e₁.target)
    (h₂ : p ∈ e₂.source) (h₂0 : e₂ p = 0)
    (h₂K : e₂ '' (K ∩ e₂.source) = {z | ∃ u ∈ D', ∃ t : ℝ, 0 ≤ t ∧ z = t * u} ∩ e₂.target) :
    D.card = D'.card := by
  obtain ⟨h0, he0, h⟩ := image_transition e₁ e₂ h₁ h₁0 h₁K h₂ h₂0 h₂K
  exact card_eq_of_image_rays hD hD' _ h0 he0 h

/-- The real axis of `ℂ` is the star with the two directions `1` and `-1`. -/
theorem line_eq_rays :
    {z : ℂ | z.im = 0} = {z | ∃ u ∈ ({1, -1} : Finset ℂ), ∃ t : ℝ, 0 ≤ t ∧ z = t * u} := by
  ext z
  simp only [mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
    exists_eq_left]
  constructor
  · intro hz
    rcases le_total 0 z.re with h | h
    · exact Or.inl ⟨z.re, h, by apply Complex.ext <;> simp [hz]⟩
    · exact Or.inr ⟨-z.re, by linarith, by apply Complex.ext <;> simp [hz]⟩
  · rintro (⟨t, -, rfl⟩ | ⟨t, -, rfl⟩) <;> simp

/-- The union of the two coordinate axes of `ℂ` is the star with the four directions `1`, `i`,
`-1`, `-i`. -/
theorem cross_eq_rays :
    {z : ℂ | z.re = 0 ∨ z.im = 0} =
      {z | ∃ u ∈ ({1, Complex.I, -1, -Complex.I} : Finset ℂ), ∃ t : ℝ, 0 ≤ t ∧ z = t * u} := by
  ext z
  simp only [mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
    exists_eq_left]
  constructor
  · rintro (hz | hz)
    · rcases le_total 0 z.im with h | h
      · exact Or.inr (Or.inl ⟨z.im, h, by apply Complex.ext <;> simp [hz]⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨-z.im, by linarith, by apply Complex.ext <;> simp [hz]⟩))
    · rcases le_total 0 z.re with h | h
      · exact Or.inl ⟨z.re, h, by apply Complex.ext <;> simp [hz]⟩
      · exact Or.inr (Or.inr (Or.inl ⟨-z.re, by linarith, by apply Complex.ext <;> simp [hz]⟩))
  · rintro (⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩) <;> simp

/-- A subset `K` of a space cannot look, in planar charts at one point `p`, both like a line and
like two crossing lines. -/
theorem not_line_and_cross {K : Set S} {p : S} (e₁ e₂ : OpenPartialHomeomorph S ℂ)
    (h₁ : p ∈ e₁.source) (h₁0 : e₁ p = 0)
    (h₁K : e₁ '' (K ∩ e₁.source) = {z | z.im = 0} ∩ e₁.target)
    (h₂ : p ∈ e₂.source) (h₂0 : e₂ p = 0)
    (h₂K : e₂ '' (K ∩ e₂.source) = {z | z.re = 0 ∨ z.im = 0} ∩ e₂.target) : False := by
  rw [line_eq_rays] at h₁K
  rw [cross_eq_rays] at h₂K
  have hcard := card_eq_of_charts (D := {1, -1}) (D' := {1, Complex.I, -1, -Complex.I})
    (by simp) (by simp) e₁ e₂ h₁ h₁0 h₁K h₂ h₂0 h₂K
  have h2 : ({1, -1} : Finset ℂ).card = 2 := by
    rw [Finset.card_pair]
    norm_num [Complex.ext_iff]
  have h4 : ({1, Complex.I, -1, -Complex.I} : Finset ℂ).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair] <;>
      norm_num [Complex.ext_iff]
  omega

/-- If a subset `K` of a space looks, in planar charts at one point `p`, both like a line and
like the star with directions `D`, then `D` consists of two directions. -/
theorem card_eq_two_of_line {K : Set S} {p : S} {D : Finset ℂ} (hD : ∀ u ∈ D, ‖u‖ = 1)
    (e₁ e₂ : OpenPartialHomeomorph S ℂ) (h₁ : p ∈ e₁.source) (h₁0 : e₁ p = 0)
    (h₁K : e₁ '' (K ∩ e₁.source) = {z | z.im = 0} ∩ e₁.target)
    (h₂ : p ∈ e₂.source) (h₂0 : e₂ p = 0)
    (h₂K : e₂ '' (K ∩ e₂.source) = {z | ∃ u ∈ D, ∃ t : ℝ, 0 ≤ t ∧ z = t * u} ∩ e₂.target) :
    D.card = 2 := by
  rw [line_eq_rays] at h₁K
  have hcard := card_eq_of_charts (D := {1, -1}) (D' := D) (by simp) hD e₁ e₂ h₁ h₁0 h₁K h₂ h₂0 h₂K
  have h2 : ({1, -1} : Finset ℂ).card = 2 := by
    rw [Finset.card_pair]
    norm_num [Complex.ext_iff]
  omega

end MarkedSurface
