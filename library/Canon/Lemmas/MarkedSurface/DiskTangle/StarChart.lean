/-
The common star chart at a marked corner of a sweep.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.RayMaps
import Canon.Lemmas.MarkedSurface.DiskTangle.AddRay
import Canon.Lemmas.MarkedSurface.DiskTangle.StarRay
import Canon.Lemmas.MarkedSurface.DiskTangle.StarSide
import Canon.Lemmas.MarkedSurface.DiskTangle.Arcs
import Canon.Lemmas.MarkedSurface.DiskTangle.Basic
import Canon.Lemmas.MarkedSurface.DiskTangle.Room
import Canon.Lemmas.MarkedSurface.SphereCharts
import Canon.Lemmas.MarkedSurface.Parallel.FanChart

/-!
# The common star chart at a marked corner of a sweep

A sweep replaces an arc `α` of a diagram `K₀ ∪ α` by an arc `β`; the two arcs bound the lens
`B` and meet in its two corners.  At a marked corner `a` each of the diagrams `K₀ ∪ α` and
`K₀ ∪ β` is a star in a chart, but the two charts differ.  This file gives one chart at `a`,
planar or half-planar, for `K₀`, `α`, `β` and `B` together
(`MarkedSurface.IsSweep.exists_star_chart`).

The chart of the star `K₀ ∪ α` is first changed so that `β` becomes one more ray
(`PlanarAt.exists_star_insert`, `HalfPlanarAt.exists_star_insert`).  Near the corner `α` is one
ray of the star and `K₀` without the corner is the union of the other rays without the origin
(`IsSweep.exists_rays`).  A homeomorphism of the plane that commutes with the multiplication by
nonnegative reals then carries the rays of `α` and `β` to the rays through `1 + i` and `-1 + i`,
and the other rays to the rays of a star (`exists_dirs_of_map`).  In the interior of the surface
the lens is one of the two sectors between the rays of `α` and `β` (`IsDisk.exists_side`, once
the two rays are the halves of a line), and the homeomorphism is chosen so that this sector
becomes the cone `|re z| ≤ im z`.  On the boundary of the surface the lens is the sector between
the two rays in the half-plane (`IsSweep.mem_iff_of_halfPlane_chart`).
-/

open Set Topology Metric

namespace MarkedSurface

/-! ### Rays of the plane -/

/-- The star with one direction is a closed ray. -/
theorem mem_star_singleton_iff_exists_mul {w z : ℂ} :
    z ∈ star {w} ↔ ∃ t : ℝ, 0 ≤ t ∧ z = t * w := by
  simp [star]

/-- A homeomorphism of the plane that commutes with the multiplication by nonnegative reals maps
the ray through `w` onto the ray through `v`, if it sends `w` to a positive multiple of `v`. -/
theorem mem_star_singleton_iff_map (Ψ : ℂ ≃ₜ ℂ)
    (hΨ : ∀ (r : ℝ) (z : ℂ), 0 ≤ r → Ψ (r * z) = r * Ψ z) {w v : ℂ} {c : ℝ} (hc : 0 < c)
    (hv : Ψ w = c * v) (z : ℂ) : z ∈ star {w} ↔ ∃ t : ℝ, 0 ≤ t ∧ Ψ z = t * v := by
  rw [mem_star_singleton_iff_exists_mul]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t * c, mul_nonneg ht hc.le, ?_⟩
    rw [hΨ t w ht, hv]
    push_cast
    ring
  · rintro ⟨t, ht, hz⟩
    refine ⟨t / c, div_nonneg ht hc.le, Ψ.injective ?_⟩
    have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
    rw [hΨ _ w (div_nonneg ht hc.le), hv, hz]
    push_cast
    field_simp

/-- The ray from `0` through `1 + i`. -/
theorem exists_eq_mul_one_add_I_iff {z : ℂ} :
    (∃ t : ℝ, 0 ≤ t ∧ z = t * (1 + Complex.I)) ↔ z.re = z.im ∧ 0 ≤ z.im := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    simp [ht]
  · rintro ⟨h1, h2⟩
    exact ⟨z.im, h2, Complex.ext (by simp [h1]) (by simp)⟩

/-- The ray from `0` through `-1 + i`. -/
theorem exists_eq_mul_neg_one_add_I_iff {z : ℂ} :
    (∃ t : ℝ, 0 ≤ t ∧ z = t * (-1 + Complex.I)) ↔ z.re = -z.im ∧ 0 ≤ z.im := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    simp [ht]
  · rintro ⟨h1, h2⟩
    exact ⟨z.im, h2, Complex.ext (by simp [h1]) (by simp)⟩

/-- The ray from `0` through `1`. -/
theorem exists_eq_mul_one_iff {z : ℂ} :
    (∃ t : ℝ, 0 ≤ t ∧ z = t * 1) ↔ z.im = 0 ∧ 0 ≤ z.re := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    simp [ht]
  · rintro ⟨h1, h2⟩
    exact ⟨z.re, h2, Complex.ext (by simp) (by simp [h1])⟩

/-- The ray from `0` through `-1`. -/
theorem exists_eq_mul_neg_one_iff {z : ℂ} :
    (∃ t : ℝ, 0 ≤ t ∧ z = t * (-1)) ↔ z.im = 0 ∧ z.re ≤ 0 := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    simp [ht]
  · rintro ⟨h1, h2⟩
    exact ⟨-z.re, by linarith, Complex.ext (by simp) (by simp [h1])⟩

/-- A homeomorphism of the plane that fixes the origin is bounded below near the origin. -/
theorem exists_pos_forall_norm_map_lt (Ψ : ℂ ≃ₜ ℂ) (h0 : Ψ 0 = 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r > 0, ∀ z, ‖Ψ z‖ < r → ‖z‖ < ρ := by
  have h1 : Ψ.symm 0 = 0 := by
    rw [Homeomorph.symm_apply_eq, h0]
  obtain ⟨r, hr, h2⟩ := Metric.continuousAt_iff.1 Ψ.symm.continuous.continuousAt ρ hρ
  refine ⟨r, hr, fun z hz => ?_⟩
  have h3 := h2 (x := Ψ z) (by rwa [dist_zero_right])
  rwa [Ψ.symm_apply_apply, h1, dist_zero_right] at h3

/-- **Normalised directions.**  Let a homeomorphism `Ψ` of the plane commute with the
multiplication by nonnegative reals and send a direction `wα` of a star with unit directions
`D` to a positive multiple of `1 + i`, and a unit vector `u` that is not a direction of the star
to a positive multiple of `-1 + i`.  Then `Ψ` maps the rays of `wα` and `u` onto the rays
`re z = im z ≥ 0` and `re z = -im z ≥ 0`, and the other rays of the star onto the rays of a star
none of whose directions lies on these two rays. -/
theorem exists_dirs_of_map (Ψ : ℂ ≃ₜ ℂ) (hΨ : ∀ (r : ℝ) (z : ℂ), 0 ≤ r → Ψ (r * z) = r * Ψ z)
    {D : Finset ℂ} (hD : ∀ w ∈ D, ‖w‖ = 1) {wα u : ℂ} (hwα : ‖wα‖ = 1) (hu : ‖u‖ = 1)
    (huD : u ∉ D) {cα cβ : ℝ} (hcα : 0 < cα) (hcβ : 0 < cβ)
    (hα : Ψ wα = cα * (1 + Complex.I)) (hβ : Ψ u = cβ * (-1 + Complex.I)) :
    ∃ dirs : Finset ℂ, (∀ w ∈ dirs, ‖w‖ = 1 ∧ |w.re| ≠ w.im) ∧
      (∀ w ∈ dirs, ∃ v ∈ D, ∃ t : ℝ, 0 < t ∧ w = t * Ψ v) ∧
      (∀ z, z ∈ star (D.erase wα) ∧ z ≠ 0 ↔ Ψ z ∈ star dirs \ {0}) ∧
      (∀ z, z ∈ star {wα} ↔ (Ψ z).re = (Ψ z).im ∧ 0 ≤ (Ψ z).im) ∧
      ∀ z, z ∈ star {u} ↔ (Ψ z).re = -(Ψ z).im ∧ 0 ≤ (Ψ z).im := by
  have h0 : Ψ 0 = 0 := by simpa using hΨ 0 0 le_rfl
  have hne : ∀ z, z ≠ 0 → Ψ z ≠ 0 := fun z hz h => hz (Ψ.injective (h.trans h0.symm))
  have hrα : ∀ z, z ∈ star {wα} ↔ (Ψ z).re = (Ψ z).im ∧ 0 ≤ (Ψ z).im := fun z =>
    (mem_star_singleton_iff_map Ψ hΨ hcα hα z).trans exists_eq_mul_one_add_I_iff
  have hrβ : ∀ z, z ∈ star {u} ↔ (Ψ z).re = -(Ψ z).im ∧ 0 ≤ (Ψ z).im := fun z =>
    (mem_star_singleton_iff_map Ψ hΨ hcβ hβ z).trans exists_eq_mul_neg_one_add_I_iff
  have hD' : ∀ w ∈ D.erase wα, ‖w‖ = 1 := fun w hw => hD w (Finset.mem_of_mem_erase hw)
  refine ⟨(D.erase wα).image fun w => Ψ w / (‖Ψ w‖ : ℂ), fun w' hw' => ?_, fun w' hw' => ?_,
    fun z => ?_, hrα, hrβ⟩
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hw'
    have hw0 : w ≠ 0 := fun hw0 => by
      have h1 := hD' w hw
      rw [hw0, norm_zero] at h1
      exact zero_ne_one h1
    have hn : 0 < ‖Ψ w‖ := norm_pos_iff.2 (hne w hw0)
    have hwstar : w ∈ star (D.erase wα) := ⟨w, hw, 1, zero_le_one, by simp⟩
    refine ⟨?_, fun habs => ?_⟩
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hn.le, div_self hn.ne']
    · rw [Complex.div_ofReal_re, Complex.div_ofReal_im, abs_div, abs_of_pos hn,
        div_left_inj' hn.ne'] at habs
      have him : 0 ≤ (Ψ w).im := habs ▸ abs_nonneg _
      rcases abs_cases (Ψ w).re with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hw0 (eq_zero_of_mem_star_of_mem_star_singleton hD' hwα
          (Finset.notMem_erase wα D) hwstar ((hrα w).2 ⟨by rw [← h1, habs], him⟩))
      · have hwD : w ∈ star D := ⟨w, Finset.mem_of_mem_erase hw, 1, zero_le_one, by simp⟩
        exact hw0 (eq_zero_of_mem_star_of_mem_star_singleton hD hu huD hwD
          ((hrβ w).2 ⟨by rw [← habs, h1, neg_neg], him⟩))
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hw'
    have hw0 : w ≠ 0 := fun hw0 => by
      have h1 := hD' w hw
      rw [hw0, norm_zero] at h1
      exact zero_ne_one h1
    have hn : 0 < ‖Ψ w‖ := norm_pos_iff.2 (hne w hw0)
    refine ⟨w, Finset.mem_of_mem_erase hw, ‖Ψ w‖⁻¹, inv_pos.2 hn, ?_⟩
    rw [Complex.ofReal_inv, div_eq_inv_mul]
  · rw [mem_sdiff, mem_star_image_iff Ψ hΨ, mem_singleton_iff]
    exact and_congr_right fun _ => ⟨hne z, fun h hz => h (hz ▸ h0)⟩

variable {S : Type*} [TopologicalSpace S] [T2Space S] {M : Set S} {B K₀ α β : Set S} {a b : S}

/-! ### The arcs at the corner -/

/-- Near the first corner of a sweep the second arc meets the first diagram in the corner
only, and the second corner is not near. -/
theorem IsSweep.exists_nhds_inter_subset (h : IsSweep M B K₀ α β a b) :
    ∃ U ∈ 𝓝 a, β ∩ (K₀ ∪ α) ∩ U ⊆ {a} ∧ b ∉ U := by
  have hfin : ((K₀ ∩ (α ∪ β)) \ {a} ∪ {b}).Finite :=
    (h.isDiskTangle.finite_inter.subset sdiff_subset).union (finite_singleton b)
  refine ⟨((K₀ ∩ (α ∪ β)) \ {a} ∪ {b})ᶜ, hfin.isClosed.isOpen_compl.mem_nhds fun ha' => ?_, ?_,
    fun hb => hb (Or.inr rfl)⟩
  · rcases ha' with ha' | ha'
    · exact ha'.2 rfl
    · exact h.left.ne ha'
  · rintro x ⟨⟨hxβ, hxK | hxα⟩, hxU⟩
    · by_contra hxa
      exact hxU (Or.inl ⟨⟨hxK, Or.inr hxβ⟩, hxa⟩)
    · have h2 : x ∈ ({a, b} : Set S) := h.inter ▸ ⟨hxα, hxβ⟩
      rcases h2 with h2 | h2
      · exact h2
      · exact absurd (Or.inr h2) hxU

/-- In a chart at the corner `a` of a sweep in which the first diagram `K₀ ∪ α` is a star, the
arc `α` is near `a` one ray of the star, and `K₀` without `a` is the union of the other rays
without the origin.  The chart takes values in a space `Y` with an embedding `c` in the plane:
the plane itself, or the closed upper half-plane. -/
theorem IsSweep.exists_rays {Y : Type*} [TopologicalSpace Y] {c : Y → ℂ}
    (h : IsSweep M B K₀ α β a b) (hc : IsEmbedding c) (e : OpenPartialHomeomorph S Y)
    (hae : a ∈ e.source) (ha0 : c (e a) = 0) {D : Finset ℂ} (hD : ∀ u ∈ D, ‖u‖ = 1)
    (hstar : ∀ x ∈ e.source, (x ∈ K₀ ∪ α ↔ c (e x) ∈ star D)) :
    ∃ wα ∈ D, ∃ ρ > 0,
      (∀ x ∈ e.source, ‖c (e x)‖ < ρ → (x ∈ α ↔ c (e x) ∈ star {wα})) ∧
      ∀ x ∈ e.source, ‖c (e x)‖ < ρ →
        (x ∈ K₀ \ {a} ↔ c (e x) ∈ star (D.erase wα) ∧ c (e x) ≠ 0) := by
  have hinj : ∀ x ∈ e.source, c (e x) = 0 → x = a := fun x hx h0 =>
    e.injOn hx hae (hc.injective (h0.trans ha0.symm))
  obtain ⟨wα, hwα, r₁, hr₁, hα⟩ := exists_ray_of_isArc hc e hae ha0 h.left hD
    fun x hx => (hstar x hx.2).1 (Or.inr hx.1)
  have hfin : ((K₀ ∩ (α ∪ β)) \ {a}).Finite := h.isDiskTangle.finite_inter.subset sdiff_subset
  have hN : ((K₀ ∩ (α ∪ β)) \ {a})ᶜ ∈ 𝓝 a :=
    hfin.isClosed.isOpen_compl.mem_nhds fun ha' => ha'.2 rfl
  obtain ⟨r₂, hr₂, hfar⟩ := exists_pos_forall_norm_lt_mem hc e hae hN
  refine ⟨wα, hwα, min r₁ r₂, lt_min hr₁ hr₂,
    fun x hx hxρ => hα x hx (hxρ.trans_le (min_le_left _ _)), fun x hx hxρ => ⟨?_, ?_⟩⟩
  · rintro ⟨hxK, hxa⟩
    have hxα : x ∉ α := fun hxα =>
      hfar x hx (by rw [ha0, sub_zero]; exact hxρ.trans_le (min_le_right _ _))
        ⟨⟨hxK, Or.inl hxα⟩, hxa⟩
    obtain ⟨u, hu, t, ht, hut⟩ := (hstar x hx).1 (Or.inl hxK)
    refine ⟨⟨u, Finset.mem_erase.2 ⟨fun huw => hxα ?_, hu⟩, t, ht, hut⟩,
      fun h0 => hxa (hinj x hx h0)⟩
    exact (hα x hx (hxρ.trans_le (min_le_left _ _))).2
      ⟨wα, Finset.mem_singleton_self _, t, ht, huw ▸ hut⟩
  · rintro ⟨hz, h0⟩
    have hzD : c (e x) ∈ star D := by
      obtain ⟨u, hu, t, ht, hut⟩ := hz
      exact ⟨u, Finset.mem_of_mem_erase hu, t, ht, hut⟩
    refine ⟨((hstar x hx).2 hzD).resolve_right fun hxα => h0 ?_, fun hxa => h0 (hxa ▸ ha0)⟩
    exact eq_zero_of_mem_star_of_mem_star_singleton
      (fun w hw => hD w (Finset.mem_of_mem_erase hw)) (hD wα hwα) (Finset.notMem_erase wα D) hz
      ((hα x hx (hxρ.trans_le (min_le_left _ _))).1 hxα)

/-! ### The corner in the interior of the surface -/

/-- The common star chart at a corner of a sweep at which the first diagram is a star in a
planar chart. -/
theorem IsSweep.exists_star_chart_of_planarAt (h : IsSweep M B K₀ α β a b) {D : Finset ℂ}
    (hD : ∀ u ∈ D, ‖u‖ = 1) (hX : PlanarAt (K₀ ∪ α) a (star D)) :
    ∃ dirs : Finset ℂ, (∀ w ∈ dirs, ‖w‖ = 1 ∧ |w.re| ≠ w.im) ∧
      ∃ e : OpenPartialHomeomorph S ℂ, a ∈ e.source ∧ e a = 0 ∧
        e '' ((K₀ \ {a}) ∩ e.source) = (star dirs \ {0}) ∩ e.target ∧
        e '' (α ∩ e.source) = {z | z.re = z.im ∧ 0 ≤ z.im} ∩ e.target ∧
        e '' (β ∩ e.source) = {z | z.re = -z.im ∧ 0 ≤ z.im} ∩ e.target ∧
        e '' (B ∩ e.source) = {z | |z.re| ≤ z.im} ∩ e.target := by
  obtain ⟨U, hU, hAX, -⟩ := h.exists_nhds_inter_subset
  obtain ⟨e, u, hae, ha0, -, -, hu, huD, hstar, hβ⟩ := hX.exists_star_insert hD h.right hU hAX
  obtain ⟨wα, hwα, ρ, hρ, hα, hK⟩ := h.exists_rays IsEmbedding.id e hae ha0 hD hstar
  -- the two rays become the two halves of the real axis
  obtain ⟨Φ, hΦ, c, hc, hΦα, hΦu⟩ :=
    exists_homeomorph_rays_real (hD wα hwα) hu fun hwu => huD (hwu ▸ hwα)
  have hΦ0 : Φ 0 = 0 := by simpa using hΦ 0 0 le_rfl
  have hα' : ∀ x ∈ e.source, ‖e x‖ < ρ → (x ∈ α ↔ (Φ (e x)).im = 0 ∧ 0 ≤ (Φ (e x)).re) :=
    fun x hx hxρ => (hα x hx hxρ).trans
      ((mem_star_singleton_iff_map Φ hΦ hc (by rw [hΦα, mul_one]) _).trans exists_eq_mul_one_iff)
  have hβ' : ∀ x ∈ e.source, (x ∈ β ↔ (Φ (e x)).im = 0 ∧ (Φ (e x)).re ≤ 0) :=
    fun x hx => (hβ x hx).trans
      ((mem_star_singleton_iff_map Φ hΦ hc (by rw [hΦu, mul_neg_one]) _).trans
        exists_eq_mul_neg_one_iff)
  -- a chart in which the boundary of the lens is the imaginary axis: the side of the lens
  obtain ⟨r, hr, s, hs, -, hB⟩ := h.disk.exists_side h.isOpen
    ((e.restrOpen _ (e.isOpen_inter_preimage (isOpen_ball (x := (0 : ℂ)) (ε := ρ)))).transHomeomorph
      (Φ.trans (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero)))
    (p := a) ⟨hae, hae, by rw [mem_preimage, ha0]; exact mem_ball_self hρ⟩
    (by
      show Complex.I * Φ (e a) = 0
      rw [ha0, hΦ0, mul_zero])
    ((image_inter_source_eq_iff _).2 fun x hx => by
      have hxρ : ‖e x‖ < ρ := mem_ball_zero_iff.1 hx.2.2
      show x ∈ α ∪ β ↔ (Complex.I * Φ (e x)).re = 0
      rw [mem_union, hα' x hx.1 hxρ, hβ' x hx.1, Complex.I_mul_re, neg_eq_zero]
      constructor
      · rintro (h1 | h1) <;> exact h1.1
      · intro h1
        rcases le_total 0 (Φ (e x)).re with h2 | h2
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩)
  have hB' : ∀ x ∈ e.source, ‖e x‖ < ρ → ‖Φ (e x)‖ < r →
      (x ∈ B ↔ 0 ≤ -s * (Φ (e x)).im) := by
    intro x hx hxρ hxr
    have h1 := hB x ⟨hx, hx, mem_ball_zero_iff.2 hxρ⟩
      (by
        show Complex.I * Φ (e x) ∈ ball (0 : ℂ) r
        rwa [mem_ball_zero_iff, norm_mul, Complex.norm_I, one_mul])
    rw [h1]
    show 0 ≤ s * (Complex.I * Φ (e x)).re ↔ _
    rw [Complex.I_mul_re, mul_neg, neg_mul]
  -- the side of the lens becomes the cone
  obtain ⟨F, hF, hF1, hF2, hFcone⟩ := exists_homeomorph_cone_of_sign (s := -s)
    (by rcases hs with rfl | rfl <;> simp)
  have hΨ : ∀ (t : ℝ) (z : ℂ), 0 ≤ t → (Φ.trans F) (t * z) = t * (Φ.trans F) z :=
    fun t z ht => by
      show F (Φ (t * z)) = t * F (Φ z)
      rw [hΦ t z ht, hF t _ ht]
  have hΨα : (Φ.trans F) wα = c * (1 + Complex.I) := by
    show F (Φ wα) = c * (1 + Complex.I)
    rw [hΦα, ← hF1, ← hF c 1 hc.le, mul_one]
  have hΨu : (Φ.trans F) u = c * (-1 + Complex.I) := by
    show F (Φ u) = c * (-1 + Complex.I)
    rw [hΦu, ← hF2, ← hF c (-1) hc.le, mul_neg_one]
  obtain ⟨dirs, hdirs, -, hKΨ, hαΨ, hβΨ⟩ :=
    exists_dirs_of_map (Φ.trans F) hΨ hD (hD wα hwα) hu huD hc hc hΨα hΨu
  have hopen : IsOpen (ball (0 : ℂ) ρ ∩ Φ ⁻¹' ball (0 : ℂ) r) :=
    isOpen_ball.inter (isOpen_ball.preimage Φ.continuous)
  refine ⟨dirs, hdirs, (e.restrOpen _ (e.isOpen_inter_preimage hopen)).transHomeomorph
    (Φ.trans F), ⟨hae, hae, ?_⟩, ?_, (image_inter_source_eq_iff _).2 fun x hx => ?_,
    (image_inter_source_eq_iff _).2 fun x hx => ?_,
    (image_inter_source_eq_iff _).2 fun x hx => ?_,
    (image_inter_source_eq_iff _).2 fun x hx => ?_⟩
  · rw [mem_preimage, ha0]
    exact ⟨mem_ball_self hρ, by rw [mem_preimage, hΦ0]; exact mem_ball_self hr⟩
  · show F (Φ (e a)) = 0
    rw [ha0]
    simpa using hΨ 0 0 le_rfl
  · exact (hK x hx.1 (mem_ball_zero_iff.1 hx.2.2.1)).trans (hKΨ (e x))
  · exact (hα x hx.1 (mem_ball_zero_iff.1 hx.2.2.1)).trans (hαΨ (e x))
  · exact (hβ x hx.1).trans (hβΨ (e x))
  · exact (hB' x hx.1 (mem_ball_zero_iff.1 hx.2.2.1) (mem_ball_zero_iff.1 hx.2.2.2)).trans
      (hFcone (Φ (e x))).symm

/-! ### The corner on the boundary of the surface -/

/-- The common star chart at a corner of a sweep at which the first diagram is a star in a
half-planar chart. -/
theorem IsSweep.exists_star_chart_of_halfPlanarAt (h : IsSweep M B K₀ α β a b) {D : Finset ℂ}
    (hD : ∀ u ∈ D, ‖u‖ = 1) (hD' : ∀ u ∈ D, 0 < u.im)
    (hX : HalfPlanarAt (K₀ ∪ α) a (star D)) :
    ∃ dirs : Finset ℂ, (∀ w ∈ dirs, ‖w‖ = 1 ∧ |w.re| ≠ w.im) ∧ (∀ w ∈ dirs, 0 < w.im) ∧
      ∃ e : OpenPartialHomeomorph S halfPlane, a ∈ e.source ∧ (e a : ℂ) = 0 ∧
        e '' ((K₀ \ {a}) ∩ e.source) =
          (fun z : halfPlane => (z : ℂ)) ⁻¹' (star dirs \ {0}) ∩ e.target ∧
        e '' (α ∩ e.source) =
          (fun z : halfPlane => (z : ℂ)) ⁻¹' {z | z.re = z.im ∧ 0 ≤ z.im} ∩ e.target ∧
        e '' (β ∩ e.source) =
          (fun z : halfPlane => (z : ℂ)) ⁻¹' {z | z.re = -z.im ∧ 0 ≤ z.im} ∩ e.target ∧
        e '' (B ∩ e.source) =
          (fun z : halfPlane => (z : ℂ)) ⁻¹' {z | |z.re| ≤ z.im} ∩ e.target := by
  obtain ⟨U, hU, hAX, hbU⟩ := h.exists_nhds_inter_subset
  obtain ⟨e, u, hae, ha0, -, htgt, hu, hui, huD, hstar, hβ⟩ :=
    hX.exists_star_insert hD hD' h.right hU hAX fun x hx hxa => by
      obtain ⟨f, hf, -⟩ := h.planarAt_line (Or.inr hx.1) hxa fun hxb => hbU (hxb ▸ hx.2)
      exact ⟨f, hf⟩
  obtain ⟨wα, hwα, ρ, hρ, hα, hK⟩ := h.exists_rays IsEmbedding.subtypeVal e hae ha0 hD hstar
  -- the two rays become the rays through `1 + i` and `-1 + i`
  obtain ⟨T, hT, hTim, hTα, hTu⟩ := exists_homeomorph_rays_halfPlane (hD wα hwα) hu
    (fun hwu => huD (hwu ▸ hwα)) (hD' wα hwα) hui
  have hT0 : T 0 = 0 := by simpa using hT 0 0 le_rfl
  obtain ⟨dirs, hdirs, hdirs', hKT, hαT, hβT⟩ :=
    exists_dirs_of_map T hT hD (hD wα hwα) hu huD (hD' wα hwα) hui hTα hTu
  obtain ⟨r, hr, hrT⟩ := exists_pos_forall_norm_map_lt T hT0 (lt_min hρ one_pos)
  have hopen : IsOpen {z : halfPlane | ‖T z‖ < r} :=
    isOpen_lt (continuous_norm.comp (T.continuous.comp continuous_subtype_val)) continuous_const
  -- the chart
  obtain ⟨T', hT'⟩ : ∃ T' : halfPlane ≃ₜ halfPlane, ∀ z, (T' z : ℂ) = T z :=
    ⟨T.subtype fun z => by
      show 0 ≤ z.im ↔ 0 ≤ (T z).im
      rw [hTim], fun z => rfl⟩
  have hT'symm : ∀ z : halfPlane, T (T'.symm z : ℂ) = z := fun z => by
    rw [← hT', T'.apply_symm_apply]
  have key : ∃ e₂ : OpenPartialHomeomorph S halfPlane,
      e₂.source = e.source ∩ (e.source ∩ e ⁻¹' {z : halfPlane | ‖T z‖ < r}) ∧
      e₂.target = {z : halfPlane | ‖(z : ℂ)‖ < r} ∧ ∀ x, (e₂ x : ℂ) = T (e x) := by
    refine ⟨(e.restrOpen _ (e.isOpen_inter_preimage hopen)).transHomeomorph T', rfl, ?_,
      fun x => hT' (e x)⟩
    ext z
    show T'.symm z ∈ e.target ∩ e.symm ⁻¹' (e.source ∩ e ⁻¹' {z : halfPlane | ‖T z‖ < r}) ↔
      ‖(z : ℂ)‖ < r
    constructor
    · rintro ⟨h1, -, h2⟩
      rw [mem_preimage, e.right_inv h1] at h2
      have h3 : ‖T (T'.symm z : ℂ)‖ < r := h2
      rwa [hT'symm] at h3
    · intro hz
      have h1 : T'.symm z ∈ e.target := by
        rw [htgt]
        exact (hrT _ (by rwa [hT'symm])).trans_le (min_le_right _ _)
      refine ⟨h1, e.map_target h1, ?_⟩
      rw [mem_preimage, e.right_inv h1]
      show ‖T (T'.symm z : ℂ)‖ < r
      rwa [hT'symm]
  obtain ⟨e₂, hsrc, htgt₂, he₂⟩ := key
  have hxρ : ∀ x ∈ e₂.source, ‖(e x : ℂ)‖ < ρ := fun x hx => by
    rw [hsrc] at hx
    exact (hrT _ hx.2.2).trans_le (min_le_left _ _)
  have hx₁ : ∀ x ∈ e₂.source, x ∈ e.source := fun x hx => by
    rw [hsrc] at hx
    exact hx.1
  have him : ∀ x, 0 ≤ (e₂ x : ℂ).im := fun x => (e₂ x).2
  have hα₂ : ∀ x ∈ e₂.source, (x ∈ α ↔ (e₂ x : ℂ).re = (e₂ x : ℂ).im ∧ 0 ≤ (e₂ x : ℂ).im) :=
    fun x hx => by
      rw [he₂]
      exact (hα x (hx₁ x hx) (hxρ x hx)).trans (hαT _)
  have hβ₂ : ∀ x ∈ e₂.source, (x ∈ β ↔ (e₂ x : ℂ).re = -(e₂ x : ℂ).im ∧ 0 ≤ (e₂ x : ℂ).im) :=
    fun x hx => by
      rw [he₂]
      exact (hβ x (hx₁ x hx)).trans (hβT _)
  have hae₂ : a ∈ e₂.source := by
    rw [hsrc]
    refine ⟨hae, hae, ?_⟩
    show ‖T (e a)‖ < r
    rwa [ha0, hT0, norm_zero]
  have hB := h.mem_iff_of_halfPlane_chart e₂ hae₂ hr htgt₂
    (fun x hx => (hα₂ x hx).trans (and_iff_left (him x)))
    (fun x hx => (hβ₂ x hx).trans (and_iff_left (him x)))
  refine ⟨dirs, hdirs, fun w hw => ?_, e₂, hae₂, by rw [he₂, ha0, hT0],
    (image_inter_source_eq_iff _).2 fun x hx => ?_,
    (image_inter_source_eq_iff _).2 hα₂, (image_inter_source_eq_iff _).2 hβ₂,
    (image_inter_source_eq_iff _).2 hB⟩
  · obtain ⟨v, hv, t, ht, rfl⟩ := hdirs' w hw
    rw [Complex.im_ofReal_mul, hTim]
    exact mul_pos ht (hD' v hv)
  · show x ∈ K₀ \ {a} ↔ (e₂ x : ℂ) ∈ star dirs \ {0}
    rw [he₂]
    exact (hK x (hx₁ x hx) (hxρ x hx)).trans (hKT _)

/-! ### The common star chart -/

/-- **The common star chart.**  At a marked corner `a` of a sweep there is one chart of the
surface at `a`, planar or half-planar, in which the rest `K₀` of the diagram is a star off `a`
(the corner may be an isolated point of `K₀`), the arcs `α`, `β` are the rays `re z = im z ≥ 0`
and `re z = -im z ≥ 0`, and the lens is the cone `|re z| ≤ im z` between them. -/
theorem IsSweep.exists_star_chart {B K₀ α β : Set S} {a b : S}
    (h : IsSweep M B K₀ α β a b) (ha : a ∈ M) :
    ∃ dirs : Finset ℂ, (∀ w ∈ dirs, ‖w‖ = 1 ∧ |w.re| ≠ w.im) ∧
      ((∃ e : OpenPartialHomeomorph S ℂ, a ∈ e.source ∧ e a = 0 ∧
          e '' ((K₀ \ {a}) ∩ e.source) = (star dirs \ {0}) ∩ e.target ∧
          e '' (α ∩ e.source) = {z | z.re = z.im ∧ 0 ≤ z.im} ∩ e.target ∧
          e '' (β ∩ e.source) = {z | z.re = -z.im ∧ 0 ≤ z.im} ∩ e.target ∧
          e '' (B ∩ e.source) = {z | |z.re| ≤ z.im} ∩ e.target) ∨
        ((∀ w ∈ dirs, 0 < w.im) ∧ ∃ e : OpenPartialHomeomorph S halfPlane, a ∈ e.source ∧
          (e a : ℂ) = 0 ∧
          e '' ((K₀ \ {a}) ∩ e.source) =
            (fun z : halfPlane => (z : ℂ)) ⁻¹' (star dirs \ {0}) ∩ e.target ∧
          e '' (α ∩ e.source) =
            (fun z : halfPlane => (z : ℂ)) ⁻¹' {z | z.re = z.im ∧ 0 ≤ z.im} ∩ e.target ∧
          e '' (β ∩ e.source) =
            (fun z : halfPlane => (z : ℂ)) ⁻¹' {z | z.re = -z.im ∧ 0 ≤ z.im} ∩ e.target ∧
          e '' (B ∩ e.source) =
            (fun z : halfPlane => (z : ℂ)) ⁻¹' {z | |z.re| ≤ z.im} ∩ e.target)) := by
  obtain ⟨D, -, hD, hX | ⟨hD', hX⟩⟩ := h.diagram_left.marked a (Or.inr h.left.left_mem) ha
  · obtain ⟨dirs, hdirs, he⟩ := h.exists_star_chart_of_planarAt hD hX
    exact ⟨dirs, hdirs, Or.inl he⟩
  · obtain ⟨dirs, hdirs, hdirs', he⟩ := h.exists_star_chart_of_halfPlanarAt hD hD' hX
    exact ⟨dirs, hdirs, Or.inr ⟨hdirs', he⟩⟩

end MarkedSurface
