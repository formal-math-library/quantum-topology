/-
Crossing charts of two sets on a surface: their quarter discs do not depend on the chart.
-/
import Canon.Manifold3.PointedHeegaardDiagram
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.PathConnected

/-!
# Crossing charts and the corners of a region

A crossing chart at a point `p` common to two sets `A` and `B` on a surface `S` identifies a
neighbourhood of `p` with the unit disc, `A` with the real axis and `B` with the imaginary
axis; it cuts out four quarter discs at `p`.  Two crossing charts at the same point give the
same four quarters near `p`, up to a permutation.  Hence the number of the quarters at the
crossings that lie in a given region, the number of corners of the region, does not depend on
the charts.

## Main results

* `Manifold3.IsCrossingChart.exists_perm`: the quarters of two crossing charts at one point
  correspond by a permutation, region by region.
* `Manifold3.encard_corner_eq`: two families of crossing charts count the same number of
  corners in a region.
* `Manifold3.isPolygonRegion_iff_forall`: a region is a polygon with `n` corners if and only
  if it is an open disc in which every family of crossing charts counts `n` corners.
-/

namespace Manifold3

open Set Topology HeegaardFloer

/-- The four quarters are numbered by the integers modulo four. -/
theorem quarter_cases (j : ZMod 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  revert j
  decide

/-- Membership in a quarter of the unit disc by the signs of the real and imaginary parts. -/
theorem mem_sector_iff (j : ZMod 4) (z : ℂ) :
    z ∈ sector j ↔ ‖z‖ < 1 ∧ 0 < (-1 : ℝ) ^ ((j.val + 1) / 2) * z.re ∧
      0 < (-1 : ℝ) ^ (j.val / 2) * z.im := by
  have h1 : (1 : ZMod 4).val = 1 := rfl
  have h2 : (2 : ZMod 4).val = 2 := rfl
  have h3 : (3 : ZMod 4).val = 3 := rfl
  rcases quarter_cases j with rfl | rfl | rfl | rfl
  · simp [sector]
  · simp [sector, h1, and_comm]
  · simp [sector, h2, pow_two]
  · simp [sector, h3, pow_succ, and_comm]

/-- Every quarter lies in the open unit disc. -/
theorem sector_subset_ball (j : ZMod 4) : sector j ⊆ Metric.ball 0 1 := fun z hz => by
  simpa using ((mem_sector_iff j z).1 hz).1

/-- A point of a quarter is off the imaginary axis. -/
theorem re_ne_zero_of_mem_sector {j : ZMod 4} {z : ℂ} (hz : z ∈ sector j) : z.re ≠ 0 := by
  have h := ((mem_sector_iff j z).1 hz).2.1
  intro h0
  simp [h0] at h

/-- A point of a quarter is off the real axis. -/
theorem im_ne_zero_of_mem_sector {j : ZMod 4} {z : ℂ} (hz : z ∈ sector j) : z.im ≠ 0 := by
  have h := ((mem_sector_iff j z).1 hz).2.2
  intro h0
  simp [h0] at h

/-- A point of the open unit disc off both axes lies in a quarter. -/
theorem exists_mem_sector {z : ℂ} (hz : ‖z‖ < 1) (hre : z.re ≠ 0) (him : z.im ≠ 0) :
    ∃ j, z ∈ sector j := by
  have h1 : (1 : ZMod 4).val = 1 := rfl
  have h2 : (2 : ZMod 4).val = 2 := rfl
  have h3 : (3 : ZMod 4).val = 3 := rfl
  rcases lt_or_gt_of_ne hre with hr | hr <;> rcases lt_or_gt_of_ne him with hi | hi
  · exact ⟨2, (mem_sector_iff 2 z).2 ⟨hz, by simpa [h2] using hr, by simpa [h2] using hi⟩⟩
  · exact ⟨1, (mem_sector_iff 1 z).2 ⟨hz, by simpa [h1] using hr, by simpa [h1] using hi⟩⟩
  · exact ⟨3, (mem_sector_iff 3 z).2 ⟨hz, by simpa [h3] using hr, by simpa [h3] using hi⟩⟩
  · exact ⟨0, (mem_sector_iff 0 z).2 ⟨hz, by simpa using hr, by simpa using hi⟩⟩

/-- Different quarters are disjoint. -/
theorem sector_eq_of_mem {j j' : ZMod 4} {z : ℂ} (hz : z ∈ sector j) (hz' : z ∈ sector j') :
    j = j' := by
  have h1 : (1 : ZMod 4).val = 1 := rfl
  have h2 : (2 : ZMod 4).val = 2 := rfl
  have h3 : (3 : ZMod 4).val = 3 := rfl
  have h := (mem_sector_iff j z).1 hz
  have h' := (mem_sector_iff j' z).1 hz'
  rcases quarter_cases j with rfl | rfl | rfl | rfl <;>
    rcases quarter_cases j' with rfl | rfl | rfl | rfl <;>
    first
      | rfl
      | (exfalso; simp [h1, h2, h3] at h h'; linarith [h.2.1, h.2.2, h'.2.1, h'.2.2])

/-- Every quarter is convex. -/
theorem convex_sector (j : ZMod 4) : Convex ℝ (sector j) := by
  have h : sector j = Metric.ball 0 1 ∩
      ((LinearMap.mulRight ℝ ((-Complex.I) ^ j.val)) ⁻¹' {c : ℂ | 0 < c.re} ∩
        (LinearMap.mulRight ℝ ((-Complex.I) ^ j.val)) ⁻¹' {c : ℂ | 0 < c.im}) := by
    ext z
    simp [sector]
  rw [h]
  exact (convex_ball 0 1).inter (((convex_halfSpace_re_gt 0).linear_preimage _).inter
    ((convex_halfSpace_im_gt 0).linear_preimage _))

/-- A quarter contains, with a point, the segment from the centre to it, the centre excepted. -/
theorem smul_mem_sector {j : ZMod 4} {z : ℂ} (hz : z ∈ sector j) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t ≤ 1) : (t : ℂ) * z ∈ sector j := by
  rw [mem_sector_iff] at hz ⊢
  obtain ⟨h1, h2, h3⟩ := hz
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    calc t * ‖z‖ ≤ 1 * ‖z‖ := by gcongr
      _ < 1 := by simpa using h1
  · have : (-1 : ℝ) ^ ((j.val + 1) / 2) * ((t : ℂ) * z).re =
        t * ((-1 : ℝ) ^ ((j.val + 1) / 2) * z.re) := by simp; ring
    rw [this]; positivity
  · have : (-1 : ℝ) ^ (j.val / 2) * ((t : ℂ) * z).im = t * ((-1 : ℝ) ^ (j.val / 2) * z.im) := by
      simp; ring
    rw [this]; positivity

/-- Every quarter has a point. -/
theorem sector_nonempty (j : ZMod 4) : (sector j).Nonempty := by
  have h1 : (1 : ZMod 4).val = 1 := rfl
  have h2 : (2 : ZMod 4).val = 2 := rfl
  have h3 : (3 : ZMod 4).val = 3 := rfl
  have hn : ∀ a b : ℝ, a ^ 2 = 1 / 4 → b ^ 2 = 1 / 4 → ‖(⟨a, b⟩ : ℂ)‖ < 1 := by
    intro a b ha hb
    rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_lt' (by norm_num)]
    nlinarith
  rcases quarter_cases j with rfl | rfl | rfl | rfl
  · exact ⟨⟨1 / 2, 1 / 2⟩, (mem_sector_iff 0 _).2 ⟨hn _ _ (by norm_num) (by norm_num),
      by norm_num, by norm_num⟩⟩
  · exact ⟨⟨-1 / 2, 1 / 2⟩, (mem_sector_iff 1 _).2 ⟨hn _ _ (by norm_num) (by norm_num),
      by norm_num [h1], by norm_num [h1]⟩⟩
  · exact ⟨⟨-1 / 2, -1 / 2⟩, (mem_sector_iff 2 _).2 ⟨hn _ _ (by norm_num) (by norm_num),
      by norm_num [h2], by norm_num [h2]⟩⟩
  · exact ⟨⟨1 / 2, -1 / 2⟩, (mem_sector_iff 3 _).2 ⟨hn _ _ (by norm_num) (by norm_num),
      by norm_num [h3], by norm_num [h3]⟩⟩

/-- A connected subset of the unit disc that misses both axes and meets a quarter lies in that
quarter. -/
theorem subset_sector_of_isPreconnected {G : Set ℂ} (hG : IsPreconnected G)
    (hb : G ⊆ Metric.ball 0 1) (hre : ∀ z ∈ G, z.re ≠ 0) (him : ∀ z ∈ G, z.im ≠ 0) {z₀ : ℂ}
    (h₀ : z₀ ∈ G) {j : ZMod 4} (hj : z₀ ∈ sector j) : G ⊆ sector j := by
  intro z hz
  obtain ⟨-, h2, h3⟩ := (mem_sector_iff j z₀).1 hj
  have key : ∀ (s : ℝ) (f : ℂ → ℝ), Continuous f → s ≠ 0 → (∀ z ∈ G, f z ≠ 0) →
      0 < s * f z₀ → 0 < s * f z := by
    intro s f hf hs hne h0
    by_contra hlt
    have h := hG.intermediate_value hz h₀ (f := fun z => s * f z)
      (continuous_const.mul hf).continuousOn
    obtain ⟨z', hz', h'⟩ := h ⟨not_lt.1 hlt, h0.le⟩
    exact hne z' hz' (by simpa [hs] using h')
  refine (mem_sector_iff j z).2 ⟨by simpa using hb hz, ?_, ?_⟩
  · exact key _ _ Complex.continuous_re (pow_ne_zero _ (by norm_num)) hre h2
  · exact key _ _ Complex.continuous_im (pow_ne_zero _ (by norm_num)) him h3

variable {M : Type*} [TopologicalSpace M] {S A B : Set M} {p : M}
  {c c' : OpenPartialHomeomorph S ℂ}

/-- The quarter discs of a crossing chart lie on the surface off the two sets. -/
theorem IsCrossingChart.cornerSet_subset (hc : IsCrossingChart S A B p c) (j : ZMod 4) :
    cornerSet c j ⊆ S \ (A ∪ B) := by
  rintro _ ⟨z, hz, rfl⟩
  have hz1 := sector_subset_ball j hz
  refine ⟨(c.symm z).2, ?_⟩
  rintro (h | h)
  · exact im_ne_zero_of_mem_sector hz ((hc.2.2 z hz1).1.1 h)
  · exact re_ne_zero_of_mem_sector hz ((hc.2.2 z hz1).2.1 h)

/-- The quarter discs of a crossing chart are connected. -/
theorem IsCrossingChart.isPreconnected_cornerSet (hc : IsCrossingChart S A B p c) (j : ZMod 4) :
    IsPreconnected (cornerSet c j) := by
  refine (convex_sector j).isPreconnected.image _ ?_
  refine continuous_subtype_val.comp_continuousOn (c.continuousOn_symm.mono ?_)
  rw [hc.1]
  exact sector_subset_ball j

/-- The quarter discs of a crossing chart are not empty. -/
theorem cornerSet_nonempty (c : OpenPartialHomeomorph S ℂ) (j : ZMod 4) :
    (cornerSet c j).Nonempty :=
  (sector_nonempty j).image _

/-- A quarter disc of a crossing chart lies in a region as soon as it meets it. -/
theorem IsCrossingChart.cornerSet_subset_iff (hc : IsCrossingChart S A B p c) (j : ZMod 4)
    (y : M) :
    cornerSet c j ⊆ connectedComponentIn (S \ (A ∪ B)) y ↔
      (cornerSet c j ∩ connectedComponentIn (S \ (A ∪ B)) y).Nonempty := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := cornerSet_nonempty c j
    exact ⟨x, hx, h hx⟩
  · rintro ⟨x, hx, hxy⟩
    rw [connectedComponentIn_eq hxy]
    exact (hc.isPreconnected_cornerSet j).subset_connectedComponentIn hx (hc.cornerSet_subset j)

/-- A point of a quarter of the unit disc in the disc of radius `r`. -/
theorem exists_mem_sector_inter_ball (j : ZMod 4) {r : ℝ} (hr : 0 < r) :
    (sector j ∩ Metric.ball 0 r).Nonempty := by
  obtain ⟨z, hz⟩ := sector_nonempty j
  have h1 := ((mem_sector_iff j z).1 hz).1
  refine ⟨((min (r / 2) 1 : ℝ) : ℂ) * z,
    smul_mem_sector hz (lt_min (by positivity) one_pos) (min_le_right _ _), ?_⟩
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (lt_min (by positivity) one_pos).le]
  have h2 : min (r / 2) 1 ≤ r / 2 := min_le_left _ _
  have h3 : 0 < min (r / 2) 1 := lt_min (by positivity) one_pos
  nlinarith [norm_nonneg z]

/-- Two crossing charts at one point have the same quarter discs near the point, up to a
permutation: every quarter of one chart meets the corresponding quarter of the other. -/
theorem IsCrossingChart.exists_perm_inter_nonempty (hc : IsCrossingChart S A B p c)
    (hc' : IsCrossingChart S A B p c') :
    ∃ σ : Equiv.Perm (ZMod 4), ∀ j, (cornerSet c j ∩ cornerSet c' (σ j)).Nonempty := by
  have h0 : (0 : ℂ) ∈ c.target := by rw [hc.1]; simp
  have h0' : (0 : ℂ) ∈ c'.target := by rw [hc'.1]; simp
  have hpp : c.symm 0 = c'.symm 0 := Subtype.ext (hc.2.1.trans hc'.2.1.symm)
  have hsrc : c'.symm 0 ∈ c.source := hpp ▸ c.map_target h0
  -- a small disc of the second chart inside the domain of the first
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1
    ((c'.continuousAt_symm h0').preimage_mem_nhds (c.open_source.mem_nhds hsrc))
  set r := min ε 1 with hr
  have hr0 : 0 < r := lt_min hε one_pos
  have hrs : ∀ z ∈ Metric.ball (0 : ℂ) r, c'.symm z ∈ c.source := fun z hz =>
    hεs (Metric.ball_subset_ball (min_le_left _ _) hz)
  have hr1 : Metric.ball (0 : ℂ) r ⊆ Metric.ball 0 1 :=
    Metric.ball_subset_ball (min_le_right _ _)
  -- the transition map sends a small quarter into one quarter
  have hT : ∀ j' : ZMod 4, ∃ j : ZMod 4,
      ∀ z ∈ sector j' ∩ Metric.ball 0 r, c (c'.symm z) ∈ sector j := by
    intro j'
    set G := (fun z => c (c'.symm z)) '' (sector j' ∩ Metric.ball 0 r) with hGdef
    have hGpre : IsPreconnected G := by
      refine ((convex_sector j').inter (convex_ball 0 r)).isPreconnected.image _ ?_
      refine c.continuousOn.comp (c'.continuousOn_symm.mono ?_) ?_
      · rw [hc'.1]; exact fun z hz => hr1 hz.2
      · exact fun z hz => hrs z hz.2
    have hGb : G ⊆ Metric.ball 0 1 := by
      rintro _ ⟨z, hz, rfl⟩
      rw [← hc.1]
      exact c.map_source (hrs z hz.2)
    have hGoff : ∀ ζ ∈ G, ζ.re ≠ 0 ∧ ζ.im ≠ 0 := by
      rintro _ ⟨z, hz, rfl⟩
      have hx := hc'.cornerSet_subset j' ⟨z, hz.1, rfl⟩
      have hinv : c.symm (c (c'.symm z)) = c'.symm z := c.left_inv (hrs z hz.2)
      have hb := hc.2.2 (c (c'.symm z)) (hGb ⟨z, hz, rfl⟩)
      rw [hinv] at hb
      exact ⟨fun h => hx.2 (Or.inr (hb.2.2 h)), fun h => hx.2 (Or.inl (hb.1.2 h))⟩
    obtain ⟨z₂, hz₂⟩ := exists_mem_sector_inter_ball j' hr0
    have hζ₀ : c (c'.symm z₂) ∈ G := ⟨_, hz₂, rfl⟩
    obtain ⟨j, hj⟩ := exists_mem_sector (by simpa using hGb hζ₀) (hGoff _ hζ₀).1 (hGoff _ hζ₀).2
    exact ⟨j, fun z hz => subset_sector_of_isPreconnected hGpre hGb (fun ζ h => (hGoff ζ h).1)
      (fun ζ h => (hGoff ζ h).2) hζ₀ hj ⟨z, hz, rfl⟩⟩
  choose τ hτ using hT
  -- every quarter of the first chart is reached
  have hsurj : Function.Surjective τ := by
    intro j
    have hV : IsOpen (c'.symm '' Metric.ball (0 : ℂ) r) :=
      c'.isOpen_image_symm_of_subset_target Metric.isOpen_ball (by rw [hc'.1]; exact hr1)
    have hpV : c.symm 0 ∈ c'.symm '' Metric.ball (0 : ℂ) r := ⟨0, by simpa using hr0, hpp.symm⟩
    obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.1
      ((c.continuousAt_symm h0).preimage_mem_nhds (hV.mem_nhds hpV))
    obtain ⟨ζ, hζ, hζδ⟩ := exists_mem_sector_inter_ball j hδ
    obtain ⟨z', hz', hz'eq⟩ := hδs hζδ
    have hx := hc.cornerSet_subset j ⟨_, hζ, rfl⟩
    have hb := hc'.2.2 z' (hr1 hz')
    rw [hz'eq] at hb
    obtain ⟨j', hj'⟩ := exists_mem_sector (by simpa using hr1 hz')
      (fun h => hx.2 (Or.inr (hb.2.2 h))) (fun h => hx.2 (Or.inl (hb.1.2 h)))
    refine ⟨j', ?_⟩
    have h3 := hτ j' z' ⟨hj', hz'⟩
    rw [hz'eq, c.right_inv (by rw [hc.1]; exact sector_subset_ball j hζ)] at h3
    exact sector_eq_of_mem h3 hζ
  have hbij : Function.Bijective τ := ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩
  refine ⟨(Equiv.ofBijective τ hbij).symm, fun j => ?_⟩
  set j' := (Equiv.ofBijective τ hbij).symm j with hj'
  have hτj : τ j' = j := (Equiv.ofBijective τ hbij).apply_symm_apply j
  obtain ⟨z₂, hz₂⟩ := exists_mem_sector_inter_ball j' hr0
  refine ⟨((c'.symm z₂ : S) : M), ⟨c (c'.symm z₂), hτj ▸ hτ j' _ hz₂, ?_⟩, ⟨_, hz₂.1, rfl⟩⟩
  simp only
  rw [c.left_inv (hrs _ hz₂.2)]

/-- Two crossing charts at one point have the same quarter discs up to a permutation, region by
region: a quarter of one chart lies in a region exactly when the corresponding quarter of the
other chart does. -/
theorem IsCrossingChart.exists_perm (hc : IsCrossingChart S A B p c)
    (hc' : IsCrossingChart S A B p c') :
    ∃ σ : Equiv.Perm (ZMod 4), ∀ (j : ZMod 4) (y : M),
      cornerSet c j ⊆ connectedComponentIn (S \ (A ∪ B)) y ↔
        cornerSet c' (σ j) ⊆ connectedComponentIn (S \ (A ∪ B)) y := by
  obtain ⟨σ, hσ⟩ := hc.exists_perm_inter_nonempty hc'
  refine ⟨σ, fun j y => ?_⟩
  obtain ⟨x, hx, hx'⟩ := hσ j
  rw [hc.cornerSet_subset_iff, hc'.cornerSet_subset_iff]
  constructor
  · rintro ⟨x₁, h₁, h₂⟩
    exact ⟨x, hx', ((hc.cornerSet_subset_iff j y).2 ⟨x₁, h₁, h₂⟩) hx⟩
  · rintro ⟨x₁, h₁, h₂⟩
    exact ⟨x, hx, ((hc'.cornerSet_subset_iff (σ j) y).2 ⟨x₁, h₁, h₂⟩) hx'⟩

/-- The number of corners of a region does not depend on the crossing charts used to count
them. -/
theorem encard_corner_eq {R : Set M} (hR : ∃ y, R = connectedComponentIn (S \ (A ∪ B)) y)
    {c c' : (A ∩ B : Set M) → OpenPartialHomeomorph S ℂ}
    (hc : ∀ p : (A ∩ B : Set M), IsCrossingChart S A B p (c p))
    (hc' : ∀ p : (A ∩ B : Set M), IsCrossingChart S A B p (c' p)) :
    {d : (A ∩ B : Set M) × ZMod 4 | cornerSet (c d.1) d.2 ⊆ R}.encard =
      {d : (A ∩ B : Set M) × ZMod 4 | cornerSet (c' d.1) d.2 ⊆ R}.encard := by
  obtain ⟨y, rfl⟩ := hR
  choose σ hσ using fun p => (hc p).exists_perm (hc' p)
  have h : {d : (A ∩ B : Set M) × ZMod 4 |
        cornerSet (c' d.1) d.2 ⊆ connectedComponentIn (S \ (A ∪ B)) y} =
      (Equiv.prodShear (Equiv.refl _) σ) '' {d : (A ∩ B : Set M) × ZMod 4 |
        cornerSet (c d.1) d.2 ⊆ connectedComponentIn (S \ (A ∪ B)) y} := by
    ext d
    constructor
    · intro hd
      refine ⟨(d.1, (σ d.1).symm d.2), ?_, by simp [Equiv.prodShear]⟩
      have := (hσ d.1 ((σ d.1).symm d.2) y).2
      simp only [Equiv.apply_symm_apply] at this
      exact this hd
    · rintro ⟨d', hd', rfl⟩
      exact (hσ d'.1 d'.2 y).1 hd'
  rw [h, (Equiv.injective _).encard_image]

/-- A region is a polygon with `n` corners exactly when it is an open disc and every family of
crossing charts counts `n` corners in it; there is such a family as soon as every crossing has a
crossing chart. -/
theorem isPolygonRegion_iff_forall {n : ℕ} {R : Set M} :
    IsPolygonRegion S A B n R ↔
      (∃ y ∈ S \ (A ∪ B), R = connectedComponentIn (S \ (A ∪ B)) y) ∧
        Nonempty (R ≃ₜ Metric.ball (0 : ℂ) 1) ∧
        (∀ p ∈ A ∩ B, ∃ c, IsCrossingChart S A B p c) ∧
        ∀ c : (A ∩ B : Set M) → OpenPartialHomeomorph S ℂ,
          (∀ p : (A ∩ B : Set M), IsCrossingChart S A B p (c p)) →
            {d : (A ∩ B : Set M) × ZMod 4 | cornerSet (c d.1) d.2 ⊆ R}.encard = n := by
  constructor
  · rintro ⟨hR, hD, c, hc, hn⟩
    obtain ⟨y, hyS, hy⟩ := hR
    exact ⟨⟨y, hyS, hy⟩, hD, fun p hp => ⟨c ⟨p, hp⟩, hc ⟨p, hp⟩⟩,
      fun c' hc' => (encard_corner_eq ⟨y, hy⟩ hc' hc).trans hn⟩
  · rintro ⟨hR, hD, hex, hall⟩
    choose c hc using fun p : (A ∩ B : Set M) => hex p p.2
    exact ⟨hR, hD, c, hc, hall c hc⟩

end Manifold3
