/-
A homeomorphism between open subsets of the plane that preserves the cross maps a small square
around the origin to an arc system.
-/
import Canon.Lemmas.MarkedSurface.ArcSystem
import Canon.Lemmas.Jordan.CurveTheorem

/-!
# Changes of chart at a crossing

A change of planar charts at a crossing is a homeomorphism `χ` between open neighbourhoods of the
origin that fixes the origin and preserves the cross.  It permutes the four half-axes near the
origin and maps each open side of a small square into one open quadrant; adjacent half-axes go to
adjacent half-axes, so that opposite sides of the square go to arcs in opposite quadrants.

* `MarkedSurface.exists_perm_of_chart`: the permutation of the half-axes.
* `MarkedSurface.exists_quadrant_of_chart`: the quadrant of a side.
* `MarkedSurface.exists_isArcSystem_of_chart`: the image of a small square is an arc system.
-/

open Set Topology Complex

namespace MarkedSurface

/-! ### Half-axes -/

/-- The powers `i ^ k`, `k < 4`, are pairwise different. -/
theorem I_pow_fin_injective : Function.Injective fun k : Fin 4 => I ^ (k : ℕ) := by
  intro k k' h
  fin_cases k <;> fin_cases k' <;> simp [Complex.ext_iff, pow_succ] at h ⊢ <;> norm_num at h

/-- A power of `i` is one of `1`, `i`, `-1`, `-i`. -/
theorem I_pow_eq_one_or_I_or_neg (n : ℕ) : I ^ n = 1 ∨ I ^ n = I ∨ I ^ n = -1 ∨ I ^ n = -I := by
  rw [Complex.I_pow_eq_pow_mod]
  have h : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases n % 4
  · exact Or.inl (pow_zero I)
  · exact Or.inr (Or.inl (pow_one I))
  · exact Or.inr (Or.inr (Or.inl Complex.I_sq))
  · exact Or.inr (Or.inr (Or.inr (by rw [pow_succ, Complex.I_sq, neg_one_mul])))

/-- A real multiple of a power of `i` lies on the cross. -/
theorem ofReal_mul_I_pow_mem_cross (ρ : ℝ) (n : ℕ) : (ρ : ℂ) * I ^ n ∈ cross := by
  rcases I_pow_eq_one_or_I_or_neg n with h | h | h | h
  · exact Or.inr (by rw [h]; simp)
  · exact Or.inl (by rw [h]; simp)
  · exact Or.inr (by rw [h]; simp)
  · exact Or.inl (by rw [h]; simp)

/-- A point of the cross is its norm times a power of `i`. -/
theorem exists_eq_norm_mul_I_pow {z : ℂ} (hz : z ∈ cross) :
    ∃ j : Fin 4, z = (‖z‖ : ℂ) * I ^ (j : ℕ) := by
  rcases hz with h | h
  · have hn : ‖z‖ = |z.im| := (Complex.abs_im_eq_norm.mpr h).symm
    rcases le_total 0 z.im with h0 | h0
    · refine ⟨1, ?_⟩
      rw [hn, abs_of_nonneg h0]
      apply Complex.ext <;> simp [h]
    · refine ⟨3, ?_⟩
      rw [hn, abs_of_nonpos h0]
      apply Complex.ext <;> simp [h, pow_succ]
  · have hn : ‖z‖ = |z.re| := (Complex.abs_re_eq_norm.mpr h).symm
    rcases le_total 0 z.re with h0 | h0
    · refine ⟨0, ?_⟩
      rw [hn, abs_of_nonneg h0]
      apply Complex.ext <;> simp [h]
    · refine ⟨2, ?_⟩
      rw [hn, abs_of_nonpos h0]
      apply Complex.ext <;> simp [h, pow_succ]

/-- A chart change that fixes the origin and maps the cross into the cross maps the segment
from `0` to `ρ * i ^ k` onto a segment from `0` along one half-axis. -/
theorem exists_halfAxis_of_chart (χ : OpenPartialHomeomorph ℂ ℂ) (hχ0 : χ 0 = 0)
    (hcross : χ '' (cross ∩ χ.source) ⊆ cross) {ρ : ℝ} (hρ : 0 < ρ)
    (hsub : diamond ρ ⊆ χ.source) (k : Fin 4) :
    ∃ (j : Fin 4) (m : ℝ), 0 < m ∧ χ ((ρ : ℂ) * I ^ (k : ℕ)) = (m : ℂ) * I ^ (j : ℕ) ∧
      χ '' segment ℝ 0 ((ρ : ℂ) * I ^ (k : ℕ)) = segment ℝ 0 ((m : ℂ) * I ^ (j : ℕ)) := by
  have hw0 : I ^ (k : ℕ) ≠ 0 := pow_ne_zero _ I_ne_zero
  set g : ℝ → ℂ := fun r => χ ((r : ℂ) * I ^ (k : ℕ)) with hg
  have hsrc : ∀ r ∈ Icc (0 : ℝ) ρ, (r : ℂ) * I ^ (k : ℕ) ∈ χ.source := fun r hr =>
    hsub (ofReal_mul_I_pow_mem_diamond (by rw [abs_of_nonneg hr.1]; exact hr.2) k)
  have hgc : ContinuousOn g (Icc 0 ρ) :=
    χ.continuousOn.comp (Continuous.continuousOn (by fun_prop)) hsrc
  have hgi : InjOn g (Icc 0 ρ) := by
    intro r hr r' hr' h
    have := χ.injOn (hsrc r hr) (hsrc r' hr') h
    exact_mod_cast mul_right_cancel₀ hw0 this
  have hg0 : g 0 = 0 := by simp [hg, hχ0]
  have hgcross : ∀ r ∈ Icc (0 : ℝ) ρ, g r ∈ cross := fun r hr =>
    hcross ⟨_, ⟨ofReal_mul_I_pow_mem_cross r k, hsrc r hr⟩, rfl⟩
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) ρ := ⟨le_rfl, hρ.le⟩
  have hρmem : ρ ∈ Icc (0 : ℝ) ρ := ⟨hρ.le, le_rfl⟩
  have hgne : ∀ r ∈ Ioc (0 : ℝ) ρ, g r ≠ 0 := by
    intro r hr h
    have := hgi (Ioc_subset_Icc_self hr) h0mem (h.trans hg0.symm)
    exact hr.1.ne' this
  -- the direction of `g r` is constant on `(0, ρ]`
  have hT : IsDiscrete (range fun j : Fin 4 => I ^ (j : ℕ)) := (finite_range _).isDiscrete
  have hqc : ContinuousOn (fun r => g r / (‖g r‖ : ℂ)) (Ioc (0 : ℝ) ρ) := by
    refine ContinuousOn.div (hgc.mono Ioc_subset_Icc_self) ?_ ?_
    · exact Complex.continuous_ofReal.comp_continuousOn (hgc.mono Ioc_subset_Icc_self).norm
    · intro r hr
      simpa using hgne r hr
  have hqm : MapsTo (fun r => g r / (‖g r‖ : ℂ)) (Ioc (0 : ℝ) ρ)
      (range fun j : Fin 4 => I ^ (j : ℕ)) := by
    intro r hr
    obtain ⟨j, hj⟩ := exists_eq_norm_mul_I_pow (hgcross r (Ioc_subset_Icc_self hr))
    have hn : (‖g r‖ : ℂ) ≠ 0 := by simpa using hgne r hr
    refine ⟨j, ?_⟩
    show I ^ (j : ℕ) = g r / (‖g r‖ : ℂ)
    rw [eq_div_iff hn, mul_comm]
    exact hj.symm
  obtain ⟨y, ⟨j, rfl⟩, hy⟩ := isPreconnected_Ioc.eqOn_const_of_mapsTo hT hqc hqm ⟨_, ⟨0, rfl⟩⟩
  have hgj : ∀ r ∈ Icc (0 : ℝ) ρ, g r = (‖g r‖ : ℂ) * I ^ (j : ℕ) := by
    intro r hr
    rcases hr.1.eq_or_lt with rfl | hr0
    · simp [hg0]
    · have hn : (‖g r‖ : ℂ) ≠ 0 := by simpa using hgne r ⟨hr0, hr.2⟩
      have := hy ⟨hr0, hr.2⟩
      simp only [Function.const_apply] at this
      rw [← this]
      field_simp
  -- the distance of `g r` from the origin is strictly increasing
  set φ : ℝ → ℝ := fun r => ‖g r‖ with hφ
  have hφc : ContinuousOn φ (Icc 0 ρ) := hgc.norm
  have hφi : InjOn φ (Icc 0 ρ) := by
    intro r hr r' hr' h
    apply hgi hr hr'
    have h' : ‖g r‖ = ‖g r'‖ := h
    rw [hgj r hr, hgj r' hr', h']
  have hφ0 : φ 0 = 0 := by simp [hφ, hg0]
  have hφρ : 0 < φ ρ := norm_pos_iff.mpr (hgne ρ ⟨hρ, le_rfl⟩)
  have hmono : StrictMonoOn φ (Icc 0 ρ) := by
    rcases hφc.strictMonoOn_of_injOn_Icc' hρ.le hφi with h | h
    · exact h
    · have := h h0mem hρmem hρ
      rw [hφ0] at this
      exact absurd this (not_lt.mpr hφρ.le)
  have himg : φ '' Icc 0 ρ = Icc 0 (φ ρ) := by
    apply Subset.antisymm
    · rintro _ ⟨r, hr, rfl⟩
      refine ⟨?_, hmono.monotoneOn hr hρmem hr.2⟩
      have := hmono.monotoneOn h0mem hr hr.1
      rwa [hφ0] at this
    · have := intermediate_value_Icc hρ.le hφc
      rwa [hφ0] at this
  refine ⟨j, φ ρ, hφρ, hgj ρ hρmem, ?_⟩
  rw [segment_zero_ofReal_mul hρ.le, segment_zero_ofReal_mul hφρ.le, ← himg, image_image,
    image_image]
  exact image_congr fun r hr => hgj r hr

/-- A homeomorphism `χ` between open subsets of the plane that fixes the origin and preserves the
cross maps the four segments from `0` to `ρ * i ^ k` of a small square onto four segments from
`0` along the half-axes, one on each half-axis. -/
theorem exists_perm_of_chart (χ : OpenPartialHomeomorph ℂ ℂ) (hχ0 : χ 0 = 0)
    (hcross : χ '' (cross ∩ χ.source) = cross ∩ χ.target) {ρ : ℝ} (hρ : 0 < ρ)
    (hsub : diamond ρ ⊆ χ.source) :
    ∃ (σ : Equiv.Perm (Fin 4)) (t : Fin 4 → ℝ), (∀ j, 0 < t j) ∧
      ∀ k : Fin 4, χ ((ρ : ℂ) * I ^ (k : ℕ)) = (t (σ k) : ℂ) * I ^ ((σ k : Fin 4) : ℕ) ∧
        χ '' segment ℝ 0 ((ρ : ℂ) * I ^ (k : ℕ)) =
          segment ℝ 0 ((t (σ k) : ℂ) * I ^ ((σ k : Fin 4) : ℕ)) := by
  have hcross' : χ '' (cross ∩ χ.source) ⊆ cross := hcross.subset.trans inter_subset_left
  choose σf m hm hval himg using exists_halfAxis_of_chart χ hχ0 hcross' hρ hsub
  have hsrc : ∀ (r : ℝ) (k : Fin 4), r ∈ Icc (0 : ℝ) ρ → (r : ℂ) * I ^ (k : ℕ) ∈ χ.source :=
    fun r k hr => hsub (ofReal_mul_I_pow_mem_diamond (by rw [abs_of_nonneg hr.1]; exact hr.2) k)
  have hinj : Function.Injective σf := by
    intro k k' h
    by_contra hne
    have hs0 : 0 < min (m k) (m k') := lt_min (hm k) (hm k')
    have h1 : ((min (m k) (m k') : ℝ) : ℂ) * I ^ (σf k : ℕ) ∈
        χ '' segment ℝ 0 ((ρ : ℂ) * I ^ (k : ℕ)) := by
      rw [himg k, segment_zero_ofReal_mul (hm k).le]
      exact ⟨_, ⟨hs0.le, min_le_left _ _⟩, rfl⟩
    have h2 : ((min (m k) (m k') : ℝ) : ℂ) * I ^ (σf k : ℕ) ∈
        χ '' segment ℝ 0 ((ρ : ℂ) * I ^ (k' : ℕ)) := by
      rw [himg k', segment_zero_ofReal_mul (hm k').le, h]
      exact ⟨_, ⟨hs0.le, min_le_right _ _⟩, rfl⟩
    rw [segment_zero_ofReal_mul hρ.le] at h1 h2
    obtain ⟨_, ⟨r, hr, rfl⟩, h1⟩ := h1
    obtain ⟨_, ⟨r', hr', rfl⟩, h2⟩ := h2
    beta_reduce at h1 h2
    have heq : (r : ℂ) * I ^ (k : ℕ) = (r' : ℂ) * I ^ (k' : ℕ) :=
      χ.injOn (hsrc r k hr) (hsrc r' k' hr') (h1.trans h2.symm)
    have hrr : r = r' := by
      have := congrArg norm heq
      simpa [abs_of_nonneg hr.1, abs_of_nonneg hr'.1] using this
    have hr0 : (r : ℂ) ≠ 0 := by
      intro h0
      rw [h0, zero_mul, hχ0] at h1
      have := mul_eq_zero.mp h1.symm
      rcases this with h3 | h3
      · exact hs0.ne' (by exact_mod_cast h3)
      · exact pow_ne_zero _ I_ne_zero h3
    subst hrr
    exact hne (I_pow_fin_injective (mul_left_cancel₀ hr0 heq))
  have hbij : Function.Bijective σf := Finite.injective_iff_bijective.mp hinj
  refine ⟨Equiv.ofBijective σf hbij, fun j => m ((Equiv.ofBijective σf hbij).symm j),
    fun j => hm _, fun k => ?_⟩
  have hk : (Equiv.ofBijective σf hbij).symm (Equiv.ofBijective σf hbij k) = k :=
    Equiv.symm_apply_apply _ k
  beta_reduce
  rw [hk]
  exact ⟨hval k, himg k⟩

/-! ### Quadrants -/

/-- A continuous real function without zeros on a preconnected set of the plane that is positive
at one point is positive at every point. -/
theorem pos_of_isPreconnected_of_ne_zero {U : Set ℂ} (hU : IsPreconnected U) {f : ℂ → ℝ}
    (hf : ContinuousOn f U) (h0 : ∀ z ∈ U, f z ≠ 0) {m z : ℂ} (hm : m ∈ U) (hz : z ∈ U)
    (hpos : 0 < f m) : 0 < f z := by
  by_contra hneg
  have hlt : f z < 0 := lt_of_le_of_ne (not_lt.1 hneg) (h0 z hz)
  obtain ⟨w, hw, hw0⟩ := hU.intermediate_value hz hm hf ⟨hlt.le, hpos.le⟩
  exact h0 w hw hw0

/-- A continuous real function without zeros on a preconnected set of the plane that is negative
at one point is negative at every point. -/
theorem neg_of_isPreconnected_of_ne_zero {U : Set ℂ} (hU : IsPreconnected U) {f : ℂ → ℝ}
    (hf : ContinuousOn f U) (h0 : ∀ z ∈ U, f z ≠ 0) {m z : ℂ} (hm : m ∈ U) (hz : z ∈ U)
    (hneg : f m < 0) : f z < 0 := by
  have h := pos_of_isPreconnected_of_ne_zero hU (f := fun z => -f z) hf.neg
    (fun w hw => neg_ne_zero.2 (h0 w hw)) hm hz (neg_pos.2 hneg)
  exact neg_pos.1 h

/-- A point of the plane whose coordinates have positive absolute values with sum `ρ` lies in
the square `|re z| + |im z| ≤ ρ` and off the cross. -/
theorem mem_diamond_of_abs_eq {ρ x y : ℝ} {z : ℂ} (hre : |z.re| = x) (him : |z.im| = y)
    (hx : 0 < x) (hy : 0 < y) (hxy : x + y = ρ) : z ∈ diamond ρ ∧ z ∉ cross := by
  refine ⟨?_, ?_⟩
  · change |z.re| + |z.im| ≤ ρ
    rw [hre, him, hxy]
  · rintro (h | h)
    · rw [h, abs_zero] at hre
      exact hx.ne hre
    · rw [h, abs_zero] at him
      exact hy.ne him

/-- A point of a side of the square `|re z| + |im z| ≤ ρ` other than its two end points lies in
the square and off the cross. -/
theorem mem_diamond_of_mem_openSegment_stdArc {ρ : ℝ} (hρ : 0 < ρ) (k : Fin 4) {z : ℂ}
    (hz : z ∈ openSegment ℝ ((ρ : ℂ) * I ^ (k : ℕ)) ((ρ : ℂ) * I ^ ((k + 1 : Fin 4) : ℕ))) :
    z ∈ diamond ρ ∧ z ∉ cross := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  have hsρ : 0 < s * ρ := mul_pos hs hρ
  have htρ : 0 < t * ρ := mul_pos ht hρ
  have hsum : s * ρ + t * ρ = ρ := by rw [← add_mul, hst, one_mul]
  have hsum' : t * ρ + s * ρ = ρ := by rw [add_comm, hsum]
  rw [I_pow_fin_add_one]
  rcases I_pow_eq_one_or_I_or_neg (k : ℕ) with h | h | h | h
  · rw [h]
    refine mem_diamond_of_abs_eq (x := s * ρ) (y := t * ρ) ?_ ?_ hsρ htρ hsum
    · have : (s • ((ρ : ℂ) * 1) + t • ((ρ : ℂ) * (1 * I))).re = s * ρ := by simp
      rw [this, abs_of_pos hsρ]
    · have : (s • ((ρ : ℂ) * 1) + t • ((ρ : ℂ) * (1 * I))).im = t * ρ := by simp
      rw [this, abs_of_pos htρ]
  · rw [h]
    refine mem_diamond_of_abs_eq (x := t * ρ) (y := s * ρ) ?_ ?_ htρ hsρ hsum'
    · have : (s • ((ρ : ℂ) * I) + t • ((ρ : ℂ) * (I * I))).re = -(t * ρ) := by simp
      rw [this, abs_neg, abs_of_pos htρ]
    · have : (s • ((ρ : ℂ) * I) + t • ((ρ : ℂ) * (I * I))).im = s * ρ := by simp
      rw [this, abs_of_pos hsρ]
  · rw [h]
    refine mem_diamond_of_abs_eq (x := s * ρ) (y := t * ρ) ?_ ?_ hsρ htρ hsum
    · have : (s • ((ρ : ℂ) * -1) + t • ((ρ : ℂ) * (-1 * I))).re = -(s * ρ) := by simp
      rw [this, abs_neg, abs_of_pos hsρ]
    · have : (s • ((ρ : ℂ) * -1) + t • ((ρ : ℂ) * (-1 * I))).im = -(t * ρ) := by simp
      rw [this, abs_neg, abs_of_pos htρ]
  · rw [h]
    refine mem_diamond_of_abs_eq (x := t * ρ) (y := s * ρ) ?_ ?_ htρ hsρ hsum'
    · have : (s • ((ρ : ℂ) * -I) + t • ((ρ : ℂ) * (-I * I))).re = t * ρ := by simp
      rw [this, abs_of_pos htρ]
    · have : (s • ((ρ : ℂ) * -I) + t • ((ρ : ℂ) * (-I * I))).im = -(s * ρ) := by simp
      rw [this, abs_neg, abs_of_pos hsρ]

/-- A homeomorphism `χ` between open subsets of the plane that preserves the cross maps each
side of a small square, without its end points, into one open quadrant. -/
theorem exists_quadrant_of_chart (χ : OpenPartialHomeomorph ℂ ℂ)
    (hcross : χ '' (cross ∩ χ.source) = cross ∩ χ.target) {ρ : ℝ} (hρ : 0 < ρ)
    (hsub : diamond ρ ⊆ χ.source) (k : Fin 4) :
    ∃ q : Fin 4, ∀ z ∈ stdArc ρ k, z ∉ cross →
      χ z ∈ (fun w => I ^ (q : ℕ) * w) '' {w : ℂ | 0 < w.re ∧ 0 < w.im} := by
  have hU : IsPreconnected (openSegment ℝ ((ρ : ℂ) * I ^ (k : ℕ))
      ((ρ : ℂ) * I ^ ((k + 1 : Fin 4) : ℕ))) := (convex_openSegment _ _).isPreconnected
  have hUsub := fun z hz => mem_diamond_of_mem_openSegment_stdArc hρ k (z := z) hz
  have hsrc : openSegment ℝ ((ρ : ℂ) * I ^ (k : ℕ)) ((ρ : ℂ) * I ^ ((k + 1 : Fin 4) : ℕ)) ⊆
      χ.source := fun z hz => hsub (hUsub z hz).1
  -- the image of a point off the cross is off the cross
  have hoff : ∀ z ∈ openSegment ℝ ((ρ : ℂ) * I ^ (k : ℕ))
      ((ρ : ℂ) * I ^ ((k + 1 : Fin 4) : ℕ)), χ z ∉ cross := by
    intro z hz hc
    have h1 : χ z ∈ cross ∩ χ.target := ⟨hc, χ.map_source (hsrc hz)⟩
    rw [← hcross] at h1
    obtain ⟨z', ⟨hz'c, hz's⟩, hzz'⟩ := h1
    have h2 : z' = z := χ.injOn hz's (hsrc hz) hzz'
    exact (hUsub z hz).2 (h2 ▸ hz'c)
  have hre : ContinuousOn (fun z => (χ z).re) (openSegment ℝ ((ρ : ℂ) * I ^ (k : ℕ))
      ((ρ : ℂ) * I ^ ((k + 1 : Fin 4) : ℕ))) :=
    Complex.continuous_re.comp_continuousOn (χ.continuousOn.mono hsrc)
  have him : ContinuousOn (fun z => (χ z).im) (openSegment ℝ ((ρ : ℂ) * I ^ (k : ℕ))
      ((ρ : ℂ) * I ^ ((k + 1 : Fin 4) : ℕ))) :=
    Complex.continuous_im.comp_continuousOn (χ.continuousOn.mono hsrc)
  have hre0 : ∀ z ∈ openSegment ℝ ((ρ : ℂ) * I ^ (k : ℕ))
      ((ρ : ℂ) * I ^ ((k + 1 : Fin 4) : ℕ)), (χ z).re ≠ 0 := fun z hz h =>
    hoff z hz (Or.inl h)
  have him0 : ∀ z ∈ openSegment ℝ ((ρ : ℂ) * I ^ (k : ℕ))
      ((ρ : ℂ) * I ^ ((k + 1 : Fin 4) : ℕ)), (χ z).im ≠ 0 := fun z hz h =>
    hoff z hz (Or.inr h)
  -- the points of the side off the cross are those other than its end points
  have hmem : ∀ z ∈ stdArc ρ k, z ∉ cross → z ∈ openSegment ℝ ((ρ : ℂ) * I ^ (k : ℕ))
      ((ρ : ℂ) * I ^ ((k + 1 : Fin 4) : ℕ)) := by
    intro z hz hzc
    refine mem_openSegment_of_ne_left_right ?_ ?_ hz
    · rintro rfl
      exact hzc (ofReal_mul_I_pow_mem_cross ρ _)
    · rintro rfl
      exact hzc (ofReal_mul_I_pow_mem_cross ρ _)
  -- the signs at the midpoint of the side decide the quadrant
  have hm : (2⁻¹ : ℝ) • ((ρ : ℂ) * I ^ (k : ℕ)) +
      (2⁻¹ : ℝ) • ((ρ : ℂ) * I ^ ((k + 1 : Fin 4) : ℕ)) ∈
      openSegment ℝ ((ρ : ℂ) * I ^ (k : ℕ)) ((ρ : ℂ) * I ^ ((k + 1 : Fin 4) : ℕ)) :=
    ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
  rcases lt_or_gt_of_ne (hre0 _ hm) with hr | hr <;> rcases lt_or_gt_of_ne (him0 _ hm) with hi | hi
  · refine ⟨2, fun z hz hzc => ?_⟩
    have h1 := neg_of_isPreconnected_of_ne_zero hU hre hre0 hm (hmem z hz hzc) hr
    have h2 := neg_of_isPreconnected_of_ne_zero hU him him0 hm (hmem z hz hzc) hi
    refine ⟨-χ z, ⟨by simpa using h1, by simpa using h2⟩, ?_⟩
    change I ^ 2 * -χ z = χ z
    rw [Complex.I_sq]
    ring
  · refine ⟨1, fun z hz hzc => ?_⟩
    have h1 := neg_of_isPreconnected_of_ne_zero hU hre hre0 hm (hmem z hz hzc) hr
    have h2 := pos_of_isPreconnected_of_ne_zero hU him him0 hm (hmem z hz hzc) hi
    refine ⟨-I * χ z, ⟨by simpa using h2, by simpa using h1⟩, ?_⟩
    change I ^ 1 * (-I * χ z) = χ z
    rw [pow_one, ← mul_assoc, mul_neg, Complex.I_mul_I]
    ring
  · refine ⟨3, fun z hz hzc => ?_⟩
    have h1 := pos_of_isPreconnected_of_ne_zero hU hre hre0 hm (hmem z hz hzc) hr
    have h2 := neg_of_isPreconnected_of_ne_zero hU him him0 hm (hmem z hz hzc) hi
    refine ⟨I * χ z, ⟨by simpa using h2, by simpa using h1⟩, ?_⟩
    change I ^ 3 * (I * χ z) = χ z
    rw [← mul_assoc, ← pow_succ, Complex.I_pow_four, one_mul]
  · refine ⟨0, fun z hz hzc => ?_⟩
    have h1 := pos_of_isPreconnected_of_ne_zero hU hre hre0 hm (hmem z hz hzc) hr
    have h2 := pos_of_isPreconnected_of_ne_zero hU him him0 hm (hmem z hz hzc) hi
    refine ⟨χ z, ⟨h1, h2⟩, ?_⟩
    change I ^ 0 * χ z = χ z
    rw [pow_zero, one_mul]

/-! ### The arc system -/

/-- Multiplication by a power of `i` preserves the cross. -/
theorem I_pow_mul_mem_cross_iff (k : Fin 4) (w : ℂ) : I ^ (k : ℕ) * w ∈ cross ↔ w ∈ cross := by
  fin_cases k <;> simp [cross, pow_succ, or_comm]

/-- A power of `i` times its conjugate is `1`. -/
theorem I_pow_mul_conj (k : Fin 4) : I ^ (k : ℕ) * (starRingEnd ℂ) (I ^ (k : ℕ)) = 1 := by
  rw [Complex.mul_conj, map_pow, Complex.normSq_I, one_pow, Complex.ofReal_one]

/-- A point lies in the open quadrant `j` iff its quotient by `i ^ j` has positive parts. -/
theorem mem_image_quadrant_iff (j : Fin 4) (z : ℂ) :
    z ∈ (fun w => I ^ (j : ℕ) * w) '' {w : ℂ | 0 < w.re ∧ 0 < w.im} ↔
      0 < ((starRingEnd ℂ) (I ^ (j : ℕ)) * z).re ∧ 0 < ((starRingEnd ℂ) (I ^ (j : ℕ)) * z).im := by
  have h1 := I_pow_mul_conj j
  have h2 : (starRingEnd ℂ) (I ^ (j : ℕ)) * I ^ (j : ℕ) = 1 := by rw [mul_comm, h1]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [← mul_assoc, h2, one_mul]
    exact hw
  · intro h
    exact ⟨_, h, by simp only; rw [← mul_assoc, h1, one_mul]⟩

/-- A point `t * i ^ s`, `t > 0`, lies in the closed quadrant `q` only if `s = q` or `q + 1`. -/
theorem eq_or_eq_add_one_of_nonneg (q s : Fin 4) {t : ℝ} (ht : 0 < t)
    (hre : 0 ≤ ((starRingEnd ℂ) (I ^ (q : ℕ)) * ((t : ℂ) * I ^ (s : ℕ))).re)
    (him : 0 ≤ ((starRingEnd ℂ) (I ^ (q : ℕ)) * ((t : ℂ) * I ^ (s : ℕ))).im) :
    s = q ∨ s = q + 1 := by
  fin_cases q <;> fin_cases s <;>
    first
    | decide
    | (exfalso; simp [pow_succ] at hre him; linarith)

/-- The side of the square in the quadrant `k` is the first side multiplied by `i ^ k`. -/
theorem stdArc_eq_image (c : ℝ) (k : Fin 4) :
    stdArc c k = (fun w => I ^ (k : ℕ) * w) '' segment ℝ (c : ℂ) ((c : ℂ) * I) := by
  have h := image_segment ℝ (LinearMap.mulLeft ℝ (I ^ (k : ℕ))).toAffineMap (c : ℂ) ((c : ℂ) * I)
  have e : (fun w => I ^ (k : ℕ) * w) = (LinearMap.mulLeft ℝ (I ^ (k : ℕ))).toAffineMap := by
    ext w
    simp
  rw [e, h, stdArc, I_pow_fin_add_one]
  congr 1
  · simp [mul_comm]
  · simp only [LinearMap.coe_toAffineMap, LinearMap.mulLeft_apply]
    ring

/-- The cross meets the square `|re z| + |im z| ≤ c` in the segments from `0` to its corners. -/
theorem cross_inter_diamond {c : ℝ} (hc : 0 ≤ c) :
    cross ∩ diamond c = ⋃ k : Fin 4, segment ℝ 0 ((c : ℂ) * I ^ (k : ℕ)) := by
  ext z
  simp only [mem_iUnion, segment_zero_ofReal_mul hc]
  constructor
  · rintro ⟨hz, hzc⟩
    obtain ⟨k, hk⟩ := exists_eq_norm_mul_I_pow hz
    exact ⟨k, ‖z‖, ⟨norm_nonneg z, (Complex.norm_le_abs_re_add_abs_im z).trans hzc⟩, hk.symm⟩
  · rintro ⟨k, r, ⟨hr0, hrc⟩, rfl⟩
    exact ⟨ofReal_mul_I_pow_mem_cross r k,
      ofReal_mul_I_pow_mem_diamond (by rwa [abs_of_nonneg hr0]) k⟩

/-- A point of a side of the square that lies on the cross is an end point of the side. -/
theorem eq_or_eq_of_mem_stdArc_of_mem_cross {c : ℝ} (hc : 0 < c) {k : Fin 4} {z : ℂ}
    (hz : z ∈ stdArc c k) (hzc : z ∈ cross) :
    z = (c : ℂ) * I ^ (k : ℕ) ∨ z = (c : ℂ) * I ^ ((k + 1 : Fin 4) : ℕ) := by
  rw [stdArc_eq_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨h1, h2, h3⟩ := (mem_segment_ofReal_mul_I_iff hc w).1 hw
  rcases (I_pow_mul_mem_cross_iff k w).1 hzc with h | h
  · right
    have hw' : w = (c : ℂ) * I := by
      apply Complex.ext
      · simp [h]
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
          Complex.I_re, mul_one, mul_zero, add_zero]
        linarith
    simp only [hw', I_pow_fin_add_one]
    ring
  · left
    have hw' : w = (c : ℂ) := by
      apply Complex.ext
      · simp only [Complex.ofReal_re]
        linarith
      · simp [h]
    simp only [hw']
    ring

/-- The sides of the square `|re z| + |im z| ≤ c` lie in the square. -/
theorem stdArc_subset_diamond {c : ℝ} (hc : 0 ≤ c) (k : Fin 4) : stdArc c k ⊆ diamond c :=
  (convex_diamond c).segment_subset (ofReal_mul_I_pow_mem_diamond (abs_of_nonneg hc).le _)
    (ofReal_mul_I_pow_mem_diamond (abs_of_nonneg hc).le _)

/-- If the open side `k` is mapped into the open quadrant `q`, its ends go to the closed one. -/
theorem nonneg_of_quadrant (χ : OpenPartialHomeomorph ℂ ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hsub : diamond ρ ⊆ χ.source) {k q : Fin 4}
    (hq : ∀ z ∈ stdArc ρ k, z ∉ cross →
      χ z ∈ (fun w => I ^ (q : ℕ) * w) '' {w : ℂ | 0 < w.re ∧ 0 < w.im}) :
    (0 ≤ ((starRingEnd ℂ) (I ^ (q : ℕ)) * χ ((ρ : ℂ) * I ^ (k : ℕ))).re ∧
      0 ≤ ((starRingEnd ℂ) (I ^ (q : ℕ)) * χ ((ρ : ℂ) * I ^ (k : ℕ))).im) ∧
    (0 ≤ ((starRingEnd ℂ) (I ^ (q : ℕ)) * χ ((ρ : ℂ) * I ^ ((k + 1 : Fin 4) : ℕ))).re ∧
      0 ≤ ((starRingEnd ℂ) (I ^ (q : ℕ)) * χ ((ρ : ℂ) * I ^ ((k + 1 : Fin 4) : ℕ))).im) := by
  set g : ℝ → ℂ := fun θ => I ^ (k : ℕ) * (((ρ * (1 - θ) : ℝ) : ℂ) + ((ρ * θ : ℝ) : ℂ) * I)
    with hg
  set F : ℝ → ℂ := fun θ => (starRingEnd ℂ) (I ^ (q : ℕ)) * χ (g θ) with hF
  have hre : ∀ θ : ℝ, (((ρ * (1 - θ) : ℝ) : ℂ) + ((ρ * θ : ℝ) : ℂ) * I).re = ρ * (1 - θ) := by
    intro θ
    simp
  have him : ∀ θ : ℝ, (((ρ * (1 - θ) : ℝ) : ℂ) + ((ρ * θ : ℝ) : ℂ) * I).im = ρ * θ := by
    intro θ
    simp
  have hmem : ∀ θ ∈ Icc (0 : ℝ) 1, g θ ∈ stdArc ρ k := by
    intro θ hθ
    rw [stdArc_eq_image]
    refine ⟨_, (mem_segment_ofReal_mul_I_iff hρ _).2 ⟨?_, ?_, ?_⟩, rfl⟩
    · rw [hre]
      exact mul_nonneg hρ.le (by linarith [hθ.2])
    · rw [him]
      exact mul_nonneg hρ.le hθ.1
    · rw [hre, him]
      ring
  have hpos : ∀ θ ∈ Ioo (0 : ℝ) 1, 0 < (F θ).re ∧ 0 < (F θ).im := by
    intro θ hθ
    refine (mem_image_quadrant_iff q _).1 (hq _ (hmem θ ⟨hθ.1.le, hθ.2.le⟩) ?_)
    rw [hg, I_pow_mul_mem_cross_iff]
    rintro (h | h)
    · rw [hre] at h
      have := mul_pos hρ (sub_pos.2 hθ.2)
      linarith
    · rw [him] at h
      have := mul_pos hρ hθ.1
      linarith
  have hgc : Continuous g := by
    rw [hg]
    fun_prop
  have hFc : ContinuousOn F (Icc 0 1) := by
    refine continuousOn_const.mul (χ.continuousOn.comp hgc.continuousOn ?_)
    intro θ hθ
    exact hsub (stdArc_subset_diamond hρ.le k (hmem θ hθ))
  have hcl : closure (Ioo (0 : ℝ) 1) = Icc 0 1 := closure_Ioo zero_ne_one
  have hnn : ∀ θ ∈ Icc (0 : ℝ) 1, 0 ≤ (F θ).re ∧ 0 ≤ (F θ).im := by
    intro θ hθ
    rw [← hcl] at hθ hFc
    exact ⟨le_on_closure (fun x hx => (hpos x hx).1.le) continuousOn_const
        (Complex.continuous_re.comp_continuousOn hFc) hθ,
      le_on_closure (fun x hx => (hpos x hx).2.le) continuousOn_const
        (Complex.continuous_im.comp_continuousOn hFc) hθ⟩
  have h0 : g 0 = (ρ : ℂ) * I ^ (k : ℕ) := by
    rw [hg]
    simp [mul_comm]
  have h1 : g 1 = (ρ : ℂ) * I ^ ((k + 1 : Fin 4) : ℕ) := by
    rw [hg, I_pow_fin_add_one]
    simp only [sub_self, mul_zero, Complex.ofReal_zero, zero_add, mul_one]
    ring
  have e0 := hnn 0 (left_mem_Icc.2 zero_le_one)
  have e1 := hnn 1 (right_mem_Icc.2 zero_le_one)
  rw [hF] at e0 e1
  simp only [h0] at e0
  simp only [h1] at e1
  exact ⟨e0, e1⟩

/-- One step of a cyclic walk on four points. -/
theorem fin4_step : ∀ a b q : Fin 4, ((a = q ∧ b = q + 1) ∨ (a = q + 1 ∧ b = q)) →
    (b = a + 1 ∧ q = a) ∨ (b = a + 3 ∧ q = a + 3) := by
  decide

/-- A walk on four points by steps `± 1` that does not turn back keeps its direction. -/
theorem fin4_cycle : ∀ s0 s1 s2 s3 : Fin 4, s0 ≠ s2 → s1 ≠ s3 →
    (s1 = s0 + 1 ∨ s1 = s0 + 3) → (s2 = s1 + 1 ∨ s2 = s1 + 3) → (s3 = s2 + 1 ∨ s3 = s2 + 3) →
    (s1 = s0 + 1 ∧ s2 = s0 + 2 ∧ s3 = s0 + 3) ∨ (s1 = s0 + 3 ∧ s2 = s0 + 2 ∧ s3 = s0 + 1) := by
  decide

/-- The quadrants met by a walk on four points that goes up. -/
theorem fin4_up : ∀ s0 q0 q1 q2 q3 : Fin 4,
    ((s0 + 1 = s0 + 1 ∧ q0 = s0) ∨ (s0 + 1 = s0 + 3 ∧ q0 = s0 + 3)) →
    ((s0 + 2 = s0 + 1 + 1 ∧ q1 = s0 + 1) ∨ (s0 + 2 = s0 + 1 + 3 ∧ q1 = s0 + 1 + 3)) →
    ((s0 + 3 = s0 + 2 + 1 ∧ q2 = s0 + 2) ∨ (s0 + 3 = s0 + 2 + 3 ∧ q2 = s0 + 2 + 3)) →
    ((s0 = s0 + 3 + 1 ∧ q3 = s0 + 3) ∨ (s0 = s0 + 3 + 3 ∧ q3 = s0 + 3 + 3)) →
    q1 = q0 + 1 ∧ q2 = q0 + 2 ∧ q3 = q0 + 3 := by
  decide

/-- The quadrants met by a walk on four points that goes down. -/
theorem fin4_down : ∀ s0 q0 q1 q2 q3 : Fin 4,
    ((s0 + 3 = s0 + 1 ∧ q0 = s0) ∨ (s0 + 3 = s0 + 3 ∧ q0 = s0 + 3)) →
    ((s0 + 2 = s0 + 3 + 1 ∧ q1 = s0 + 3) ∨ (s0 + 2 = s0 + 3 + 3 ∧ q1 = s0 + 3 + 3)) →
    ((s0 + 1 = s0 + 2 + 1 ∧ q2 = s0 + 2) ∨ (s0 + 1 = s0 + 2 + 3 ∧ q2 = s0 + 2 + 3)) →
    ((s0 = s0 + 1 + 1 ∧ q3 = s0 + 1) ∨ (s0 = s0 + 1 + 3 ∧ q3 = s0 + 1 + 3)) →
    q1 = q0 + 3 ∧ q2 = q0 + 2 ∧ q3 = q0 + 1 := by
  decide

/-- If `{σ k, σ (k + 1)} = {q k, q k + 1}` for all `k`, `σ` injective, `q` is a turn or a flip. -/
theorem fin4_adjacent {σ q : Fin 4 → Fin 4} (hσ : Function.Injective σ)
    (h : ∀ k, (σ k = q k ∧ σ (k + 1) = q k + 1) ∨ (σ k = q k + 1 ∧ σ (k + 1) = q k)) :
    (q 1 = q 0 + 1 ∧ q 2 = q 0 + 2 ∧ q 3 = q 0 + 3) ∨
      (q 1 = q 0 + 3 ∧ q 2 = q 0 + 2 ∧ q 3 = q 0 + 1) := by
  have b0 : (σ 1 = σ 0 + 1 ∧ q 0 = σ 0) ∨ (σ 1 = σ 0 + 3 ∧ q 0 = σ 0 + 3) :=
    fin4_step _ _ _ (h 0)
  have b1 : (σ 2 = σ 1 + 1 ∧ q 1 = σ 1) ∨ (σ 2 = σ 1 + 3 ∧ q 1 = σ 1 + 3) :=
    fin4_step _ _ _ (h 1)
  have b2 : (σ 3 = σ 2 + 1 ∧ q 2 = σ 2) ∨ (σ 3 = σ 2 + 3 ∧ q 2 = σ 2 + 3) :=
    fin4_step _ _ _ (h 2)
  have b3 : (σ 0 = σ 3 + 1 ∧ q 3 = σ 3) ∨ (σ 0 = σ 3 + 3 ∧ q 3 = σ 3 + 3) :=
    fin4_step _ _ _ (h 3)
  have h02 : σ 0 ≠ σ 2 := fun e => absurd (hσ e) (by decide)
  have h13 : σ 1 ≠ σ 3 := fun e => absurd (hσ e) (by decide)
  rcases fin4_cycle (σ 0) (σ 1) (σ 2) (σ 3) h02 h13 (b0.imp And.left And.left)
    (b1.imp And.left And.left) (b2.imp And.left And.left) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
  · rw [e1] at b0 b1
    rw [e2] at b1 b2
    rw [e3] at b2 b3
    exact Or.inl (fin4_up _ _ _ _ _ b0 b1 b2 b3)
  · rw [e1] at b0 b1
    rw [e2] at b1 b2
    rw [e3] at b2 b3
    exact Or.inr (fin4_down _ _ _ _ _ b0 b1 b2 b3)

/-- A rotation or a reflection of four points is injective. -/
theorem fin4_injective {q : Fin 4 → Fin 4}
    (h : (q 1 = q 0 + 1 ∧ q 2 = q 0 + 2 ∧ q 3 = q 0 + 3) ∨
      (q 1 = q 0 + 3 ∧ q 2 = q 0 + 2 ∧ q 3 = q 0 + 1)) : Function.Injective q := by
  have key : ∀ x0 x1 x2 x3 : Fin 4, ((x1 = x0 + 1 ∧ x2 = x0 + 2 ∧ x3 = x0 + 3) ∨
      (x1 = x0 + 3 ∧ x2 = x0 + 2 ∧ x3 = x0 + 1)) →
      x0 ≠ x1 ∧ x0 ≠ x2 ∧ x0 ≠ x3 ∧ x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 := by
    decide
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := key _ _ _ _ h
  intro a b hab
  fin_cases a <;> fin_cases b <;>
    first
    | rfl
    | exact absurd hab h01
    | exact absurd hab h02
    | exact absurd hab h03
    | exact absurd hab h12
    | exact absurd hab h13
    | exact absurd hab h23
    | exact absurd hab.symm h01
    | exact absurd hab.symm h02
    | exact absurd hab.symm h03
    | exact absurd hab.symm h12
    | exact absurd hab.symm h13
    | exact absurd hab.symm h23

/-- **The picture of a small square in another chart.**  Let `χ` be a homeomorphism between open
subsets of the plane that fixes the origin and preserves the cross, and let the square
`|re z| + |im z| ≤ ρ` lie in its source and be mapped into the open square
`|re z| + |im z| < 1`.  Then the images of the four sides of the small square form an arc
system `(t, β)`; the image of the cross in the small square consists of the segments from `0`
to the points `t j * i ^ j`; and the two pairs of opposite sides go to the two pairs of opposite
arcs. -/
theorem exists_isArcSystem_of_chart (χ : OpenPartialHomeomorph ℂ ℂ) (hχ0 : χ 0 = 0)
    (hcross : χ '' (cross ∩ χ.source) = cross ∩ χ.target) {ρ : ℝ} (hρ : 0 < ρ)
    (hsub : diamond ρ ⊆ χ.source) (himg : ∀ z ∈ diamond ρ, |(χ z).re| + |(χ z).im| < 1) :
    ∃ (t : Fin 4 → ℝ) (β : Fin 4 → Set ℂ) (s : Fin 4), IsArcSystem t β ∧
      χ '' (cross ∩ diamond ρ) = ⋃ j : Fin 4, segment ℝ 0 ((t j : ℂ) * I ^ (j : ℕ)) ∧
      χ '' (stdArc ρ 0 ∪ stdArc ρ 2) = β s ∪ β (s + 2) ∧
      χ '' (stdArc ρ 1 ∪ stdArc ρ 3) = β (s + 1) ∪ β (s + 3) := by
  obtain ⟨σ, t, ht, hσ⟩ := exists_perm_of_chart χ hχ0 hcross hρ hsub
  choose q hq using exists_quadrant_of_chart χ hcross hρ hsub
  have harc : ∀ k, stdArc ρ k ⊆ diamond ρ := stdArc_subset_diamond hρ.le
  have hcorner : ∀ k : Fin 4, (ρ : ℂ) * I ^ (k : ℕ) ∈ diamond ρ := fun k =>
    harc k (left_mem_segment ℝ _ _)
  have hsucc : ∀ k : Fin 4, k ≠ k + 1 := by decide
  -- the two end points of the side `k` go to the half-axes `q k` and `q k + 1`
  have hadj : ∀ k, (σ k = q k ∧ σ (k + 1) = q k + 1) ∨ (σ k = q k + 1 ∧ σ (k + 1) = q k) := by
    intro k
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := nonneg_of_quadrant χ hρ hsub (hq k)
    rw [(hσ k).1] at a1 a2
    rw [(hσ (k + 1)).1] at b1 b2
    have hne : σ k ≠ σ (k + 1) := fun e => hsucc k (σ.injective e)
    rcases eq_or_eq_add_one_of_nonneg (q k) (σ k) (ht _) a1 a2 with hk | hk <;>
      rcases eq_or_eq_add_one_of_nonneg (q k) (σ (k + 1)) (ht _) b1 b2 with hk1 | hk1
    · exact absurd (hk.trans hk1.symm) hne
    · exact Or.inl ⟨hk, hk1⟩
    · exact Or.inr ⟨hk, hk1⟩
    · exact absurd (hk.trans hk1.symm) hne
  have hqv := fin4_adjacent σ.injective hadj
  obtain ⟨e, hee⟩ : ∃ e : Fin 4 ≃ Fin 4, ∀ k, e k = q k :=
    ⟨Equiv.ofBijective q (Finite.injective_iff_bijective.1 (fin4_injective hqv)), fun _ => rfl⟩
  have he : ∀ k, e.symm (q k) = k := fun k => by rw [← hee k, e.symm_apply_apply]
  have he' : ∀ j, q (e.symm j) = j := fun j => by rw [← hee, e.apply_symm_apply]
  have hends : ∀ k : Fin 4,
      (χ ((ρ : ℂ) * I ^ (k : ℕ)) = (t (q k) : ℂ) * I ^ ((q k : Fin 4) : ℕ) ∧
      χ ((ρ : ℂ) * I ^ ((k + 1 : Fin 4) : ℕ)) =
        (t (q k + 1) : ℂ) * I ^ ((q k + 1 : Fin 4) : ℕ)) ∨
      (χ ((ρ : ℂ) * I ^ (k : ℕ)) = (t (q k + 1) : ℂ) * I ^ ((q k + 1 : Fin 4) : ℕ) ∧
      χ ((ρ : ℂ) * I ^ ((k + 1 : Fin 4) : ℕ)) = (t (q k) : ℂ) * I ^ ((q k : Fin 4) : ℕ)) := by
    intro k
    rcases hadj k with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      rw [← h2, ← h1]
      exact ⟨(hσ k).1, (hσ (k + 1)).1⟩
    · right
      rw [← h1, ← h2]
      exact ⟨(hσ k).1, (hσ (k + 1)).1⟩
  refine ⟨t, fun j => χ '' stdArc ρ (e.symm j), q 0, ⟨ht, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨k, rfl⟩ := σ.surjective j
    have h := himg _ (hcorner k)
    rw [(hσ k).1, abs_re_add_abs_im_ofReal_mul_I_pow, abs_of_pos (ht _)] at h
    exact h
  · intro j
    have hne : (ρ : ℂ) * I ^ ((e.symm j : Fin 4) : ℕ) ≠
        (ρ : ℂ) * I ^ ((e.symm j + 1 : Fin 4) : ℕ) := by
      intro h
      rw [I_pow_fin_add_one, ← mul_assoc] at h
      have h0 : (ρ : ℂ) * I ^ ((e.symm j : Fin 4) : ℕ) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') (pow_ne_zero _ Complex.I_ne_zero)
      have h1 : (1 : ℂ) = I := mul_left_cancel₀ h0 (by rw [mul_one]; exact h)
      have h2 := congrArg Complex.im h1
      simp at h2
    have hA := (Jordan.isArc_segment hne).image
      (χ.continuousOn.mono ((harc (e.symm j)).trans hsub))
      (χ.injOn.mono ((harc (e.symm j)).trans hsub))
    rcases hends (e.symm j) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, he' j] at hA
      exact hA
    · rw [h1, h2, he' j] at hA
      exact hA.symm
  · rintro j _ ⟨w, hw, rfl⟩
    by_cases hc : w ∈ cross
    · right
      rcases eq_or_eq_of_mem_stdArc_of_mem_cross hρ hw hc with rfl | rfl <;>
        rcases hends (e.symm j) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, he' j]
        exact Or.inl rfl
      · rw [h1, he' j]
        exact Or.inr rfl
      · rw [h2, he' j]
        exact Or.inr rfl
      · rw [h2, he' j]
        exact Or.inl rfl
    · left
      obtain ⟨v, ⟨hv1, hv2⟩, hv⟩ := hq _ w hw hc
      have hv' : χ w = I ^ ((q (e.symm j) : Fin 4) : ℕ) * v := hv.symm
      have h := himg w (harc _ hw)
      rw [hv', abs_re_add_abs_im_I_pow_mul, abs_of_pos hv1, abs_of_pos hv2] at h
      rw [he' j] at hv'
      exact ⟨v, ⟨hv1, hv2, h⟩, hv'.symm⟩
  · rw [cross_inter_diamond hρ.le, image_iUnion]
    exact (iUnion_congr fun k => (hσ k).2).trans
      (σ.surjective.iUnion_comp (fun j => segment ℝ 0 ((t j : ℂ) * I ^ (j : ℕ))))
  · have h2 : q 2 = q 0 + 2 := by
      rcases hqv with h | h <;> exact h.2.1
    show χ '' (stdArc ρ 0 ∪ stdArc ρ 2) =
      χ '' stdArc ρ (e.symm (q 0)) ∪ χ '' stdArc ρ (e.symm (q 0 + 2))
    rw [← h2, he 0, he 2, image_union]
  · show χ '' (stdArc ρ 1 ∪ stdArc ρ 3) =
      χ '' stdArc ρ (e.symm (q 0 + 1)) ∪ χ '' stdArc ρ (e.symm (q 0 + 3))
    rcases hqv with ⟨h1, -, h3⟩ | ⟨h1, -, h3⟩
    · rw [← h1, ← h3, he 1, he 3, image_union]
    · rw [← h1, ← h3, he 1, he 3, image_union, union_comm]

end MarkedSurface
