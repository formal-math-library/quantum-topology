import Canon.Lemmas.PlanarDomain.Polar

/-!
# Round planar regions: the unit disc with round holes

For centres `a : ι → ℂ` and radii `r : ι → ℝ`, the region `PlanarDomain.region a r` is the closed
unit disc with the open discs of centres `a i` and radii `r i` removed, and
`PlanarDomain.openRegion a r` is the open unit disc with the closed discs removed.

The region is compact and, for positive radii, its interior is the open region.  When the collar
annuli `‖z - a i‖ < 3 r i / 2` of the holes lie in the disc of radius `1 / 2` and are pairwise
disjoint, the polar collars of the boundary circles behave as expected: the collar
`polar (a i) (r i)` of the `i`-th hole meets the region exactly in its half `0 ≤ t`, the collar
`polar 0 1` of the unit circle meets it exactly in its half `t ≤ 0`, the collars have pairwise
disjoint ranges, and every point of the region outside the open region lies on one of the
boundary circles `t = 0`.
-/

open Set Metric

namespace PlanarDomain

variable {ι : Type*} {a : ι → ℂ} {r : ι → ℝ}

/-- The closed unit disc with the open round discs of centres `a i` and radii `r i` removed. -/
def region (a : ι → ℂ) (r : ι → ℝ) : Set ℂ :=
  {z | ‖z‖ ≤ 1 ∧ ∀ i, r i ≤ ‖z - a i‖}

/-- The open unit disc with the closed round discs of centres `a i` and radii `r i` removed. -/
def openRegion (a : ι → ℂ) (r : ι → ℝ) : Set ℂ :=
  {z | ‖z‖ < 1 ∧ ∀ i, r i < ‖z - a i‖}

/-- Membership in the region, spelled out. -/
theorem mem_region {z : ℂ} : z ∈ region a r ↔ ‖z‖ ≤ 1 ∧ ∀ i, r i ≤ ‖z - a i‖ :=
  Iff.rfl

/-- Membership in the open region, spelled out. -/
theorem mem_openRegion {z : ℂ} : z ∈ openRegion a r ↔ ‖z‖ < 1 ∧ ∀ i, r i < ‖z - a i‖ :=
  Iff.rfl

/-- The open region is contained in the region. -/
theorem openRegion_subset_region (a : ι → ℂ) (r : ι → ℝ) : openRegion a r ⊆ region a r :=
  fun _ hz => ⟨hz.1.le, fun i => (hz.2 i).le⟩

/-- The region is the closed unit disc minus the open discs. -/
theorem region_eq_inter (a : ι → ℂ) (r : ι → ℝ) :
    region a r = closedBall 0 1 ∩ ⋂ i, (ball (a i) (r i))ᶜ := by
  ext z
  simp [region, dist_eq_norm]

/-- The open region is the open unit disc minus the closed discs. -/
theorem openRegion_eq_inter (a : ι → ℂ) (r : ι → ℝ) :
    openRegion a r = ball 0 1 ∩ ⋂ i, (closedBall (a i) (r i))ᶜ := by
  ext z
  simp [openRegion, dist_eq_norm]

/-- The region is closed. -/
theorem isClosed_region (a : ι → ℂ) (r : ι → ℝ) : IsClosed (region a r) := by
  rw [region_eq_inter]
  exact isClosed_closedBall.inter (isClosed_iInter fun i => isOpen_ball.isClosed_compl)

/-- The region is compact. -/
theorem isCompact_region (a : ι → ℂ) (r : ι → ℝ) : IsCompact (region a r) := by
  refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (isClosed_region a r) ?_
  rw [region_eq_inter]
  exact inter_subset_left

/-- The open region is open, when there are finitely many holes. -/
theorem isOpen_openRegion [Finite ι] (a : ι → ℂ) (r : ι → ℝ) : IsOpen (openRegion a r) := by
  rw [openRegion_eq_inter]
  exact isOpen_ball.inter (isOpen_iInter_of_finite fun i => isClosed_closedBall.isOpen_compl)

/-- The interior of the region is the open region, for finitely many holes of positive radius. -/
theorem interior_region [Finite ι] (hr : ∀ i, 0 < r i) :
    interior (region a r) = openRegion a r := by
  refine Subset.antisymm ?_
    (interior_maximal (openRegion_subset_region a r) (isOpen_openRegion a r))
  intro z hz
  rw [region_eq_inter] at hz
  have h1 : z ∈ ball (0 : ℂ) 1 := by
    have h := interior_mono (inter_subset_left (s := closedBall (0 : ℂ) 1)
      (t := ⋂ i, (ball (a i) (r i))ᶜ)) hz
    rwa [interior_closedBall _ one_ne_zero] at h
  refine ⟨by simpa using h1, fun i => ?_⟩
  have h2 : z ∈ interior ((ball (a i) (r i))ᶜ) :=
    interior_mono (inter_subset_right.trans (iInter_subset _ i)) hz
  rw [interior_compl, closure_ball _ (hr i).ne'] at h2
  have h3 : ¬ dist z (a i) ≤ r i := h2
  rw [dist_eq_norm] at h3
  exact not_le.1 h3

/-- The open region is contained in the interior of the region, when there are finitely many
holes. -/
theorem openRegion_subset_interior_region [Finite ι] (a : ι → ℂ) (r : ι → ℝ) :
    openRegion a r ⊆ interior (region a r) :=
  interior_maximal (openRegion_subset_region a r) (isOpen_openRegion a r)

/-! ### The range of a polar collar -/

/-- The points of a polar collar lie in the open annulus `r / 2 < ‖z - a‖ < 3 r / 2`. -/
theorem norm_polar_sub_mem_Ioo (a : ℂ) {r : ℝ} (hr : 0 < r) (p : ℝ × Circle) :
    r / 2 < ‖polar a r p - a‖ ∧ ‖polar a r p - a‖ < 3 * r / 2 := by
  rw [norm_polar_sub a hr]
  have h1 := half_lt_kappa p.1
  have h2 := kappa_lt p.1
  constructor <;> nlinarith

/-- The range of a polar collar is the open annulus `r / 2 < ‖z - a‖ < 3 r / 2`. -/
theorem range_polar (a : ℂ) {r : ℝ} (hr : 0 < r) :
    range (polar a r) = {z | r / 2 < ‖z - a‖ ∧ ‖z - a‖ < 3 * r / 2} := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    exact norm_polar_sub_mem_Ioo a hr p
  · rintro ⟨h₁, h₂⟩
    exact ⟨polarInv a r z, polar_polarInv a hr h₁ h₂⟩

/-- The norm of a point of the polar collar of the unit circle. -/
theorem norm_polar_zero_one (p : ℝ × Circle) : ‖polar 0 1 p‖ = kappa p.1 := by
  have h := norm_polar_sub 0 one_pos p
  rwa [sub_zero, one_mul] at h

/-- The circle `t = 0` of the polar collar of the unit circle is the unit circle. -/
theorem polar_zero_one_zero (w : Circle) : polar 0 1 (0, w) = w := by
  simp [polar, kappa_zero]

/-! ### Separation of the collars -/

/-- A point of the collar annulus of a hole lies in the disc of radius `1 / 2`. -/
theorem norm_lt_half_of_norm_sub_lt {i : ι} (ha : ‖a i‖ + 3 * r i / 2 < 1 / 2) {z : ℂ}
    (hz : ‖z - a i‖ < 3 * r i / 2) : ‖z‖ < 1 / 2 := by
  have h := norm_sub_norm_le z (a i)
  linarith

/-- A point outside the disc of radius `1 / 2` lies outside the collar annuli of the holes. -/
theorem lt_norm_sub_of_half_lt_norm {i : ι} (ha : ‖a i‖ + 3 * r i / 2 < 1 / 2) {z : ℂ}
    (hz : 1 / 2 < ‖z‖) : 3 * r i / 2 < ‖z - a i‖ := by
  by_contra h
  have h1 := norm_sub_norm_le z (a i)
  linarith [not_lt.1 h]

/-- A point of the collar annulus of a hole lies outside the collar annuli of the other
holes. -/
theorem lt_norm_sub_of_norm_sub_lt
    (hsep : Pairwise fun i j => 3 * r i / 2 + 3 * r j / 2 < ‖a i - a j‖) {i j : ι} (hij : i ≠ j)
    {z : ℂ} (hz : ‖z - a i‖ < 3 * r i / 2) : 3 * r j / 2 < ‖z - a j‖ := by
  have h1 : ‖a i - a j‖ ≤ ‖z - a i‖ + ‖z - a j‖ := by
    have h := norm_sub_le (z - a j) (z - a i)
    have e : z - a j - (z - a i) = a i - a j := by ring
    rw [e] at h
    linarith
  have h2 := hsep hij
  linarith

/-- The collar annuli of distinct holes are disjoint. -/
theorem eq_of_norm_sub_lt (hsep : Pairwise fun i j => 3 * r i / 2 + 3 * r j / 2 < ‖a i - a j‖)
    {i j : ι} {z : ℂ} (hi : ‖z - a i‖ < 3 * r i / 2) (hj : ‖z - a j‖ < 3 * r j / 2) : i = j := by
  by_contra hij
  exact absurd hj (not_lt.2 (lt_norm_sub_of_norm_sub_lt hsep hij hi).le)

/-- The polar collars of distinct holes have disjoint ranges. -/
theorem disjoint_range_polar (hr : ∀ i, 0 < r i)
    (hsep : Pairwise fun i j => 3 * r i / 2 + 3 * r j / 2 < ‖a i - a j‖) {i j : ι} (hij : i ≠ j) :
    Disjoint (range (polar (a i) (r i))) (range (polar (a j) (r j))) := by
  rw [Set.disjoint_left]
  rintro z ⟨p, rfl⟩ ⟨q, hq⟩
  refine hij (eq_of_norm_sub_lt hsep (norm_polar_sub_mem_Ioo (a i) (hr i) p).2 ?_)
  rw [← hq]
  exact (norm_polar_sub_mem_Ioo (a j) (hr j) q).2

/-- The polar collar of a hole and the polar collar of the unit circle have disjoint ranges. -/
theorem disjoint_range_polar_zero_one (hr : ∀ i, 0 < r i)
    (ha : ∀ i, ‖a i‖ + 3 * r i / 2 < 1 / 2) (i : ι) :
    Disjoint (range (polar (a i) (r i))) (range (polar 0 1)) := by
  rw [Set.disjoint_left]
  rintro z ⟨p, rfl⟩ ⟨q, hq⟩
  have h1 := norm_lt_half_of_norm_sub_lt (ha i) (norm_polar_sub_mem_Ioo (a i) (hr i) p).2
  rw [← hq, norm_polar_zero_one] at h1
  exact absurd (half_lt_kappa q.1) (not_lt.2 h1.le)

/-! ### The collars of the holes -/

/-- The polar collar of a hole meets the region exactly in its half `0 ≤ t`. -/
theorem polar_mem_region_iff (hr : ∀ i, 0 < r i) (ha : ∀ i, ‖a i‖ + 3 * r i / 2 < 1 / 2)
    (hsep : Pairwise fun i j => 3 * r i / 2 + 3 * r j / 2 < ‖a i - a j‖) (i : ι) (t : ℝ)
    (w : Circle) : polar (a i) (r i) (t, w) ∈ region a r ↔ 0 ≤ t := by
  have hn := norm_polar_sub (a i) (hr i) (t, w)
  have hlt := (norm_polar_sub_mem_Ioo (a i) (hr i) (t, w)).2
  constructor
  · intro h
    have h1 := h.2 i
    rw [hn] at h1
    exact one_le_kappa_iff.1 (le_of_mul_le_mul_left (by linarith) (hr i))
  · intro ht
    refine ⟨(norm_lt_half_of_norm_sub_lt (ha i) hlt).le.trans (by norm_num), fun j => ?_⟩
    rcases eq_or_ne i j with rfl | hij
    · rw [hn]
      nlinarith [one_le_kappa_iff.2 ht, hr i]
    · linarith [lt_norm_sub_of_norm_sub_lt hsep hij hlt, hr j]

/-- The polar collar of a hole meets the open region exactly in its half `0 < t`. -/
theorem polar_mem_openRegion_iff (hr : ∀ i, 0 < r i) (ha : ∀ i, ‖a i‖ + 3 * r i / 2 < 1 / 2)
    (hsep : Pairwise fun i j => 3 * r i / 2 + 3 * r j / 2 < ‖a i - a j‖) (i : ι) (t : ℝ)
    (w : Circle) : polar (a i) (r i) (t, w) ∈ openRegion a r ↔ 0 < t := by
  have hn := norm_polar_sub (a i) (hr i) (t, w)
  have hlt := (norm_polar_sub_mem_Ioo (a i) (hr i) (t, w)).2
  constructor
  · intro h
    have h1 := h.2 i
    rw [hn] at h1
    exact one_lt_kappa_iff.1 (lt_of_mul_lt_mul_left (by linarith) (hr i).le)
  · intro ht
    refine ⟨(norm_lt_half_of_norm_sub_lt (ha i) hlt).trans (by norm_num), fun j => ?_⟩
    rcases eq_or_ne i j with rfl | hij
    · rw [hn]
      nlinarith [one_lt_kappa_iff.2 ht, hr i]
    · linarith [lt_norm_sub_of_norm_sub_lt hsep hij hlt, hr j]

/-- The half `0 ≤ t` of the polar collar of a hole lies in the region. -/
theorem polar_mem_region (hr : ∀ i, 0 < r i) (ha : ∀ i, ‖a i‖ + 3 * r i / 2 < 1 / 2)
    (hsep : Pairwise fun i j => 3 * r i / 2 + 3 * r j / 2 < ‖a i - a j‖) (i : ι) {t : ℝ}
    (ht : 0 ≤ t) (w : Circle) : polar (a i) (r i) (t, w) ∈ region a r :=
  (polar_mem_region_iff hr ha hsep i t w).2 ht

/-- The half `0 < t` of the polar collar of a hole lies in the open region. -/
theorem polar_mem_openRegion (hr : ∀ i, 0 < r i) (ha : ∀ i, ‖a i‖ + 3 * r i / 2 < 1 / 2)
    (hsep : Pairwise fun i j => 3 * r i / 2 + 3 * r j / 2 < ‖a i - a j‖) (i : ι) {t : ℝ}
    (ht : 0 < t) (w : Circle) : polar (a i) (r i) (t, w) ∈ openRegion a r :=
  (polar_mem_openRegion_iff hr ha hsep i t w).2 ht

/-- A point of the region in the collar annulus of a hole is the image of its inverse polar
coordinates. -/
theorem polar_polarInv_of_mem_region (hr : ∀ i, 0 < r i) {z : ℂ} (hz : z ∈ region a r) {i : ι}
    (hzi : ‖z - a i‖ < 3 * r i / 2) : polar (a i) (r i) (polarInv (a i) (r i) z) = z :=
  polar_polarInv (a i) (hr i) (by linarith [hz.2 i, hr i]) hzi

/-- On the part of the region in the collar annulus of a hole, the first inverse polar
coordinate is non-negative. -/
theorem polarInv_fst_nonneg (hr : ∀ i, 0 < r i) {z : ℂ} (hz : z ∈ region a r) {i : ι}
    (hzi : ‖z - a i‖ < 3 * r i / 2) : 0 ≤ (polarInv (a i) (r i) z).1 := by
  refine kappaInv_nonneg ?_ ?_
  · rw [le_div_iff₀ (hr i)]
    linarith [hz.2 i]
  · rw [div_lt_iff₀ (hr i)]
    linarith

/-- On the part of the open region in the collar annulus of a hole, the first inverse polar
coordinate is positive. -/
theorem polarInv_fst_pos (hr : ∀ i, 0 < r i) {z : ℂ} (hz : z ∈ openRegion a r) {i : ι}
    (hzi : ‖z - a i‖ < 3 * r i / 2) : 0 < (polarInv (a i) (r i) z).1 := by
  refine kappaInv_pos ?_ ?_
  · rw [lt_div_iff₀ (hr i)]
    linarith [hz.2 i]
  · rw [div_lt_iff₀ (hr i)]
    linarith

/-- The half `0 ≤ t` of the polar collar of a hole is the part of the region in the collar
annulus of that hole. -/
theorem image_polar_Ici (hr : ∀ i, 0 < r i) (ha : ∀ i, ‖a i‖ + 3 * r i / 2 < 1 / 2)
    (hsep : Pairwise fun i j => 3 * r i / 2 + 3 * r j / 2 < ‖a i - a j‖) (i : ι) :
    polar (a i) (r i) '' (Ici 0 ×ˢ univ) = region a r ∩ {z | ‖z - a i‖ < 3 * r i / 2} := by
  ext z
  constructor
  · rintro ⟨⟨t, w⟩, ht, rfl⟩
    exact ⟨polar_mem_region hr ha hsep i ht.1 w,
      (norm_polar_sub_mem_Ioo (a i) (hr i) (t, w)).2⟩
  · rintro ⟨hz, hzi⟩
    exact ⟨polarInv (a i) (r i) z, ⟨polarInv_fst_nonneg hr hz hzi, mem_univ _⟩,
      polar_polarInv_of_mem_region hr hz hzi⟩

/-! ### The collar of the unit circle -/

/-- The polar collar of the unit circle meets the region exactly in its half `t ≤ 0`. -/
theorem polar_zero_one_mem_region_iff (hr : ∀ i, 0 < r i)
    (ha : ∀ i, ‖a i‖ + 3 * r i / 2 < 1 / 2) (t : ℝ) (w : Circle) :
    polar 0 1 (t, w) ∈ region a r ↔ t ≤ 0 := by
  have hn := norm_polar_zero_one (t, w)
  constructor
  · intro h
    have h1 := h.1
    rw [hn] at h1
    exact kappa_le_one_iff.1 h1
  · intro ht
    refine ⟨by rw [hn]; exact kappa_le_one_iff.2 ht, fun j => ?_⟩
    have h1 : (1 : ℝ) / 2 < ‖polar 0 1 (t, w)‖ := by
      rw [hn]
      exact half_lt_kappa t
    linarith [lt_norm_sub_of_half_lt_norm (ha j) h1, hr j]

/-- The polar collar of the unit circle meets the open region exactly in its half `t < 0`. -/
theorem polar_zero_one_mem_openRegion_iff (hr : ∀ i, 0 < r i)
    (ha : ∀ i, ‖a i‖ + 3 * r i / 2 < 1 / 2) (t : ℝ) (w : Circle) :
    polar 0 1 (t, w) ∈ openRegion a r ↔ t < 0 := by
  have hn := norm_polar_zero_one (t, w)
  constructor
  · intro h
    have h1 := h.1
    rw [hn] at h1
    by_contra h2
    exact absurd (one_le_kappa_iff.2 (not_lt.1 h2)) (not_le.2 h1)
  · intro ht
    have h2 : kappa t < 1 := by
      by_contra h3
      exact absurd (one_le_kappa_iff.1 (not_lt.1 h3)) (not_le.2 ht)
    refine ⟨by rw [hn]; exact h2, fun j => ?_⟩
    have h1 : (1 : ℝ) / 2 < ‖polar 0 1 (t, w)‖ := by
      rw [hn]
      exact half_lt_kappa t
    linarith [lt_norm_sub_of_half_lt_norm (ha j) h1, hr j]

/-- The inward half of the polar collar of the unit circle lies in the region. -/
theorem polar_zero_one_neg_mem_region (hr : ∀ i, 0 < r i)
    (ha : ∀ i, ‖a i‖ + 3 * r i / 2 < 1 / 2) {t : ℝ} (ht : 0 ≤ t) (w : Circle) :
    polar 0 1 (-t, w) ∈ region a r :=
  (polar_zero_one_mem_region_iff hr ha (-t) w).2 (neg_nonpos.2 ht)

/-- The strictly inward half of the polar collar of the unit circle lies in the open region. -/
theorem polar_zero_one_neg_mem_openRegion (hr : ∀ i, 0 < r i)
    (ha : ∀ i, ‖a i‖ + 3 * r i / 2 < 1 / 2) {t : ℝ} (ht : 0 < t) (w : Circle) :
    polar 0 1 (-t, w) ∈ openRegion a r :=
  (polar_zero_one_mem_openRegion_iff hr ha (-t) w).2 (neg_lt_zero.2 ht)

/-- A point of the region outside the disc of radius `1 / 2` is the image of its inverse polar
coordinates with respect to the unit circle. -/
theorem polar_zero_one_polarInv_of_mem_region {z : ℂ} (hz : z ∈ region a r)
    (hz2 : 1 / 2 < ‖z‖) : polar 0 1 (polarInv 0 1 z) = z := by
  refine polar_polarInv 0 one_pos ?_ ?_
  · rw [sub_zero]
    linarith
  · rw [sub_zero]
    linarith [hz.1]

/-- On the part of the region outside the disc of radius `1 / 2`, the first inverse polar
coordinate with respect to the unit circle is non-positive. -/
theorem polarInv_zero_one_fst_nonpos (hr : ∀ i, 0 < r i)
    (ha : ∀ i, ‖a i‖ + 3 * r i / 2 < 1 / 2) {z : ℂ} (hz : z ∈ region a r) (hz2 : 1 / 2 < ‖z‖) :
    (polarInv 0 1 z).1 ≤ 0 := by
  have h := polar_zero_one_polarInv_of_mem_region hz hz2
  rw [← h] at hz
  exact (polar_zero_one_mem_region_iff hr ha _ _).1 hz

/-- On the part of the open region outside the disc of radius `1 / 2`, the first inverse polar
coordinate with respect to the unit circle is negative. -/
theorem polarInv_zero_one_fst_neg (hr : ∀ i, 0 < r i)
    (ha : ∀ i, ‖a i‖ + 3 * r i / 2 < 1 / 2) {z : ℂ} (hz : z ∈ openRegion a r)
    (hz2 : 1 / 2 < ‖z‖) : (polarInv 0 1 z).1 < 0 := by
  have h := polar_zero_one_polarInv_of_mem_region (openRegion_subset_region a r hz) hz2
  rw [← h] at hz
  exact (polar_zero_one_mem_openRegion_iff hr ha _ _).1 hz

/-- The half `t ≤ 0` of the polar collar of the unit circle is the part of the region outside
the disc of radius `1 / 2`. -/
theorem image_polar_zero_one_Iic (hr : ∀ i, 0 < r i) (ha : ∀ i, ‖a i‖ + 3 * r i / 2 < 1 / 2) :
    polar 0 1 '' (Iic 0 ×ˢ univ) = region a r ∩ {z | 1 / 2 < ‖z‖} := by
  ext z
  constructor
  · rintro ⟨⟨t, w⟩, ht, rfl⟩
    refine ⟨(polar_zero_one_mem_region_iff hr ha t w).2 ht.1, ?_⟩
    change 1 / 2 < ‖polar 0 1 (t, w)‖
    rw [norm_polar_zero_one]
    exact half_lt_kappa t
  · rintro ⟨hz, hz2⟩
    exact ⟨polarInv 0 1 z, ⟨polarInv_zero_one_fst_nonpos hr ha hz hz2, mem_univ _⟩,
      polar_zero_one_polarInv_of_mem_region hz hz2⟩

/-! ### The boundary circles -/

/-- A point at distance `r` from `a` lies on the circle `t = 0` of the polar collar. -/
theorem polar_zero_dir {a : ℂ} {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z - a‖ = r) :
    polar a r (0, dir (z - a)) = z := by
  have hne : z - a ≠ 0 := by
    rw [← norm_pos_iff, hz]
    exact hr
  have h := norm_mul_dir hne
  rw [hz] at h
  simp only [polar, kappa_zero, mul_one]
  rw [h]
  ring

/-- Every point of the region lies in the open region, on the boundary circle of a hole, or on
the unit circle. -/
theorem mem_openRegion_or_of_mem_region (hr : ∀ i, 0 < r i) {z : ℂ} (hz : z ∈ region a r) :
    z ∈ openRegion a r ∨ (∃ i w, polar (a i) (r i) (0, w) = z) ∨ ∃ w, polar 0 1 (0, w) = z := by
  by_cases h1 : ‖z‖ = 1
  · refine Or.inr (Or.inr ⟨dir (z - 0), polar_zero_dir one_pos ?_⟩)
    rw [sub_zero, h1]
  by_cases h2 : ∃ i, ‖z - a i‖ = r i
  · obtain ⟨i, hi⟩ := h2
    exact Or.inr (Or.inl ⟨i, dir (z - a i), polar_zero_dir (hr i) hi⟩)
  · refine Or.inl ⟨lt_of_le_of_ne hz.1 h1, fun i => lt_of_le_of_ne (hz.2 i) ?_⟩
    exact fun h => h2 ⟨i, h.symm⟩

/-- Every point of the region lies in the open region or in the range of one of the polar
collars. -/
theorem region_subset_union (hr : ∀ i, 0 < r i) :
    region a r ⊆ openRegion a r ∪ (⋃ i, polar (a i) (r i) '' (Ici 0 ×ˢ univ)) ∪
      polar 0 1 '' (Iic 0 ×ˢ univ) := by
  intro z hz
  rcases mem_openRegion_or_of_mem_region hr hz with h | ⟨i, w, h⟩ | ⟨w, h⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (mem_iUnion.2 ⟨i, (0, w), ⟨mem_Ici.2 le_rfl, mem_univ _⟩, h⟩))
  · exact Or.inr ⟨(0, w), ⟨mem_Iic.2 le_rfl, mem_univ _⟩, h⟩

end PlanarDomain
