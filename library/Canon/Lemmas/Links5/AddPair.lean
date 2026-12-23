/-
A basepoint and two small crossing circles, added to a pointed Heegaard diagram.
-/
import Canon.Lemmas.Links5.ChartCircle
import Canon.Lemmas.Links5.CycleInsertion
import Canon.Lemmas.Links5.DiscBoundary

/-!
# Two small circles and a basepoint, added to a pointed Heegaard diagram

Let `x` be a point of a pointed Heegaard diagram off the circles and the basepoints.  In a small
disc about `x` there is room for a new lower circle to the left of `x` and a new upper circle about
`x` which cross in two points, and for a new basepoint inside both of them.  The result is again a
pointed diagram.

## Main definitions and results

* `Published5.IsClearDisc`: the discs used, given by a length `ε`.
* `Published5.addPair`: the new diagram.
* `Published5.exists_isClearDisc`: there is room about every point off a closed set.
-/

open Set Metric Topology FloerAnalysis

open scoped Manifold ContDiff

noncomputable section

namespace Published5

section Disc

variable {S : Type*} [TopologicalSpace S]
  {φ : OpenPartialHomeomorph S ℂ} {a : ℂ} {r ρ : ℝ}

/-- A closed disc of a chart without its open disc is the circle. -/
theorem image_closedBall_sdiff_image_ball (h : closedBall a r ⊆ φ.target) :
    φ.symm '' closedBall a r \ φ.symm '' ball a r = φ.symm '' sphere a r := by
  rw [← closedBall_sdiff_ball]
  exact ((φ.symm.injOn.mono h).image_sdiff_subset ball_subset_closedBall).symm

/-- The complement of a family of circles with one more circle. -/
theorem compl_iUnion_cons {S : Type*} {d : ℕ} (c : Circle → S) (γ : Fin d → Circle → S) :
    (⋃ i, range ((Fin.cons c γ : Fin (d + 1) → Circle → S) i))ᶜ =
      (⋃ i, range (γ i))ᶜ \ range c := by
  rw [sdiff_eq, ← compl_union, compl_inj_iff]
  ext p
  simp only [mem_iUnion, mem_union, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
  exact or_comm

variable [T2Space S] {d : ℕ} {γ : Fin d → Circle → S}

/-- The components of the complement of a family of circles, to which one small circle about `a` is
added: the disc of the new circle is one of them. -/
theorem connectedComponentIn_cons_of_mem (hr : 0 < r) (hρ : r < ρ) (h : ball a ρ ⊆ φ.target)
    (hγ : Disjoint (φ.symm '' ball a ρ) (⋃ i, range (γ i))) {p : S} (hp : p ∈ φ.symm '' ball a r) :
    connectedComponentIn (⋃ i, range ((Fin.cons (chartCircle φ a r) γ :
      Fin (d + 1) → Circle → S) i))ᶜ p = φ.symm '' ball a r := by
  have h1 : closedBall a r ⊆ ball a ρ := closedBall_subset_ball hρ
  have h2 : ball a r ⊆ φ.target := (ball_subset_closedBall.trans h1).trans h
  rw [compl_iUnion_cons, range_chartCircle φ a hr, ← image_closedBall_sdiff_image_ball (h1.trans h)]
  exact connectedComponentIn_cut_of_mem (φ.symm.isOpen_image_of_subset_source isOpen_ball h2)
    ((convex_ball a r).isPreconnected.image _ (φ.continuousOn_symm.mono h2))
    ((isCompact_closedBall a r).image_of_continuousOn
      (φ.continuousOn_symm.mono (h1.trans h))).isClosed
    (image_mono ball_subset_closedBall)
    ((image_mono h1).trans (subset_compl_iff_disjoint_right.2 hγ)) hp

/-- The components of the complement of a family of circles, to which one small circle about `a` is
added: outside the disc of the new circle they are the old components without this disc. -/
theorem connectedComponentIn_cons_of_notMem [LocallyConnectedSpace S]
    (hγc : IsClosed (⋃ i, range (γ i))) (hr : 0 < r) (hρ : r < ρ) (h : ball a ρ ⊆ φ.target)
    (hγ : Disjoint (φ.symm '' ball a ρ) (⋃ i, range (γ i))) {p : S} (hpγ : p ∉ ⋃ i, range (γ i))
    (hp : p ∉ φ.symm '' closedBall a r) :
    connectedComponentIn (⋃ i, range ((Fin.cons (chartCircle φ a r) γ :
      Fin (d + 1) → Circle → S) i))ᶜ p =
      connectedComponentIn (⋃ i, range (γ i))ᶜ p \ φ.symm '' closedBall a r := by
  have h1 : closedBall a r ⊆ ball a ρ := closedBall_subset_ball hρ
  have h2 : ball a r ⊆ φ.target := (ball_subset_closedBall.trans h1).trans h
  rw [compl_iUnion_cons, range_chartCircle φ a hr, ← image_closedBall_sdiff_image_ball (h1.trans h)]
  refine connectedComponentIn_cut_of_notMem hγc.isOpen_compl
    (φ.symm.isOpen_image_of_subset_source isOpen_ball h2)
    ((isCompact_closedBall a r).image_of_continuousOn
      (φ.continuousOn_symm.mono (h1.trans h))).isClosed
    (image_mono ball_subset_closedBall) (image_mono h1)
    (φ.symm.isOpen_image_of_subset_source isOpen_ball h) (subset_compl_iff_disjoint_right.2 hγ)
    ((convex_ball a ρ).isPreconnected.image _ (φ.continuousOn_symm.mono h)) ?_ hpγ hp
  rw [← (φ.symm.injOn.mono h).image_sdiff_subset h1]
  exact (isPreconnected_ball_sdiff_closedBall a hr.le).image _
    (φ.continuousOn_symm.mono (sdiff_subset.trans h))

/-- If points pick out the components of the complement of a family of circles, then they do so
together with one more point after a small circle about this point is added. -/
theorem existsUnique_mem_component_chartCircle [LocallyConnectedSpace S]
    (hγc : IsClosed (⋃ i, range (γ i))) (hr : 0 < r) (hρ : r < ρ) (h : ball a ρ ⊆ φ.target)
    (hγ : Disjoint (φ.symm '' ball a ρ) (⋃ i, range (γ i))) {k : ℕ} {w : Fin k → S} {w₀ : S}
    (hw₀ : w₀ ∈ φ.symm '' ball a r) (hw : ∀ m, w m ∉ φ.symm '' closedBall a r)
    (hu : ∀ p ∉ ⋃ i, range (γ i), ∃! m, w m ∈ connectedComponentIn (⋃ i, range (γ i))ᶜ p) {p : S}
    (hp : p ∉ ⋃ i, range ((Fin.cons (chartCircle φ a r) γ : Fin (d + 1) → Circle → S) i)) :
    ∃! m, (Fin.cons w₀ w : Fin (k + 1) → S) m ∈ connectedComponentIn (⋃ i, range
      ((Fin.cons (chartCircle φ a r) γ : Fin (d + 1) → Circle → S) i))ᶜ p := by
  have h1 : closedBall a r ⊆ ball a ρ := closedBall_subset_ball hρ
  by_cases hpa : p ∈ φ.symm '' ball a r
  · rw [connectedComponentIn_cons_of_mem hr hρ h hγ hpa]
    refine ⟨0, hw₀, fun m hm => ?_⟩
    induction m using Fin.cases with
    | zero => rfl
    | succ m => exact absurd (image_mono ball_subset_closedBall hm) (hw m)
  · rw [← mem_compl_iff, compl_iUnion_cons, range_chartCircle φ a hr,
      ← image_closedBall_sdiff_image_ball (h1.trans h)] at hp
    have hpK : p ∉ φ.symm '' closedBall a r := fun h' => hp.2 ⟨h', hpa⟩
    rw [connectedComponentIn_cons_of_notMem hγc hr hρ h hγ hp.1 hpK]
    obtain ⟨m, hm, hm'⟩ := hu p hp.1
    refine ⟨m.succ, ⟨hm, hw m⟩, fun q hq => ?_⟩
    induction q using Fin.cases with
    | zero => exact absurd (image_mono ball_subset_closedBall hw₀) hq.2
    | succ q => exact congrArg Fin.succ (hm' q hq.1)

end Disc

section Room

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- There is *room of size* `ε` about the point `x` off the set `K`: in the chart of the surface at
`x`, the closed disc of radius `8 ε` about `x` lies in the chart and misses `K`. -/
def IsClearDisc (x : S) (K : Set S) (ε : ℝ) : Prop :=
  0 < ε ∧ closedBall (chartAt ℂ x x) (8 * ε) ⊆ (chartAt ℂ x).target ∧
    Disjoint ((chartAt ℂ x).symm '' closedBall (chartAt ℂ x x) (8 * ε)) K

/-- There is room about every point off a closed set. -/
theorem exists_isClearDisc {x : S} {K : Set S} (hK : IsClosed K) (hx : x ∉ K) :
    ∃ ε, IsClearDisc x K ε := by
  have h : (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' Kᶜ ∈ 𝓝 (chartAt ℂ x x) :=
    ((chartAt ℂ x).symm.isOpen_inter_preimage hK.isOpen_compl).mem_nhds
      ⟨mem_chart_target ℂ x, by rwa [mem_preimage, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]⟩
  obtain ⟨R, hR, h'⟩ := nhds_basis_closedBall.mem_iff.1 h
  have h8 : 8 * (R / 8) = R := by ring
  refine ⟨R / 8, by positivity, ?_, ?_⟩ <;> rw [h8]
  · exact fun ζ hζ => (h' hζ).1
  · rw [disjoint_left]
    rintro _ ⟨ζ, hζ, rfl⟩
    exact (h' hζ).2

/-- The point at distance `t ε` to the right of `x`, in the chart at `x`. -/
def nearPoint (x : S) (ε t : ℝ) : S :=
  (chartAt ℂ x).symm (chartAt ℂ x x + (t * ε : ℝ))

/-- The point at distance `0` is `x`. -/
theorem nearPoint_zero (x : S) (ε : ℝ) : nearPoint x ε 0 = x := by
  rw [nearPoint, zero_mul, Complex.ofReal_zero, add_zero,
    (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]

/-- The circle of radius `2 ε` about the point at distance `t ε` to the right of `x`, in the chart
at `x`. -/
def nearCircle (x : S) (ε t : ℝ) : Circle → S :=
  chartCircle (chartAt ℂ x) (chartAt ℂ x x + (t * ε : ℝ)) (2 * ε)

variable {x : S} {K : Set S} {ε s t r : ℝ}

/-- The distance of two points of the horizontal line through `x`. -/
theorem dist_add_mul (ζ : ℂ) (hε : 0 < ε) :
    dist (ζ + (s * ε : ℝ)) (ζ + (t * ε : ℝ)) = |s - t| * ε := by
  rw [dist_add_left, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, ← sub_mul,
    Real.norm_eq_abs, abs_mul, abs_of_pos hε]

namespace IsClearDisc

/-- Room off a set is room off every smaller set. -/
theorem mono (h : IsClearDisc x K ε) {K' : Set S} (hK : K' ⊆ K) : IsClearDisc x K' ε :=
  ⟨h.1, h.2.1, h.2.2.mono_right hK⟩

/-- Small discs about points near `x` lie in the chosen disc. -/
theorem closedBall_subset (h : IsClearDisc x K ε) (ht : |t| + r ≤ 8) :
    closedBall (chartAt ℂ x x + (t * ε : ℝ)) (r * ε) ⊆ closedBall (chartAt ℂ x x) (8 * ε) := by
  refine closedBall_subset_closedBall' ?_
  have h0 := dist_add_mul (s := t) (t := 0) (chartAt ℂ x x) h.1
  rw [zero_mul, Complex.ofReal_zero, add_zero, sub_zero] at h0
  rw [h0, ← add_mul, add_comm]
  exact mul_le_mul_of_nonneg_right ht h.1.le

/-- A point near `x` lies in the image of a set of the chart exactly when its coordinate lies in
the set. -/
theorem nearPoint_mem_iff (h : IsClearDisc x K ε) (hs : |s| ≤ 8) {A : Set ℂ}
    (hA : A ⊆ closedBall (chartAt ℂ x x) (8 * ε)) :
    nearPoint x ε s ∈ (chartAt ℂ x).symm '' A ↔ chartAt ℂ x x + (s * ε : ℝ) ∈ A := by
  have h1 : chartAt ℂ x x + (s * ε : ℝ) ∈ (chartAt ℂ x).target :=
    h.2.1 (h.closedBall_subset (r := 0) (by linarith) (by simp))
  exact (chartAt ℂ x).symm.injOn.mem_image_iff (hA.trans h.2.1) h1

/-- The points near `x` in a small open disc. -/
theorem nearPoint_mem_ball_iff (h : IsClearDisc x K ε) (hs : |s| ≤ 8) (ht : |t| + r ≤ 8) :
    nearPoint x ε s ∈ (chartAt ℂ x).symm '' ball (chartAt ℂ x x + (t * ε : ℝ)) (r * ε) ↔
      |s - t| < r := by
  rw [h.nearPoint_mem_iff hs (ball_subset_closedBall.trans (h.closedBall_subset ht)), mem_ball,
    dist_add_mul _ h.1, mul_lt_mul_iff_left₀ h.1]

/-- The points near `x` in a small closed disc. -/
theorem nearPoint_mem_closedBall_iff (h : IsClearDisc x K ε) (hs : |s| ≤ 8) (ht : |t| + r ≤ 8) :
    nearPoint x ε s ∈ (chartAt ℂ x).symm '' closedBall (chartAt ℂ x x + (t * ε : ℝ)) (r * ε) ↔
      |s - t| ≤ r := by
  rw [h.nearPoint_mem_iff hs (h.closedBall_subset ht), mem_closedBall, dist_add_mul _ h.1,
    mul_le_mul_iff_left₀ h.1]

/-- The small discs miss the set `K`. -/
theorem disjoint_closedBall (h : IsClearDisc x K ε) (ht : |t| + r ≤ 8) :
    Disjoint ((chartAt ℂ x).symm '' closedBall (chartAt ℂ x x + (t * ε : ℝ)) (r * ε)) K :=
  h.2.2.mono_left (image_mono (h.closedBall_subset ht))

/-- The points near `x` lie off `K`. -/
theorem nearPoint_notMem (h : IsClearDisc x K ε) (hs : |s| ≤ 8) : nearPoint x ε s ∉ K :=
  disjoint_left.1 (h.disjoint_closedBall (t := s) (r := 0) (by linarith))
    ((h.nearPoint_mem_closedBall_iff hs (by linarith)).2 (by simp))

/-- Points at different distances from `x` are different. -/
theorem nearPoint_inj (h : IsClearDisc x K ε) (hs : |s| ≤ 8) (ht : |t| ≤ 8)
    (hst : nearPoint x ε s = nearPoint x ε t) : s = t := by
  have := (h.nearPoint_mem_closedBall_iff (t := t) (r := 0) hs (by linarith)).1
    (hst ▸ (h.nearPoint_mem_closedBall_iff (t := t) (r := 0) ht (by linarith)).2 (by simp))
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

/-- The small circles have the circle of their disc as range. -/
theorem range_nearCircle (h : IsClearDisc x K ε) (t : ℝ) : range (nearCircle x ε t) =
    (chartAt ℂ x).symm '' sphere (chartAt ℂ x x + (t * ε : ℝ)) (2 * ε) :=
  range_chartCircle _ _ (mul_pos two_pos h.1)

/-- The points near `x` on a small circle. -/
theorem nearPoint_mem_range_nearCircle_iff (h : IsClearDisc x K ε) (hs : |s| ≤ 8) (ht : |t| ≤ 6) :
    nearPoint x ε s ∈ range (nearCircle x ε t) ↔ |s - t| = 2 := by
  rw [h.range_nearCircle, h.nearPoint_mem_iff hs
    (sphere_subset_closedBall.trans (h.closedBall_subset (by linarith))), mem_sphere,
    dist_add_mul _ h.1, mul_left_inj' h.1.ne']

/-- The small circles miss the set `K`. -/
theorem disjoint_range_nearCircle (h : IsClearDisc x K ε) (ht : |t| ≤ 6) :
    Disjoint (range (nearCircle x ε t)) K := by
  rw [h.range_nearCircle]
  exact (h.disjoint_closedBall (t := t) (r := 2) (by linarith)).mono_left
    (image_mono sphere_subset_closedBall)

/-- The small circles are smoothly embedded. -/
theorem isSmoothEmbedding_nearCircle [RiemannSurface S] (h : IsClearDisc x K ε) (ht : |t| ≤ 6) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (nearCircle x ε t) :=
  isSmoothEmbedding_chartCircle (chart_mem_atlas ℂ x) (mul_pos two_pos h.1)
    (sphere_subset_closedBall.trans ((h.closedBall_subset (by linarith)).trans h.2.1))

/-- Two small circles whose centres have a distance between `0` and `4 ε` are transverse. -/
theorem im_velocity_nearCircle_ne_zero [RiemannSurface S] (h : IsClearDisc x K ε) (hs : |s| ≤ 6)
    (ht : |t| ≤ 6) (h1 : t ≠ s) (h2 : |t - s| < 4) {u v : Circle}
    (huv : nearCircle x ε s u = nearCircle x ε t v) :
    ((starRingEnd ℂ) (HeegaardFloer.velocity (nearCircle x ε s) u) *
      HeegaardFloer.velocity (nearCircle x ε t) v).im ≠ 0 := by
  have h0 := dist_add_mul (s := t) (t := s) (chartAt ℂ x x) h.1
  rw [dist_eq_norm] at h0
  refine im_velocity_chartCircle_ne_zero (chart_mem_atlas ℂ x) (mul_pos two_pos h.1)
    (mul_pos two_pos h.1)
    (sphere_subset_closedBall.trans ((h.closedBall_subset (by linarith)).trans h.2.1))
    (sphere_subset_closedBall.trans ((h.closedBall_subset (by linarith)).trans h.2.1)) ?_ ?_ huv
  · rw [h0, sub_self, abs_zero]
    exact (mul_pos (abs_pos.2 (sub_ne_zero.2 h1)) h.1).ne'
  · rw [h0, ← add_mul]
    exact (mul_lt_mul_of_pos_right (h2.trans_eq (by norm_num)) h.1).ne

section Family

variable [T2Space S] {d : ℕ} {γ : Fin d → Circle → S}

/-- A small circle added to a family of circles in `K`: its disc is a component of the
complement. -/
theorem component_of_mem (h : IsClearDisc x K ε) (hγ : (⋃ i, range (γ i)) ⊆ K) (ht : |t| ≤ 5)
    {p : S} (hp : p ∈ (chartAt ℂ x).symm '' ball (chartAt ℂ x x + (t * ε : ℝ)) (2 * ε)) :
    connectedComponentIn (⋃ i, range ((Fin.cons (nearCircle x ε t) γ :
      Fin (d + 1) → Circle → S) i))ᶜ p =
      (chartAt ℂ x).symm '' ball (chartAt ℂ x x + (t * ε : ℝ)) (2 * ε) :=
  have ht' : |t| + 3 ≤ 8 := by linarith
  connectedComponentIn_cons_of_mem (ρ := 3 * ε) (mul_pos two_pos h.1) (by linarith [h.1])
    (ball_subset_closedBall.trans ((h.closedBall_subset ht').trans h.2.1))
    ((h.disjoint_closedBall ht').mono (image_mono ball_subset_closedBall) hγ) hp

omit [T2Space S] in
/-- The points near `x` lie in the component of `x` in the complement of a family of circles in
`K`. -/
theorem nearPoint_mem_component (h : IsClearDisc x K ε) (hγ : (⋃ i, range (γ i)) ⊆ K)
    (hs : |s| ≤ 8) : nearPoint x ε s ∈ connectedComponentIn (⋃ i, range (γ i))ᶜ x := by
  have h0 : closedBall (chartAt ℂ x x + (0 * ε : ℝ)) (8 * ε) ⊆ (chartAt ℂ x).target :=
    (h.closedBall_subset (by simp)).trans h.2.1
  refine (((convex_closedBall _ _).isPreconnected.image _
    ((chartAt ℂ x).continuousOn_symm.mono h0)).subset_connectedComponentIn ?_
      (subset_compl_iff_disjoint_right.2 ((h.disjoint_closedBall (by simp)).mono_right hγ)))
    ((h.nearPoint_mem_closedBall_iff hs (by simp)).2 (by simpa using hs))
  have := (h.nearPoint_mem_closedBall_iff (s := 0) (t := 0) (r := 8) (by simp) (by simp)).2
    (by simp)
  rwa [nearPoint_zero] at this

/-- A small circle added to a family of circles in `K`: outside its disc the components of the
complement are the old ones without the disc. -/
theorem component_of_notMem [LocallyConnectedSpace S] (h : IsClearDisc x K ε)
    (hγ : (⋃ i, range (γ i)) ⊆ K) (hγc : IsClosed (⋃ i, range (γ i))) (ht : |t| ≤ 5) {p : S}
    (hpγ : p ∉ ⋃ i, range (γ i))
    (hp : p ∉ (chartAt ℂ x).symm '' closedBall (chartAt ℂ x x + (t * ε : ℝ)) (2 * ε)) :
    connectedComponentIn (⋃ i, range ((Fin.cons (nearCircle x ε t) γ :
      Fin (d + 1) → Circle → S) i))ᶜ p = connectedComponentIn (⋃ i, range (γ i))ᶜ p \
        (chartAt ℂ x).symm '' closedBall (chartAt ℂ x x + (t * ε : ℝ)) (2 * ε) :=
  have ht' : |t| + 3 ≤ 8 := by linarith
  connectedComponentIn_cons_of_notMem (ρ := 3 * ε) hγc (mul_pos two_pos h.1) (by linarith [h.1])
    (ball_subset_closedBall.trans ((h.closedBall_subset ht').trans h.2.1))
    ((h.disjoint_closedBall ht').mono (image_mono ball_subset_closedBall) hγ) hpγ hp

/-- Points of `K` that pick out the components of the complement of a family of circles in `K` do
so together with one more point in the disc of a small circle that is added to the family. -/
theorem existsUnique_mem_component [LocallyConnectedSpace S] (h : IsClearDisc x K ε)
    (hγ : (⋃ i, range (γ i)) ⊆ K) (hγc : IsClosed (⋃ i, range (γ i))) (ht : |t| ≤ 5) {k : ℕ}
    {w : Fin k → S} (hw : ∀ m, w m ∈ K) {w₀ : S}
    (hw₀ : w₀ ∈ (chartAt ℂ x).symm '' ball (chartAt ℂ x x + (t * ε : ℝ)) (2 * ε))
    (hu : ∀ p ∉ ⋃ i, range (γ i), ∃! m, w m ∈ connectedComponentIn (⋃ i, range (γ i))ᶜ p) {p : S}
    (hp : p ∉ ⋃ i, range ((Fin.cons (nearCircle x ε t) γ : Fin (d + 1) → Circle → S) i)) :
    ∃! m, (Fin.cons w₀ w : Fin (k + 1) → S) m ∈ connectedComponentIn (⋃ i, range
      ((Fin.cons (nearCircle x ε t) γ : Fin (d + 1) → Circle → S) i))ᶜ p :=
  have ht' : |t| + 3 ≤ 8 := by linarith
  existsUnique_mem_component_chartCircle (ρ := 3 * ε) hγc (mul_pos two_pos h.1) (by linarith [h.1])
    (ball_subset_closedBall.trans ((h.closedBall_subset ht').trans h.2.1))
    ((h.disjoint_closedBall ht').mono (image_mono ball_subset_closedBall) hγ) hw₀
    (fun m hm => disjoint_left.1 (h.disjoint_closedBall (by linarith)) hm (hw m)) hu hp

end Family

/-- Two circles of equal radius whose centres lie apart by `3 / 2` of it meet in two points. -/
theorem encard_sphere_inter_sphere (h : IsClearDisc x K ε) :
    (sphere (chartAt ℂ x x + (-3 * ε : ℝ)) (2 * ε) ∩
      sphere (chartAt ℂ x x + (0 * ε : ℝ)) (2 * ε)).encard = 2 := by
  set ζ := chartAt ℂ x x
  have hε := h.1
  have h7 : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt (by norm_num)
  have h7' : 0 < Real.sqrt 7 := Real.sqrt_pos.2 (by norm_num)
  have key : ∀ (t : ℝ) (ξ : ℂ), ξ ∈ sphere (ζ + (t * ε : ℝ)) (2 * ε) ↔
      ((ξ - ζ).re - t * ε) ^ 2 + (ξ - ζ).im ^ 2 = (2 * ε) ^ 2 := fun t ξ => by
    rw [mem_sphere_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.sub_im, Complex.add_im,
      Complex.ofReal_im]
    ring_nf
  have hset : sphere (ζ + (-3 * ε : ℝ)) (2 * ε) ∩ sphere (ζ + (0 * ε : ℝ)) (2 * ε) =
      {ζ + ⟨-3 / 2 * ε, Real.sqrt 7 / 2 * ε⟩, ζ + ⟨-3 / 2 * ε, -(Real.sqrt 7 / 2 * ε)⟩} := by
    ext ξ
    rw [mem_inter_iff, key, key, mem_insert_iff, mem_singleton_iff, ← sub_eq_iff_eq_add',
      ← sub_eq_iff_eq_add', Complex.ext_iff, Complex.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : (ξ - ζ).re = -3 / 2 * ε := by
        have : ε * (6 * (ξ - ζ).re + 9 * ε) = 0 := by linear_combination h1 - h2
        rcases mul_eq_zero.1 this with h0 | h0
        · exact absurd h0 hε.ne'
        · linarith
      have h4 : ((ξ - ζ).im - Real.sqrt 7 / 2 * ε) * ((ξ - ζ).im + Real.sqrt 7 / 2 * ε) = 0 := by
        rw [h3] at h2
        linear_combination h2 - ε ^ 2 / 4 * h7
      rcases mul_eq_zero.1 h4 with h0 | h0
      · exact Or.inl ⟨h3, by linarith⟩
      · exact Or.inr ⟨h3, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rw [h1, h2] <;> constructor <;>
        linear_combination ε ^ 2 / 4 * h7
  rw [hset]
  refine encard_pair fun h' => ?_
  have := congrArg Complex.im (add_left_cancel h')
  simp only at this
  nlinarith [mul_pos h7' hε]

end IsClearDisc

end Room

/-- A family of disjoint circles with one more circle that misses them. -/
theorem pairwise_disjoint_cons {S : Type*} {d : ℕ} {c : Circle → S} {γ : Fin d → Circle → S}
    (h : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (hc : Disjoint (range c) (⋃ i, range (γ i))) :
    Pairwise fun i j => Disjoint (range ((Fin.cons c γ : Fin (d + 1) → Circle → S) i))
      (range ((Fin.cons c γ : Fin (d + 1) → Circle → S) j)) := by
  have hc' := disjoint_iUnion_right.1 hc
  intro i j hij
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact absurd rfl hij
    | succ j => exact hc' j
  | succ i =>
    induction j using Fin.cases with
    | zero => exact (hc' i).symm
    | succ j => exact h fun h' => hij (congrArg Fin.succ h')

section Diagram

variable (D : PointedDiagram) (x : D.Surface) (ε : ℝ)

/-- The circles and the basepoints of a pointed diagram. -/
def marking : Set D.Surface :=
  (⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w

/-- The lower circles form a closed set. -/
theorem isClosed_lower : IsClosed (⋃ i, range (D.lower i)) :=
  isClosed_iUnion_of_finite fun i =>
    (isCompact_range (D.lower_isSmoothEmbedding i).contMDiff.continuous).isClosed

/-- The upper circles form a closed set. -/
theorem isClosed_upper : IsClosed (⋃ j, range (D.upper j)) :=
  isClosed_iUnion_of_finite fun j =>
    (isCompact_range (D.upper_isSmoothEmbedding j).contMDiff.continuous).isClosed

/-- The circles and the basepoints form a closed set. -/
theorem isClosed_marking : IsClosed (marking D) :=
  ((isClosed_lower D).union (isClosed_upper D)).union (finite_range D.w).isClosed

variable {D x ε}

/-- The pointed diagram `D` with a new basepoint and two new circles near the point `x`: a lower
circle about the point at distance `3 ε` to the left of `x` and an upper circle about `x`, both of
radius `2 ε`, and the basepoint in the middle between the two centres. -/
def addPair (h : IsClearDisc x (marking D) ε) : PointedDiagram where
  genus := D.genus
  k := D.k + 1
  d := D.d + 1
  d_add_one := by have := D.d_add_one; omega
  d_pos := D.d.succ_pos
  Surface := D.Surface
  isOfType := D.isOfType
  lower := Fin.cons (nearCircle x ε (-3)) D.lower
  upper := Fin.cons (nearCircle x ε 0) D.upper
  w := Fin.cons (nearPoint x ε (-3 / 2)) D.w
  lower_isSmoothEmbedding := Fin.cases (h.isSmoothEmbedding_nearCircle (by norm_num [abs_le]))
    D.lower_isSmoothEmbedding
  upper_isSmoothEmbedding := Fin.cases (h.isSmoothEmbedding_nearCircle (by norm_num [abs_le]))
    D.upper_isSmoothEmbedding
  lower_disjoint := pairwise_disjoint_cons D.lower_disjoint
    ((h.disjoint_range_nearCircle (by norm_num [abs_le])).mono_right fun _ hp => Or.inl (Or.inl hp))
  upper_disjoint := pairwise_disjoint_cons D.upper_disjoint
    ((h.disjoint_range_nearCircle (by norm_num [abs_le])).mono_right fun _ hp => Or.inl (Or.inr hp))
  transverse := by
    have hl := disjoint_left.1 (h.disjoint_range_nearCircle (t := -3) (by norm_num [abs_le]))
    have hu := disjoint_left.1 (h.disjoint_range_nearCircle (t := 0) (by norm_num [abs_le]))
    intro i j u v huv
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero =>
        exact h.im_velocity_nearCircle_ne_zero (by norm_num [abs_le]) (by norm_num [abs_le])
          (by norm_num) (by norm_num [abs_lt]) huv
      | succ j =>
        exact (hl (mem_range_self u) (Or.inl (Or.inr (mem_iUnion.2 ⟨j, v, huv.symm⟩)))).elim
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (hu (mem_range_self v) (Or.inl (Or.inl (mem_iUnion.2 ⟨i, u, huv⟩)))).elim
      | succ j => exact D.transverse i j u v huv
  w_injective := Fin.cons_injective_iff.2
    ⟨fun h' => h.nearPoint_notMem (s := -3 / 2) (by norm_num [abs_le]) (Or.inr h'), D.w_injective⟩
  w_notMem := by
    have key : ∀ m t, |t| ≤ 6 → D.w m ∉ range (nearCircle x ε t) := fun m t ht h' =>
      disjoint_left.1 (h.disjoint_range_nearCircle ht) h' (Or.inr (mem_range_self m))
    intro m hm
    rw [mem_union, mem_iUnion, mem_iUnion, Fin.exists_fin_succ, Fin.exists_fin_succ] at hm
    induction m using Fin.cases with
    | zero =>
      have h0 := h.nearPoint_notMem (s := -3 / 2) (by norm_num [abs_le])
      rcases hm with (hm | ⟨i, hm⟩) | (hm | ⟨j, hm⟩)
      · have := (h.nearPoint_mem_range_nearCircle_iff (by norm_num [abs_le])
          (by norm_num [abs_le])).1 hm
        norm_num [abs_eq] at this
      · exact h0 (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hm⟩)))
      · have := (h.nearPoint_mem_range_nearCircle_iff (by norm_num [abs_le])
          (by norm_num [abs_le])).1 hm
        norm_num [abs_eq] at this
      · exact h0 (Or.inl (Or.inr (mem_iUnion.2 ⟨j, hm⟩)))
    | succ m =>
      rcases hm with (hm | ⟨i, hm⟩) | (hm | ⟨j, hm⟩)
      · exact key m (-3) (by norm_num [abs_le]) hm
      · exact D.w_notMem m (Or.inl (mem_iUnion.2 ⟨i, hm⟩))
      · exact key m 0 (by norm_num [abs_le]) hm
      · exact D.w_notMem m (Or.inr (mem_iUnion.2 ⟨j, hm⟩))
  lower_component := fun p hp =>
    have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
    h.existsUnique_mem_component (fun _ hq => Or.inl (Or.inl hq)) (isClosed_lower D)
      (by norm_num [abs_le]) (fun m => Or.inr (mem_range_self m))
      ((h.nearPoint_mem_ball_iff (by norm_num [abs_le]) (by norm_num [abs_le])).2
        (by norm_num [abs_lt])) D.lower_component hp
  upper_component := fun p hp =>
    have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
    h.existsUnique_mem_component (fun _ hq => Or.inl (Or.inr hq)) (isClosed_upper D)
      (by norm_num [abs_le]) (fun m => Or.inr (mem_range_self m))
      ((h.nearPoint_mem_ball_iff (by norm_num [abs_le]) (by norm_num [abs_le])).2
        (by norm_num [abs_lt])) D.upper_component hp

end Diagram

section Pairs

variable {D : PointedDiagram} {z : Fin D.k → D.Surface} {i : Fin D.k} {ε : ℝ}

/-- The second basepoints `z` of a diagram together with the new one that a free stabilisation next
to `z i` adds: it lies in the new lower disc and outside the new upper one. -/
def addPoint (z : Fin D.k → D.Surface) (i : Fin D.k) (ε : ℝ) : Fin (D.k + 1) → D.Surface :=
  Fin.cons (nearPoint (z i) ε (-4)) z

/-- There is room about a second basepoint off the circles and the other basepoints. -/
theorem exists_isClearDisc_basepoint (hz : Function.Injective z) (hi : z i ∉ marking D) :
    ∃ ε, IsClearDisc (z i) (marking D ∪ z '' {i}ᶜ) ε := by
  refine exists_isClearDisc ((isClosed_marking D).union (toFinite _).isClosed) ?_
  rintro (h | ⟨j, hj, h⟩)
  · exact hi h
  · exact hj (hz h)

variable (h : IsClearDisc (z i) (marking D ∪ z '' {i}ᶜ) ε)

include h in
/-- An old second basepoint lies in a small closed disc only if it is `z i` and its distance from
the centre is small. -/
theorem notMem_closedBall {t : ℝ} (ht : |t| ≤ 6) (j : Fin D.k) (hj : j = i → 2 < |t|) :
    z j ∉ (chartAt ℂ (z i)).symm '' closedBall (chartAt ℂ (z i) (z i) + (t * ε : ℝ)) (2 * ε) := by
  by_cases hji : j = i
  · subst hji
    have := (h.nearPoint_mem_closedBall_iff (s := 0) (t := t) (r := 2) (by simp)
      (by linarith)).not.2 (by simpa using hj rfl)
    rwa [nearPoint_zero] at this
  · exact fun h' => disjoint_left.1 (h.disjoint_closedBall (by linarith)) h'
      (Or.inr (mem_image_of_mem z hji))

include h in
/-- The old second basepoints lie off the new circles. -/
theorem notMem_range_nearCircle {t : ℝ} (ht : |t| ≤ 6) (h2 : |t| ≠ 2) (j : Fin D.k) :
    z j ∉ range (nearCircle (z i) ε t) := by
  by_cases hji : j = i
  · subst hji
    have := (h.nearPoint_mem_range_nearCircle_iff (s := 0) (t := t) (by simp) ht).not.2
      (by simpa using h2)
    rwa [nearPoint_zero] at this
  · exact fun h' => disjoint_left.1 (h.disjoint_range_nearCircle ht) h'
      (Or.inr (mem_image_of_mem z hji))

/-- After a free stabilisation the two basepoints of every pair are distinct. -/
theorem addPoint_ne_w (hz : ∀ j, z j ≠ D.w j) (j : Fin (D.k + 1)) :
    addPoint z i ε j ≠ (addPair (h.mono subset_union_left)).w j := by
  induction j using Fin.cases with
  | zero =>
    exact fun h' => by
      have := h.nearPoint_inj (by norm_num [abs_le]) (by norm_num [abs_le]) h'
      norm_num at this
  | succ j => exact hz j

/-- After a free stabilisation the second basepoints lie off the circles. -/
theorem addPoint_notMem (hz : ∀ j, z j ∉ (⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j))
    (j : Fin (D.k + 1)) : addPoint z i ε j ∉
      (⋃ i, range ((addPair (h.mono subset_union_left)).lower i)) ∪
        ⋃ j, range ((addPair (h.mono subset_union_left)).upper j) := by
  intro hj
  replace hj := Or.imp (fun h' => Fin.exists_fin_succ (n := D.d).1 (mem_iUnion.1 h'))
    (fun h' => Fin.exists_fin_succ (n := D.d).1 (mem_iUnion.1 h')) hj
  induction j using Fin.cases with
  | zero =>
    have h0 := h.nearPoint_notMem (s := -4) (by norm_num [abs_le])
    rcases hj with (hj | ⟨a, hj⟩) | (hj | ⟨b, hj⟩)
    · have := (h.nearPoint_mem_range_nearCircle_iff (by norm_num [abs_le])
        (by norm_num [abs_le])).1 hj
      norm_num [abs_eq] at this
    · exact h0 (Or.inl (Or.inl (Or.inl (mem_iUnion.2 ⟨a, hj⟩))))
    · have := (h.nearPoint_mem_range_nearCircle_iff (by norm_num [abs_le])
        (by norm_num [abs_le])).1 hj
      norm_num [abs_eq] at this
    · exact h0 (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨b, hj⟩))))
  | succ j =>
    rcases hj with (hj | ⟨a, hj⟩) | (hj | ⟨b, hj⟩)
    · exact notMem_range_nearCircle h (by norm_num [abs_le]) (by norm_num [abs_eq]) j hj
    · exact hz j (Or.inl (mem_iUnion.2 ⟨a, hj⟩))
    · exact notMem_range_nearCircle h (by norm_num [abs_le]) (by norm_num [abs_eq]) j hj
    · exact hz j (Or.inr (mem_iUnion.2 ⟨b, hj⟩))

/-- After a free stabilisation the two basepoints of every pair lie in one component without the
lower circles. -/
theorem addPoint_mem_lower
    (hz : ∀ j, z j ∈ connectedComponentIn (⋃ i, range (D.lower i))ᶜ (D.w j)) (j : Fin (D.k + 1)) :
    addPoint z i ε j ∈ connectedComponentIn
      (⋃ i, range ((addPair (h.mono subset_union_left)).lower i))ᶜ
        ((addPair (h.mono subset_union_left)).w j) := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have h' := h.mono (K' := marking D) subset_union_left
  have hsub : (⋃ i, range (D.lower i)) ⊆ marking D := fun _ hq => Or.inl (Or.inl hq)
  induction j using Fin.cases with
  | zero =>
    refine (h'.component_of_mem hsub (by norm_num [abs_le])
      ((h.nearPoint_mem_ball_iff (by norm_num [abs_le]) (by norm_num [abs_le])).2
        (by norm_num [abs_lt]))).symm.subset ?_
    exact (h.nearPoint_mem_ball_iff (by norm_num [abs_le]) (by norm_num [abs_le])).2
      (by norm_num [abs_lt])
  | succ j =>
    refine (h'.component_of_notMem hsub (isClosed_lower D) (by norm_num [abs_le])
      (fun hm => D.w_notMem j (Or.inl hm)) (fun hm => disjoint_left.1
        (h'.disjoint_closedBall (by norm_num [abs_le])) hm (Or.inr (mem_range_self j)))).symm.subset
      ⟨hz j, notMem_closedBall h (by norm_num [abs_le]) j fun _ => by norm_num [lt_abs]⟩

/-- A free stabilisation next to `z i` inserts the new pair before the pair `i` in the cyclic order
that the upper circles define. -/
theorem addPoint_mem_upper {ν : Equiv.Perm (Fin D.k)}
    (hz : ∀ j, z (ν j) ∈ connectedComponentIn (⋃ j, range (D.upper j))ᶜ (D.w j))
    (j : Fin (D.k + 1)) :
    addPoint z i ε (Equiv.Perm.decomposeFin.symm (i.succ, ν) j) ∈ connectedComponentIn
      (⋃ i, range ((addPair (h.mono subset_union_left)).upper i))ᶜ
        ((addPair (h.mono subset_union_left)).w j) := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have h' := h.mono (K' := marking D) subset_union_left
  have hsub : (⋃ i, range (D.upper i)) ⊆ marking D := fun _ hq => Or.inl (Or.inr hq)
  induction j using Fin.cases with
  | zero =>
    rw [Equiv.Perm.decomposeFin_symm_apply_zero]
    refine (h'.component_of_mem hsub (by norm_num [abs_le])
      ((h.nearPoint_mem_ball_iff (by norm_num [abs_le]) (by norm_num [abs_le])).2
        (by norm_num [abs_lt]))).symm.subset ?_
    have := (h.nearPoint_mem_ball_iff (s := 0) (t := 0) (r := 2) (by simp) (by norm_num)).2
      (by norm_num)
    rwa [nearPoint_zero] at this
  | succ j =>
    refine (h'.component_of_notMem hsub (isClosed_upper D) (by norm_num [abs_le])
      (fun hm => D.w_notMem j (Or.inr hm)) (fun hm => disjoint_left.1
        (h'.disjoint_closedBall (by norm_num [abs_le])) hm (Or.inr (mem_range_self j)))).symm.subset
      ?_
    rw [Equiv.Perm.decomposeFin_symm_apply_succ]
    by_cases hj : ν j = i
    · rw [hj, Equiv.swap_apply_right]
      have h1 := hz j
      rw [hj] at h1
      refine ⟨?_, (h.nearPoint_mem_closedBall_iff (by norm_num [abs_le])
        (by norm_num [abs_le])).not.2 (by norm_num [lt_abs])⟩
      rw [connectedComponentIn_eq h1]
      exact h'.nearPoint_mem_component hsub (by norm_num [abs_le])
    · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) fun h' => hj (Fin.succ_injective _ h')]
      exact ⟨hz j, notMem_closedBall h (by norm_num [abs_le]) (ν j) fun h' => absurd h' hj⟩

end Pairs

end Published5
