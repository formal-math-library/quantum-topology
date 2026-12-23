/-
A circle that bounds two different discs of a surface lies on a sphere.
-/
import Canon.Lemmas.MarkedSurface.StateSum.GlueDiscs
import Canon.Lemmas.MarkedSurface.StateSum.DiscPair
import Canon.Lemmas.MarkedSurface.DiskTangle.Arcs

/-!
# A circle that bounds two different discs lies on a sphere

Let two closed discs of a Hausdorff space have the same boundary circle and open interiors, and
let them meet only along the circle.  If the circle is a line in a chart at each of its points,
the two discs lie on different sides of it in the chart, so that their union is open; the union
is also closed and connected, hence a connected component of the space, and it is a sphere, two
discs glued along their boundary circles.

On a marked surface the interiors of discs are open and two different discs with the same
boundary circle meet only along it.  So a circle that bounds a disc without marked points and a
disc with exactly one marked point lies on a component of the surface that is a sphere with
exactly one marked point: the surface on which the relations (U) and (P) of the skein algebra
clash.

## Main results

* `MarkedSurface.IsDisk.union_mem_nhds_of_inter_eq`: the union of two discs that meet only
  along their common boundary circle is a neighbourhood of each point of the circle at which the
  circle is a line in a chart.
* `MarkedSurface.IsDisk.exists_sphere_of_inter_marked`: the sphere with one marked point.
-/

open Set Metric Topology

open scoped Manifold ContDiff

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- A closed disc is preconnected. -/
theorem IsDisk.isPreconnected_disc {B C : Set S} (hD : IsDisk B C) : IsPreconnected B := by
  refine (isPreconnected_isDisk_diff hD).subset_closure sdiff_subset fun x hx => ?_
  by_cases hxC : x ∈ C
  · exact hD.circle_subset_closure_diff hxC
  · exact subset_closure ⟨hx, hxC⟩

variable [T2Space S]

/-- The union of two closed discs with the same boundary circle and open interiors that meet
only along the circle is a neighbourhood of each point of the circle at which the circle is a
line in a chart: near the point each disc is a closed half-plane of the chart, and the two
half-planes are different. -/
theorem IsDisk.union_mem_nhds_of_inter_eq {B₁ B₂ C : Set S} (h₁ : IsDisk B₁ C)
    (h₂ : IsDisk B₂ C) (ho₁ : IsOpen (B₁ \ C)) (ho₂ : IsOpen (B₂ \ C)) (h : B₁ ∩ B₂ = C) {c : S}
    (hc : PlanarAt C c {z | z.im = 0}) : B₁ ∪ B₂ ∈ 𝓝 c := by
  obtain ⟨e₀, hc₀, he₀, hCe₀⟩ := hc
  -- a chart in which the circle is the imaginary axis
  obtain ⟨e, hce, hec, hCe⟩ := exists_chart_of_forall e₀ hc₀ isOpen_univ (mem_univ _)
    (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero) (K := C) (A := {z : ℂ | z.re = 0})
    fun x hx _ => ((image_inter_source_eq_iff e₀).1 hCe₀ x hx).trans (by
      change (e₀ x).im = 0 ↔ (Complex.I * e₀ x).re = 0
      rw [Complex.I_mul_re, neg_eq_zero])
  have he0 : e c = 0 := by
    rw [hec, he₀]
    exact mul_zero _
  obtain ⟨r₁, hr₁, s₁, hs₁, -, hB₁⟩ := h₁.exists_side ho₁ e hce he0 hCe
  obtain ⟨r₂, hr₂, s₂, hs₂, hr₂t, hB₂⟩ := h₂.exists_side ho₂ e hce he0 hCe
  have hCe' := (image_inter_source_eq_iff e).1 hCe
  have hopen : IsOpen (e.source ∩ e ⁻¹' ball (0 : ℂ) (min r₁ r₂)) :=
    e.isOpen_inter_preimage isOpen_ball
  have hcN : c ∈ e.source ∩ e ⁻¹' ball (0 : ℂ) (min r₁ r₂) :=
    ⟨hce, by rw [mem_preimage, he0]; exact mem_ball_self (lt_min hr₁ hr₂)⟩
  refine Filter.mem_of_superset (hopen.mem_nhds hcN) ?_
  rintro x ⟨hx, hxr⟩
  have hx₁ : e x ∈ ball (0 : ℂ) r₁ := ball_subset_ball (min_le_left _ _) hxr
  have hx₂ : e x ∈ ball (0 : ℂ) r₂ := ball_subset_ball (min_le_right _ _) hxr
  -- the two discs are on different sides
  have hs : s₁ ≠ s₂ := by
    rintro rfl
    have hs1 : s₁ * s₁ = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
    have hr : 0 < min r₁ r₂ / 2 := half_pos (lt_min hr₁ hr₂)
    have hnorm : ‖((s₁ * (min r₁ r₂ / 2) : ℝ) : ℂ)‖ = min r₁ r₂ / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hr]
      rcases hs₁ with rfl | rfl <;> norm_num
    have hw₁ : ((s₁ * (min r₁ r₂ / 2) : ℝ) : ℂ) ∈ ball (0 : ℂ) r₁ := by
      rw [mem_ball_zero_iff, hnorm]
      exact lt_of_lt_of_le (half_lt_self (lt_min hr₁ hr₂)) (min_le_left _ _)
    have hw₂ : ((s₁ * (min r₁ r₂ / 2) : ℝ) : ℂ) ∈ ball (0 : ℂ) r₂ := by
      rw [mem_ball_zero_iff, hnorm]
      exact lt_of_lt_of_le (half_lt_self (lt_min hr₁ hr₂)) (min_le_right _ _)
    have hwt := hr₂t hw₂
    have hre : 0 ≤ s₁ * (e (e.symm ((s₁ * (min r₁ r₂ / 2) : ℝ) : ℂ))).re := by
      rw [e.right_inv hwt, Complex.ofReal_re, ← mul_assoc, hs1, one_mul]
      exact hr.le
    have hmem : e.symm ((s₁ * (min r₁ r₂ / 2) : ℝ) : ℂ) ∈ C := by
      rw [← h]
      exact ⟨(hB₁ _ (e.map_target hwt) (by rwa [e.right_inv hwt])).2 hre,
        (hB₂ _ (e.map_target hwt) (by rwa [e.right_inv hwt])).2 hre⟩
    have h0 := (hCe' _ (e.map_target hwt)).1 hmem
    rw [mem_ofPred_eq, e.right_inv hwt, Complex.ofReal_re] at h0
    rcases hs₁ with rfl | rfl <;> linarith
  have hneg : s₂ = -s₁ := by
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
      first | exact (hs rfl).elim | norm_num
  rcases le_total 0 (s₁ * (e x).re) with hle | hle
  · exact Or.inl ((hB₁ x hx hx₁).2 hle)
  · refine Or.inr ((hB₂ x hx hx₂).2 ?_)
    rw [hneg, neg_mul]
    exact neg_nonneg.2 hle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [SecondCountableTopology S] [ChartedSpace H S] [IsManifold I ∞ S]
  {M : Set S}

/-- On a marked surface, a circle that is a line in a chart at each of its points and bounds a
disc without marked points and also a disc with exactly one marked point lies on a component of
the surface that is a sphere with exactly one marked point. -/
theorem IsDisk.exists_sphere_of_inter_marked (hSM : IsMarkedSurface I S M) {B₁ B₂ C : Set S}
    {p : S} (h₁ : IsDisk B₁ C) (h₂ : IsDisk B₂ C)
    (hC : ∀ x ∈ C, PlanarAt C x {z | z.im = 0}) (hM₁ : B₁ ∩ M = ∅) (hM₂ : B₂ ∩ M = {p}) :
    ∃ x : S, Nonempty (connectedComponent x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      (connectedComponent x ∩ M).ncard = 1 := by
  have ho₁ : IsOpen (B₁ \ C) := h₁.isOpen_diff_of_isMarkedSurface hSM
  have ho₂ : IsOpen (B₂ \ C) := h₂.isOpen_diff_of_isMarkedSurface hSM
  have hne : B₁ ≠ B₂ := by
    rintro rfl
    rw [hM₁] at hM₂
    exact singleton_ne_empty p hM₂.symm
  have hinter : B₁ ∩ B₂ = C := h₁.inter_eq_circle_of_ne hSM h₂ hne
  -- the union of the two discs is open, closed and connected
  have hopen : IsOpen (B₁ ∪ B₂) := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    by_cases hxC : x ∈ C
    · exact h₁.union_mem_nhds_of_inter_eq h₂ ho₁ ho₂ hinter (hC x hxC)
    · rcases hx with hx | hx
      · exact Filter.mem_of_superset (ho₁.mem_nhds ⟨hx, hxC⟩)
          (sdiff_subset.trans subset_union_left)
      · exact Filter.mem_of_superset (ho₂.mem_nhds ⟨hx, hxC⟩)
          (sdiff_subset.trans subset_union_right)
  have hclosed : IsClosed (B₁ ∪ B₂) := h₁.isClosed_disc.union h₂.isClosed_disc
  obtain ⟨c, hcC⟩ := SkeinAlgebra.nonempty_of_isDisk h₁
  have hc₁ : c ∈ B₁ := (hinter ▸ hcC : c ∈ B₁ ∩ B₂).1
  have hc₂ : c ∈ B₂ := (hinter ▸ hcC : c ∈ B₁ ∩ B₂).2
  have hcomp : connectedComponent c = B₁ ∪ B₂ :=
    Subset.antisymm (IsClopen.connectedComponent_subset ⟨hclosed, hopen⟩ (Or.inl hc₁))
      ((IsPreconnected.union c hc₁ hc₂ h₁.isPreconnected_disc
        h₂.isPreconnected_disc).subset_connectedComponent (Or.inl hc₁))
  refine ⟨c, ?_, ?_⟩
  · rw [hcomp]
    exact h₁.nonempty_homeomorph_union_sphere h₂ hinter
  · rw [hcomp, union_inter_distrib_right, hM₁, hM₂, empty_union, ncard_singleton]

end MarkedSurface
