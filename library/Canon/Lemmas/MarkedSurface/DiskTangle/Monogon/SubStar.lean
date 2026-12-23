/-
A closed part of a star in a chart is the star of some of the directions.
-/
import Canon.Lemmas.MarkedSurface.StateSum.TransverseParts

/-!
# A closed part of a star in a chart

Let `X` and `Y` be closed sets whose union is the star of the unit directions `D` in a chart `e`
at `p`, the image of the chart being the open unit disc or the open unit half disc, and let `X`
and `Y` meet at most in `p` in the domain of the chart.  Then `X` is, off `p`, the star of some
of the directions of `D` in the same chart: the open radius of a direction of `D` lies in the
image of the chart, its preimage is connected, lies in `X ∪ Y` and misses `X ∩ Y`, so it lies
in `X` or in `Y`.

The argument is written once for charts with values in a space `T` with an injective map `c`
to the plane, the plane itself or the closed upper half-plane.

* `MarkedSurface.exists_subset_star_of_union_of`: the statement for charts with values in `T`.
* `MarkedSurface.exists_subset_star_of_union`: planar charts.
* `MarkedSurface.exists_subset_star_of_union_halfPlane`: half-planar charts.
-/

open Set Metric Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- **A closed part of a star, for charts with values in `T`.**  Let `e` be a chart of `S` at
`p` with values in a space `T` that maps injectively to the plane by `c`, sending `p` to the
origin, whose image consists of the points that `c` sends into the open unit disc, and let `ℓ`
be a continuous map from the plane to `T` that lifts the points of the rays of the unit
directions `D`.  If the union of the closed sets `X`, `Y`, which meet at most in `p` in the
domain of the chart, is the star of `D` in the chart, then `X` is, off `p`, the star of some of
the directions of `D`. -/
theorem exists_subset_star_of_union_of {T : Type*} [TopologicalSpace T] {c : T → ℂ}
    (hc : Function.Injective c) {ℓ : ℂ → T} (hℓ : Continuous ℓ) (e : OpenPartialHomeomorph S T)
    {p : S} {X Y : Set S} {D : Finset ℂ} (hp : p ∈ e.source) (hp0 : c (e p) = 0)
    (het : ∀ z, z ∈ e.target ↔ ‖c z‖ < 1) (hD : ∀ u ∈ D, ‖u‖ = 1)
    (hℓc : ∀ u ∈ D, ∀ t : ℝ, 0 < t → c (ℓ (t * u)) = t * u) (hX : IsClosed X) (hY : IsClosed Y)
    (hXY : X ∩ Y ∩ e.source ⊆ {p}) (hstar : ∀ x ∈ e.source, (x ∈ X ∪ Y ↔ c (e x) ∈ star D)) :
    ∃ D₁ ⊆ D, ∀ x ∈ e.source, x ≠ p → (x ∈ X ↔ c (e x) ∈ star D₁) := by
  classical
  have hnorm : ∀ u ∈ D, ∀ t : ℝ, 0 ≤ t → ‖(t : ℂ) * u‖ = t := fun u hu t ht => by
    rw [norm_mul, hD u hu, mul_one, Complex.norm_real, Real.norm_of_nonneg ht]
  -- the open radius of the direction `u`, seen in `S`
  obtain ⟨A, hA⟩ : ∃ A : ℂ → Set S, A = fun u => (fun t : ℝ => e.symm (ℓ (t * u))) '' Ioo 0 1 :=
    ⟨_, rfl⟩
  have hmem : ∀ u ∈ D, ∀ t ∈ Ioo (0 : ℝ) 1, ℓ (t * u) ∈ e.target := fun u hu t ht => by
    rw [het, hℓc u hu t ht.1, hnorm u hu t ht.1.le]
    exact ht.2
  have hApre : ∀ u ∈ D, IsPreconnected (A u) := fun u hu => by
    rw [hA]
    exact isPreconnected_Ioo.image _
      (e.continuousOn_symm.comp (hℓ.comp (by fun_prop)).continuousOn (hmem u hu))
  -- a point of the source other than `p` that the chart sends to the ray of `u` lies on the
  -- open radius
  have hkey : ∀ x ∈ e.source, x ≠ p → ∀ u ∈ D, ∀ t : ℝ, 0 ≤ t → c (e x) = t * u → x ∈ A u := by
    intro x hx hxp u hu t ht hxt
    have ht0 : 0 < t := by
      rcases ht.eq_or_lt with rfl | h
      · rw [Complex.ofReal_zero, zero_mul, ← hp0] at hxt
        exact absurd (e.injOn hx hp (hc hxt)) hxp
      · exact h
    have ht1 : t < 1 := by
      have h := (het (e x)).1 (e.map_source hx)
      rwa [hxt, hnorm u hu t ht] at h
    have hℓx : ℓ (t * u) = e x := hc (by rw [hℓc u hu t ht0, hxt])
    rw [hA]
    refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
    show e.symm (ℓ (t * u)) = x
    rw [hℓx, e.left_inv hx]
  have hAsub : ∀ u ∈ D, A u ⊆ X ∪ Y ∧ A u ∩ (X ∩ Y) = ∅ := by
    intro u hu
    have hAu : ∀ y ∈ A u, ∃ t ∈ Ioo (0 : ℝ) 1, y ∈ e.source ∧ c (e y) = t * u := by
      rw [hA]
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨t, ht, e.map_target (hmem u hu t ht), by
        rw [e.right_inv (hmem u hu t ht), hℓc u hu t ht.1]⟩
    refine ⟨fun y hy => ?_, eq_empty_of_forall_notMem fun y hy => ?_⟩
    · obtain ⟨t, ht, hys, hyt⟩ := hAu y hy
      exact (hstar y hys).2 ⟨u, hu, t, ht.1.le, hyt⟩
    · obtain ⟨t, ht, hys, hyt⟩ := hAu y hy.1
      have hyp : y = p := hXY ⟨hy.2, hys⟩
      have h0 : ‖(t : ℂ) * u‖ = 0 := by rw [← hyt, hyp, hp0, norm_zero]
      rw [hnorm u hu t ht.1.le] at h0
      exact ht.1.ne' h0
  have hAor : ∀ u ∈ D, A u ⊆ X ∨ A u ⊆ Y := fun u hu =>
    isPreconnected_iff_subset_of_disjoint_closed.1 (hApre u hu) X Y hX hY (hAsub u hu).1
      (hAsub u hu).2
  refine ⟨D.filter fun u => A u ⊆ X, Finset.filter_subset _ _, fun x hx hxp => ⟨fun hxX => ?_, ?_⟩⟩
  · obtain ⟨u, hu, t, ht, hxt⟩ := (hstar x hx).1 (Or.inl hxX)
    have hxA := hkey x hx hxp u hu t ht hxt
    refine ⟨u, Finset.mem_filter.2 ⟨hu, ?_⟩, t, ht, hxt⟩
    rcases hAor u hu with h | h
    · exact h
    · exact absurd (hXY ⟨⟨hxX, h hxA⟩, hx⟩) hxp
  · rintro ⟨u, hu, t, ht, hxt⟩
    obtain ⟨hu, huX⟩ := Finset.mem_filter.1 hu
    exact huX (hkey x hx hxp u hu t ht hxt)

/-- **A closed part of a star in a planar chart.**  If the union of two closed sets `X`, `Y`,
which in the domain of the chart `e` meet at most in `p`, is a star in `e`, whose image is the
open unit disc, then `X` is, off `p`, the star of some of the directions. -/
theorem exists_subset_star_of_union (e : OpenPartialHomeomorph S ℂ) {p : S} {X Y : Set S}
    {D : Finset ℂ} (hp : p ∈ e.source) (hp0 : e p = 0) (het : e.target = ball 0 1)
    (hD : ∀ u ∈ D, ‖u‖ = 1) (hX : IsClosed X) (hY : IsClosed Y)
    (hXY : X ∩ Y ∩ e.source ⊆ {p}) (hstar : ∀ x ∈ e.source, (x ∈ X ∪ Y ↔ e x ∈ star D)) :
    ∃ D₁ ⊆ D, ∀ x ∈ e.source, x ≠ p → (x ∈ X ↔ e x ∈ star D₁) :=
  exists_subset_star_of_union_of (c := id) Function.injective_id (ℓ := id) continuous_id e hp hp0
    (fun z => by rw [het, mem_ball_zero_iff]; rfl) hD (fun _ _ _ _ => rfl) hX hY hXY hstar

/-- **A closed part of a star in a half-planar chart.**  If the union of two closed sets `X`,
`Y`, which in the domain of the half-planar chart `e` meet at most in `p`, is a star with
directions of the open upper half-plane in `e`, whose image is the open unit half disc, then
`X` is, off `p`, the star of some of the directions. -/
theorem exists_subset_star_of_union_halfPlane (e : OpenPartialHomeomorph S halfPlane) {p : S}
    {X Y : Set S} {D : Finset ℂ} (hp : p ∈ e.source) (hp0 : (e p : ℂ) = 0)
    (het : e.target = {z : halfPlane | ‖(z : ℂ)‖ < 1}) (hD : ∀ u ∈ D, ‖u‖ = 1)
    (hD' : ∀ u ∈ D, 0 < u.im) (hX : IsClosed X) (hY : IsClosed Y)
    (hXY : X ∩ Y ∩ e.source ⊆ {p})
    (hstar : ∀ x ∈ e.source, (x ∈ X ∪ Y ↔ (e x : ℂ) ∈ star D)) :
    ∃ D₁ ⊆ D, ∀ x ∈ e.source, x ≠ p → (x ∈ X ↔ (e x : ℂ) ∈ star D₁) :=
  exists_subset_star_of_union_of (c := fun z : halfPlane => (z : ℂ)) Subtype.val_injective
    continuous_halfPlaneFold e hp hp0 (fun z => by rw [het]; rfl) hD
    (fun u hu t ht => coe_halfPlaneFold (by
      rw [Complex.im_ofReal_mul]
      exact mul_nonneg ht.le (hD' u hu).le))
    hX hY hXY hstar

end MarkedSurface
