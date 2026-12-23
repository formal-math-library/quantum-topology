/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Analysis/Convex/GaugeRescale.lean
  Copyright (c) 2023 Yury Kudryashov. Authors: Yury Kudryashov
-/
/-
The ideal triangle as a closed disc without three points of its boundary circle.
-/
import Canon.Surface.IdealTriangulation
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Geometry.Euclidean.Sphere.Basic

/-!
# The ideal triangle is a disc without three boundary points

* `Surface.exists_homeomorph_fixed_frontier`: a bounded convex set is stretched onto another one
  along the rays from a common inner point.
* `Surface.exists_homeomorph_idealTriangle_disc`: for any three points of the unit circle the
  ideal triangle is homeomorphic to the closed unit disc without them.
-/

open Set Topology Metric Module Pointwise

namespace Surface

/-- Two bounded convex sets with a common inner point are stretched onto each other along the
rays from this point; common points of their boundaries stay where they are. -/
theorem exists_homeomorph_fixed_frontier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s t : Set E} (hs : Convex ℝ s) (ht : Convex ℝ t) (hsb : Bornology.IsBounded s)
    (htb : Bornology.IsBounded t) {c : E} (hcs : c ∈ interior s) (hct : c ∈ interior t) :
    ∃ e : E ≃ₜ E, e '' interior s = interior t ∧ e '' closure s = closure t ∧
      ∀ x ∈ frontier s ∩ frontier t, e x = x := by
  have h0 {u : Set E} (hu : c ∈ interior u) : -c +ᵥ u ∈ 𝓝 (0 : E) := by
    simpa [← mem_interior_iff_mem_nhds, interior_vadd, mem_vadd_set_iff_neg_vadd_mem] using hu
  have hb {u : Set E} (hu : Bornology.IsBounded u) : Bornology.IsVonNBounded ℝ (-c +ᵥ u) :=
    NormedSpace.isVonNBounded_of_isBounded _ (hu.vadd _)
  let h : E ≃ₜ E := gaugeRescaleHomeomorph (-c +ᵥ s) (-c +ᵥ t) (hs.vadd _) (h0 hcs) (hb hsb)
    (ht.vadd _) (h0 hct) (hb htb)
  refine ⟨(Homeomorph.addLeft (-c)).trans (h.trans (Homeomorph.addLeft c)), ?_, ?_, ?_⟩
  · calc
      (fun a ↦ c + h (-c + a)) '' interior s = c +ᵥ h '' interior (-c +ᵥ s) := by
        simp_rw [interior_vadd, ← image_vadd, image_image, vadd_eq_add]
      _ = _ := by rw [image_gaugeRescaleHomeomorph_interior, interior_vadd, vadd_neg_vadd]
  · calc
      (fun a ↦ c + h (-c + a)) '' closure s = c +ᵥ h '' closure (-c +ᵥ s) := by
        simp_rw [closure_vadd, ← image_vadd, image_image, vadd_eq_add]
      _ = _ := by rw [image_gaugeRescaleHomeomorph_closure, closure_vadd, vadd_neg_vadd]
  · rintro x ⟨hx, hx'⟩
    have h1 {u : Set E} (hu : Convex ℝ u) (hc : c ∈ interior u) (hx : x ∈ frontier u) :
        gauge (-c +ᵥ u) (-c + x) = 1 := by
      rw [gauge_eq_one_iff_mem_frontier (hu.vadd _) (h0 hc), frontier, closure_vadd, interior_vadd,
        ← vadd_set_sdiff, ← vadd_eq_add, vadd_mem_vadd_set_iff]
      exact hx
    show c + gaugeRescale (-c +ᵥ s) (-c +ᵥ t) (-c + x) = x
    rw [gaugeRescale, h1 hs hcs hx, h1 ht hct hx', div_one, one_smul, add_neg_cancel_left]

/-- Three different points of the unit circle are the corners of a triangle: they are an affine
basis of the plane. -/
theorem exists_affineBasis_of_norm_eq_one {p : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hp : Function.Injective p) (h : ∀ i, ‖p i‖ = 1) :
    ∃ b : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)), ⇑b = p := by
  have hc : EuclideanGeometry.Cospherical (range p) :=
    ⟨0, 1, by rintro _ ⟨i, rfl⟩; rw [dist_zero_right, h]⟩
  have hi := hc.affineIndependent Subset.rfl hp
  exact ⟨⟨p, hi, hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)⟩, rfl⟩

/-- **An ideal triangle is a closed disc without three points of its boundary circle**, and any
three points of the circle can be taken.  The points of its three sides go to the circle, the
other points inside. -/
theorem exists_homeomorph_idealTriangle_disc {p : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hp : Function.Injective p) (h : ∀ i, ‖p i‖ = 1) :
    ∃ e : idealTriangle ≃ₜ {y : EuclideanSpace ℝ (Fin 2) | ‖y‖ ≤ 1 ∧ ∀ i, y ≠ p i},
      ∀ x, ‖(e x : EuclideanSpace ℝ (Fin 2))‖ = 1 ↔ ∃ k : Fin 3, (x : Fin 3 → ℝ) (k + 2) = 0 := by
  obtain ⟨b, rfl⟩ := exists_affineBasis_of_norm_eq_one hp h
  have hst : convexHull ℝ (range b) ⊆ closedBall 0 1 :=
    convexHull_min (by rintro _ ⟨i, rfl⟩; simp [h]) (convex_closedBall 0 1)
  have hc := b.centroid_mem_interior_convexHull
  obtain ⟨g, h1, h2, h3⟩ := exists_homeomorph_fixed_frontier (convex_convexHull ℝ (range b))
    (convex_closedBall 0 1) (isBounded_convexHull.2 (finite_range b).isBounded)
    isBounded_closedBall hc (interior_mono hst hc)
  have hcl : IsClosed (convexHull ℝ (range b)) := (finite_range b).isClosed_convexHull ℝ
  rw [hcl.closure_eq, isClosed_closedBall.closure_eq] at h2
  rw [isClosed_closedBall.frontier_eq, interior_closedBall _ one_ne_zero] at h3
  rw [interior_closedBall _ one_ne_zero, b.interior_convexHull] at h1
  have hg (i) : g (b i) = b i := by
    refine h3 _ ⟨⟨subset_closure (subset_convexHull ℝ _ ⟨i, rfl⟩), fun hi => ?_⟩, ?_⟩
    · rw [b.interior_convexHull] at hi
      exact (hi (i + 1)).ne' (b.coord_apply_ne (by fin_cases i <;> decide))
    · simp [h]
  have hle (x) : ‖g x‖ ≤ 1 ↔ ∀ i, 0 ≤ b.coord i x := by
    rw [← mem_closedBall_zero_iff, ← h2, g.injective.mem_set_image, b.convexHull_eq_nonneg_coord]
    rfl
  have hlt (x) : ‖g x‖ < 1 ↔ ∀ i, 0 < b.coord i x := by
    rw [← mem_ball_zero_iff, ← h1, g.injective.mem_set_image]
    rfl
  have hs (x : idealTriangle) (i) : b.coord i (∑ j, x.1 j • b j) = x.1 i := by
    rw [← Finset.univ.affineCombination_eq_linear_combination _ _ x.2.1.2]
    exact b.coord_apply_combination_of_mem (Finset.mem_univ i) x.2.1.2
  have hv (x : idealTriangle) (i) : g (∑ j, x.1 j • b j) ≠ b i := fun hi => x.2.2 i <| by
    rw [← hs, g.injective (hi.trans (hg i).symm), b.coord_apply_eq]
  have hw (y : EuclideanSpace ℝ (Fin 2)) (hy : ‖y‖ ≤ 1) (i) (hi : b.coord i (g.symm y) = 1) :
      y = b i := by
    have h0 := (hle (g.symm y)).1 (by rwa [g.apply_symm_apply])
    have h4 := b.sum_coord_apply_eq_one (g.symm y)
    rw [← hg i, ← g.symm_apply_eq]
    refine b.ext_elem fun j => ?_
    by_cases hj : j = i
    · rw [hj, hi, b.coord_apply_eq]
    · rw [b.coord_apply_ne hj]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi, add_eq_left,
        Finset.sum_eq_zero_iff_of_nonneg fun j _ => h0 j] at h4
      exact h4 j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
  refine ⟨{
    toFun x := ⟨g (∑ j, x.1 j • b j), (hle _).2 fun i => (hs x i).symm ▸ x.2.1.1 i, hv x⟩
    invFun y := ⟨fun i => b.coord i (g.symm y.1),
      ⟨(hle _).1 ((congrArg norm (g.apply_symm_apply y.1)).trans_le y.2.1),
        b.sum_coord_apply_eq_one _⟩, fun i hi => y.2.2 i (hw y.1 y.2.1 i hi)⟩
    left_inv x := Subtype.ext (funext fun i => (congrArg _ (g.symm_apply_apply _)).trans (hs x i))
    right_inv y := Subtype.ext <|
      (congrArg g (b.linear_combination_coord_eq_self _)).trans (g.apply_symm_apply _)
    continuous_toFun := (g.continuous.comp (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)).subtype_mk _
    continuous_invFun := (continuous_pi fun i => (continuous_barycentric_coord b i).comp
      (g.symm.continuous.comp continuous_subtype_val)).subtype_mk _ }, fun x => ?_⟩
  change ‖g (∑ j, x.1 j • b j)‖ = 1 ↔ _
  rw [eq_iff_le_not_lt, hle, hlt]
  simp only [hs, not_forall, not_lt]
  constructor
  · rintro ⟨-, i, hi⟩
    refine ⟨i + 1, ?_⟩
    rw [add_assoc, show (1 + 2 : Fin 3) = 0 from rfl, add_zero]
    exact hi.antisymm (x.2.1.1 i)
  · rintro ⟨k, hk⟩
    exact ⟨x.2.1.1, k + 2, hk.le⟩

end Surface
