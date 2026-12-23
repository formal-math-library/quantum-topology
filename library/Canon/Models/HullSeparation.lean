import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Real.Basic

namespace HullSeparation

open scoped Classical

/-- A point of the hull of `s` on which a linear form, nonnegative on `s`, vanishes lies in the hull
of the points of `s` where the form vanishes.
No source quoted: support lemma.
-/
theorem mem_convexHull_filter {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Finset E}
    (f : E →ₗ[ℝ] ℝ) (hs : ∀ v ∈ s, 0 ≤ f v) {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) (hfx : f x = 0) :
    x ∈ convexHull ℝ ((s.filter fun v => f v = 0 : Finset E) : Set E) := by
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.1 hx
  have hsum : ∑ y ∈ s, w y * f y = 0 := by
    rw [map_sum] at hfx
    simpa [map_smul, smul_eq_mul] using hfx
  have hz : ∀ y ∈ s, w y * f y = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun y hy => mul_nonneg (hw0 y hy) (hs y hy)).1 hsum
  have hw : ∀ y ∈ s, w y ≠ 0 → f y = 0 := fun y hy hwy =>
    (mul_eq_zero.1 (hz y hy)).resolve_left hwy
  refine Finset.mem_convexHull'.2 ⟨w, fun y hy => hw0 y (Finset.mem_filter.1 hy).1, ?_, ?_⟩
  · rw [Finset.sum_filter_of_ne (fun y hy h => hw y hy h)]
    exact hw1
  · rw [Finset.sum_filter_of_ne (fun y hy h => hw y hy (fun h0 => h (by rw [h0, zero_smul])))]

/-- Two finite sets `s, t` on either side of a linear form (nonnegative on `s`, nonpositive on
`t`), whose vertices on the zero set of the form all lie in one affinely independent set, meet
in the hull of their common vertices.
No source quoted: support lemma.
-/
theorem inter_subset_of_sep {E : Type*} [AddCommGroup E] [Module ℝ E] {A s t : Finset E}
    (hA : AffineIndependent ℝ ((↑) : A → E)) (f : E →ₗ[ℝ] ℝ) (hs : ∀ v ∈ s, 0 ≤ f v)
    (ht : ∀ v ∈ t, f v ≤ 0) (hsA : ∀ v ∈ s, f v = 0 → v ∈ A) (htA : ∀ v ∈ t, f v = 0 → v ∈ A) :
    convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆ convexHull ℝ (s ∩ t : Set E) := by
  rintro x ⟨hxs, hxt⟩
  have h1 : 0 ≤ f x := convexHull_min hs
    (convex_halfSpace_ge f.isLinear (0 : ℝ)) hxs
  have h2 : f x ≤ 0 := convexHull_min ht
    (convex_halfSpace_le f.isLinear (0 : ℝ)) hxt
  have hfx : f x = 0 := le_antisymm h2 h1
  have hs' := mem_convexHull_filter f hs hxs hfx
  have ht' := mem_convexHull_filter (-f) (fun v hv => by simpa using ht v hv) hxt (by simp [hfx])
  have hsub1 : s.filter (fun v => f v = 0) ⊆ A := fun v hv =>
    hsA v (Finset.mem_filter.1 hv).1 (Finset.mem_filter.1 hv).2
  have hsub2 : t.filter (fun v => (-f) v = 0) ⊆ A := fun v hv =>
    htA v (Finset.mem_filter.1 hv).1 (by simpa using (Finset.mem_filter.1 hv).2)
  have hx2 : x ∈ convexHull ℝ ((s.filter fun v => f v = 0 : Finset E) : Set E) ∩
      convexHull ℝ ((t.filter fun v => (-f) v = 0 : Finset E) : Set E) := ⟨hs', ht'⟩
  rw [← hA.convexHull_inter hsub1 hsub2] at hx2
  refine convexHull_mono ?_ hx2
  rintro v ⟨hv1, hv2⟩
  exact ⟨(Finset.mem_filter.1 hv1).1, (Finset.mem_filter.1 hv2).1⟩

end HullSeparation
