/-
Affine subspaces of codimension two or more do not disconnect a convex set with interior points.
-/
import Canon.Lemmas.PL.AffineGerm
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Complements of finitely many affine subspaces of codimension two

From a point `p` of a finite-dimensional real normed space, an affine subspace `a` of codimension
at least two is seen in a proper subspace of directions.  Hence two points `p` and `q` of a convex
set with interior points can be joined to a third point `r`, in general position, by segments that
meet finitely many such subspaces at most in `p` and `q`.

## Main results

* `PL.isPreconnected_diff_of_affineSubspace`: a convex set with interior points stays preconnected
  without a set that is covered by finitely many affine subspaces of codimension at least two.
-/

open Set Module

namespace PL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Finitely many affine subspaces of codimension two or more do not disconnect a convex set with
interior points**, nor does any set `S` that they cover there. -/
theorem isPreconnected_diff_of_affineSubspace {C S : Set E} (hC : Convex ℝ C)
    (hCi : (interior C).Nonempty) {𝒜 : Set (AffineSubspace ℝ E)} (h𝒜 : 𝒜.Finite)
    (hdim : ∀ a ∈ 𝒜, finrank ℝ a.direction + 1 < finrank ℝ E)
    (hS : S ∩ C ⊆ ⋃ a ∈ 𝒜, (a : Set E)) : IsPreconnected (C \ S) := by
  refine isPreconnected_of_forall_pair fun p hp q hq => ?_
  -- the directions in which a subspace is seen from a point
  set D : E → AffineSubspace ℝ E → Submodule ℝ E := fun c a => vectorSpan ℝ (insert c (a : Set E))
  have hD : ∀ c, ∀ a ∈ 𝒜, D c a ≠ ⊤ := fun c a ha h => by
    have h1 : finrank ℝ (D c a) ≤ _ := finrank_vectorSpan_insert_le a c
    have h2 : finrank ℝ (D c a) = finrank ℝ E := by rw [h, finrank_top]
    have h3 := hdim a ha
    omega
  have hdense : ∀ c, IsOpen (⋂ a ∈ 𝒜, {r : E | D c a ≠ ⊤ → r - c ∉ D c a}) ∧
      Dense (⋂ a ∈ 𝒜, {r : E | D c a ≠ ⊤ → r - c ∉ D c a}) := fun c =>
    ⟨h𝒜.isOpen_biInter fun a _ => (isOpen_and_dense_setOf_sub_notMem c (D c a)).1,
      dense_biInter_of_isOpen (fun a _ => (isOpen_and_dense_setOf_sub_notMem c (D c a)).1)
        h𝒜.countable fun a _ => (isOpen_and_dense_setOf_sub_notMem c (D c a)).2⟩
  obtain ⟨r, hr, hrp, hrq⟩ := ((hdense p).2.inter_of_isOpen_left (hdense q).2
    (hdense p).1).inter_open_nonempty _ isOpen_interior hCi
  replace hr := interior_subset hr
  have key : ∀ c ∈ C \ S, r ∈ ⋂ a ∈ 𝒜, {r : E | D c a ≠ ⊤ → r - c ∉ D c a} →
      segment ℝ c r ⊆ C \ S := by
    intro c hc hrc y hy
    refine ⟨hC.segment_subset hc.1 hr hy, fun hyS => ?_⟩
    obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 (hS ⟨hyS, hC.segment_subset hc.1 hr hy⟩)
    rw [segment_eq_image'] at hy
    obtain ⟨t, -, rfl⟩ := hy
    rcases eq_or_ne t 0 with rfl | ht
    · exact hc.2 (by simpa using hyS)
    · refine mem_iInter₂.1 hrc a ha (hD c a ha) ?_
      have h := vsub_mem_vectorSpan ℝ (mem_insert_of_mem c hya) (mem_insert c (a : Set E))
      rw [vsub_eq_sub, add_sub_cancel_left] at h
      exact ((D c a).smul_mem_iff ht).1 h
  exact ⟨segment ℝ p r ∪ segment ℝ q r, union_subset (key p hp hrp) (key q hq hrq),
    Or.inl (left_mem_segment ℝ p r), Or.inr (left_mem_segment ℝ q r),
    (convex_segment p r).isPreconnected.union r (right_mem_segment ℝ p r)
      (right_mem_segment ℝ q r) (convex_segment q r).isPreconnected⟩

end PL
