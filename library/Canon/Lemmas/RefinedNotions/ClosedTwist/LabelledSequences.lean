/-
Exact sequences of complexes with labelled bases.
-/
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Exact sequences of complexes with labelled bases

The differentials of two complexes respect labels of their bases.  A map between them and one out of
the second are exact in the middle.  If no label of the first complex that the map joins to a given
label has homology, then the second map is injective on the homology of this label.

## Main results

* `RefinedNotions.ClosedTwist.exists_of_exact_of_labels`: the cycles of the label.
-/

open Finsupp

namespace RefinedNotions.ClosedTwist

variable {R A B C ι κ : Type*} [CommRing R] {dA : (A →₀ R) →ₗ[R] A →₀ R}
  {dB : (B →₀ R) →ₗ[R] B →₀ R} {dC : (C →₀ R) →ₗ[R] C →₀ R} {f : (A →₀ R) →ₗ[R] B →₀ R}
  {g : (B →₀ R) →ₗ[R] C →₀ R} {l : A → ι} {m : B → κ} {s : κ}

/-- A linear map that respects labels commutes with the projections to the labels. -/
theorem map_filter_label [DecidableEq ι] (hA : ∀ x y, dA (single x 1) y ≠ 0 → l x = l y) (i : ι)
    (r : A →₀ R) : dA (r.filter (l · = i)) = (dA r).filter (l · = i) := by
  induction r using Finsupp.induction_linear with
  | zero => rw [filter_zero, map_zero, filter_zero]
  | add r r' h h' => rw [filter_add, map_add, map_add, filter_add, h, h']
  | single x a =>
    have e : dA (single x a) = a • dA (single x 1) := by rw [← map_smul, smul_single_one]
    ext y
    rw [filter_apply, e, smul_apply]
    by_cases hx : l x = i
    · rw [filter_single_of_pos (l · = i) hx, e, smul_apply]
      split_ifs with hy
      · rfl
      · rw [not_not.1 fun h ↦ hy ((hA x y h).symm.trans hx), smul_zero]
    · rw [filter_single_of_neg (l · = i) hx, map_zero, zero_apply]
      split_ifs with hy
      · rw [not_not.1 fun h ↦ hx ((hA x y h).trans hy), smul_zero]
      · rfl

/-- **Cycles of one label** whose image is a boundary are boundaries of this label, if the labels
that the first map joins to it have no homology. -/
theorem exists_of_exact_of_labels (hf : f ∘ₗ dA = dB ∘ₗ f)
    (hex : ∀ u, dB u = 0 → (∃ v, dC v = g u) → ∃ r w, dA r = 0 ∧ u = f r + dB w)
    (hA : ∀ x y, dA (single x 1) y ≠ 0 → l x = l y)
    (hB : ∀ x y, dB (single x 1) y ≠ 0 → m x = m y)
    (h0 : ∀ x y, f (single x 1) y ≠ 0 → m y = s →
      ∀ r, dA r = 0 → (∀ z ∈ r.support, l z = l x) → ∃ r', dA r' = r)
    {u : B →₀ R} (hu : ∀ y ∈ u.support, m y = s) (hd : dB u = 0) (hg : ∃ v, dC v = g u) :
    ∃ w, (∀ y ∈ w.support, m y = s) ∧ dB w = u := by
  classical
  obtain ⟨r, w, hr, rfl⟩ := hex u hd hg
  -- the part of each label of the cycle
  have key (i : ι) : ∃ w, dB w = (f (r.filter (l · = i))).filter (m · = s) := by
    by_cases h : ∃ x y, l x = i ∧ f (single x 1) y ≠ 0 ∧ m y = s
    · obtain ⟨x, y, rfl, hy, hs⟩ := h
      obtain ⟨r', hr'⟩ := h0 x y hy hs (r.filter (l · = l x))
        (by rw [map_filter_label hA, hr, filter_zero]) fun z hz ↦ (Finset.mem_filter.1 hz).2
      exact ⟨(f r').filter (m · = s), by
        rw [map_filter_label hB, ← hr', ← LinearMap.comp_apply, ← hf, LinearMap.comp_apply]⟩
    · refine ⟨0, (map_zero dB).trans ((filter_eq_zero_iff _ _).2 fun y hy ↦ ?_).symm⟩
      rw [filter_eq_sum, map_sum, finsetSum_apply]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [← smul_single_one, map_smul, smul_apply, not_not.1 fun h' ↦ h ⟨x, y,
        (Finset.mem_filter.1 hx).2, h', hy⟩, smul_zero]
  choose v hv using key
  have hsum : ∑ i ∈ r.support.image l, r.filter (l · = i) = r := by
    ext x
    simp only [finsetSum_apply, filter_apply, Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · exact (notMem_support_iff.1 fun h' ↦ h (Finset.mem_image_of_mem l h')).symm
  have hsum' : dB (∑ i ∈ r.support.image l, v i) = (f r).filter (m · = s) := by
    simp only [map_sum, hv]
    rw [← filter_sum, ← map_sum, hsum]
  refine ⟨(∑ i ∈ r.support.image l, v i + w).filter (m · = s), fun y hy ↦
    (Finset.mem_filter.1 hy).2, Finsupp.ext fun y ↦ ?_⟩
  rw [map_filter_label hB, map_add, hsum', filter_apply, add_apply, filter_apply]
  split_ifs with h
  · rfl
  · exact (notMem_support_iff.1 fun h' ↦ h (hu y h')).symm

end RefinedNotions.ClosedTwist
