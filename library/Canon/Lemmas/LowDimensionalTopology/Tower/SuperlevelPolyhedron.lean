/-
The part of a polyhedron above a value of a function with pieces.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedronImage

/-!
# Parts of polyhedra above a value

A continuous function with boundedly many pieces is affine on the simplices of a complex on the
polyhedron, and the part of a simplex where an affine function is at least a given value is cut
out by the signs of the coordinates of the simplex and of the function.

## Main results

* `LowDimensionalTopology.Tower.IsPolyhedronWith.superlevel`.

This file contains auxiliary lemmas only.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **The part above a value.** -/
theorem IsPolyhedronWith.superlevel {t K : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hX : IsPolyhedronWith t X) (hf : HasPiecesOn K f X)
    (hc : ContinuousOn f X) (v : ℝ) :
    IsPolyhedronWith ((128 * t + 2 * K ^ 2 + 2) ^ 12 * 200 ^ 12) (X ∩ {x | v ≤ f x}) := by
  classical
  obtain ⟨T, hcard, hT, -, hun, -⟩ := hX.exists_complex_affine hf hc
  rw [hun, iUnion₂_inter]
  refine ((IsPolyhedronWith.biUnion_finset T fun s hs => ?_).mono
    (Nat.mul_le_mul_right _ (hcard.trans (le_of_eq (by rw [Module.finrank_self, one_mul])))))
  obtain ⟨-, h4, -, -, A, hA⟩ := hT s hs
  obtain ⟨ψ, hψ⟩ := exists_hull_coords (S := s) (d := 4) h4
  let B : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ := A - AffineMap.const ℝ _ v
  have hB : ∀ x, B x = A x - v := fun x => by simp [B]
  let φ := Sum.elim ψ fun _ : Unit => B
  set Y := convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ∩ {x | v ≤ f x}
  have hY : IsSignClosed φ Y := fun x hx y hy => by
    have hyS : y ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) :=
      hψ x hx.1 y fun i => hy (.inl i)
    refine ⟨hyS, ?_⟩
    show v ≤ f y
    rw [hA hyS, ← sub_nonneg, ← hB]
    have hxB : 0 ≤ B x := by rw [hB, sub_nonneg, ← hA hx.1]; exact hx.2
    rcases hy (.inr ()) with h | h <;> simp only [signsAt, φ, Sum.elim_inr] at h
    · rcases hxB.lt_or_eq with h' | h'
      · rw [sign_pos h'] at h
        exact (sign_eq_one_iff.1 h).le
      · rw [← h', sign_zero] at h
        exact (sign_eq_zero_iff.1 h).ge
    · exact (sign_eq_zero_iff.1 h).ge
  obtain ⟨U, hUcard, hU, -, hsub⟩ := exists_sign_triangulation hY
    ((s.finite_toSet.isCompact_convexHull ℝ).isBounded.subset inter_subset_left)
  have hYU : Y = ⋃ u ∈ U, convexHull ℝ (u : Set _) := by
    refine subset_antisymm (fun x hx => ?_) (iUnion₂_subset fun u hu => ?_)
    · obtain ⟨u, hu, -, hxu⟩ := (hsub Y subset_rfl hY).2 x hx
      exact mem_iUnion₂.2 ⟨u, hu, hxu⟩
    · exact (hsub Y subset_rfl hY).1 u hu (hU u hu).2.2.2.1
  rw [hYU]
  refine ((IsPolyhedronWith.biUnion_finset U (B := 1)) fun u hu => ?_).mono
    ((mul_one _).trans_le (hUcard.trans ?_))
  · refine isPolyhedronWith_convexHull_finset (hU u hu).1 ?_
    have h := (hU u hu).2.1.card_le_finrank_succ
    rw [Fintype.card_coe] at h
    exact h.trans (Nat.add_le_add_right ((Submodule.finrank_le _).trans
      finrank_euclideanSpace_fin.le) 1)
  · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, finrank_euclideanSpace]
    norm_num

end LowDimensionalTopology.Tower

end
