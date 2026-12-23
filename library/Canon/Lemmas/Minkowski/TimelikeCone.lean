/-
The two cones of timelike vectors of Minkowski space.
-/
import Canon.LinearAlgebra.BilinearForm.Minkowski
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The cones of timelike vectors

A vector `v` of Minkowski space `ℝ^{1,n}` is timelike when `⟨v, v⟩ > 0`.  The timelike vectors
with positive first coordinate form an open convex cone, the future cone; the timelike vectors
with negative first coordinate form its negative.  The two cones are disjoint and cover the
timelike vectors, so they are the connected components of the set of timelike vectors.

## Main definitions

* `MinkowskiSpace.futureCone n`: the cone of the timelike vectors of `ℝ^{1,n}` with positive
  first coordinate.
-/

namespace MinkowskiSpace

open Set

/-- The form in coordinates. -/
theorem form_eq_sum (n : ℕ) (v w : Fin n → ℝ) :
    form n v w = ∑ i : Fin n, (if (i : ℕ) = 0 then 1 else -1) * (v i * w i) := by
  simp only [form, Matrix.toBilin'_apply', Matrix.mulVec_diagonal, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The square of a vector of `ℝ^{1,n}` is the square of its first coordinate minus the sum of
the squares of the others. -/
theorem form_self_succ (n : ℕ) (v : Fin (n + 1) → ℝ) :
    form (n + 1) v v = v 0 ^ 2 - ∑ i : Fin n, v i.succ ^ 2 := by
  rw [form_eq_sum, Fin.sum_univ_succ]
  simp [Finset.sum_neg_distrib, sub_eq_add_neg, sq]

/-- On the zero-dimensional space the square `form 0 v v` of a vector is `0`. -/
theorem form_self_zero (v : Fin 0 → ℝ) : form 0 v v = 0 := by
  rw [form_eq_sum, Finset.univ_eq_empty, Finset.sum_empty]

/-- The square `form n v v` is a continuous function of the vector `v`. -/
theorem continuous_form_self (n : ℕ) : Continuous fun v : Fin n → ℝ => form n v v := by
  simp only [form_eq_sum]
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((continuous_apply i).mul (continuous_apply i))

/-- A vector and its negative have the same square. -/
theorem form_neg_neg (n : ℕ) (v : Fin n → ℝ) : form n (-v) (-v) = form n v v := by
  rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg]

/-- The future cone of `ℝ^{1,n}`: the timelike vectors with positive first coordinate. -/
def futureCone (n : ℕ) : Set (Fin (n + 1) → ℝ) := {v | 0 < v 0 ∧ 0 < form (n + 1) v v}

variable {n : ℕ}

/-- A vector is in the future cone exactly when its first coordinate exceeds the Euclidean norm
of the others. -/
theorem mem_futureCone_iff_norm_lt (v : Fin (n + 1) → ℝ) :
    v ∈ futureCone n ↔
      ‖(WithLp.toLp 2 fun i : Fin n => v i.succ : EuclideanSpace ℝ (Fin n))‖ < v 0 := by
  have hs : ‖(WithLp.toLp 2 fun i : Fin n => v i.succ : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
      ∑ i : Fin n, v i.succ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  have h0 := norm_nonneg (WithLp.toLp 2 fun i : Fin n => v i.succ : EuclideanSpace ℝ (Fin n))
  rw [futureCone, mem_ofPred_eq, form_self_succ, ← hs]
  constructor
  · rintro ⟨h1, h2⟩
    nlinarith
  · intro h
    exact ⟨lt_of_le_of_lt h0 h, by nlinarith⟩

/-- The future cone is convex. -/
theorem convex_futureCone : Convex ℝ (futureCone n) := by
  let S : (Fin (n + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap ∘ₗ
      LinearMap.pi fun i : Fin n => LinearMap.proj i.succ
  have h1 : ConvexOn ℝ univ fun v : Fin (n + 1) → ℝ => ‖S v‖ + -(v 0) :=
    ((convexOn_norm convex_univ).comp_linearMap S).add
      ((-LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).convexOn convex_univ)
  have h3 : futureCone n = {v ∈ univ | ‖S v‖ + -(v 0) < 0} := by
    ext v
    have hS : S v = WithLp.toLp 2 fun i : Fin n => v i.succ := rfl
    rw [mem_futureCone_iff_norm_lt, ← hS]
    simp only [mem_ofPred_eq, mem_univ, true_and]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  rw [h3]
  exact h1.convex_lt 0

/-- The future cone is open. -/
theorem isOpen_futureCone : IsOpen (futureCone n) :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt continuous_const (continuous_form_self (n + 1)))

/-- A vector lies in the negative of the future cone exactly when its first coordinate is negative
and its square is positive. -/
theorem mem_neg_futureCone_iff (v : Fin (n + 1) → ℝ) :
    v ∈ -futureCone n ↔ v 0 < 0 ∧ 0 < form (n + 1) v v := by
  rw [Set.mem_neg, futureCone, mem_ofPred_eq, form_neg_neg, Pi.neg_apply, neg_pos]

/-- The timelike vectors are those of the future cone and of its negative. -/
theorem setOf_form_self_pos_eq :
    {v : Fin (n + 1) → ℝ | 0 < form (n + 1) v v} = futureCone n ∪ -futureCone n := by
  ext v
  rw [mem_union, mem_neg_futureCone_iff, futureCone]
  simp only [mem_ofPred_eq]
  constructor
  · intro h
    have h0 : v 0 ≠ 0 := fun h0 => by
      rw [form_self_succ, h0] at h
      have : 0 ≤ ∑ i : Fin n, v i.succ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      nlinarith
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · exact Or.inr ⟨h1, h⟩
    · exact Or.inl ⟨h1, h⟩
  · rintro (h | h) <;> exact h.2

/-- The future cone and its negative are disjoint. -/
theorem disjoint_futureCone_neg : Disjoint (futureCone n) (-futureCone n) :=
  Set.disjoint_left.2 fun v hv hv' => by
    rw [mem_neg_futureCone_iff] at hv'
    exact lt_asymm hv.1 hv'.1

/-- The future cone is the connected component of each of its vectors in the set of timelike
vectors. -/
theorem connectedComponentIn_of_mem_futureCone {v : Fin (n + 1) → ℝ} (hv : v ∈ futureCone n) :
    connectedComponentIn {w : Fin (n + 1) → ℝ | 0 < form (n + 1) w w} v = futureCone n := by
  have hT : v ∈ {w : Fin (n + 1) → ℝ | 0 < form (n + 1) w w} := hv.2
  refine Subset.antisymm ?_ ?_
  · refine IsPreconnected.subset_left_of_subset_union isOpen_futureCone isOpen_futureCone.neg
      disjoint_futureCone_neg ?_ ⟨v, mem_connectedComponentIn hT, hv⟩
      isPreconnected_connectedComponentIn
    rw [← setOf_form_self_pos_eq]
    exact connectedComponentIn_subset _ _
  · exact convex_futureCone.isPreconnected.subset_connectedComponentIn hv
      (setOf_form_self_pos_eq (n := n) ▸ subset_union_left)

/-- The negative of the future cone is the connected component of each of its vectors in the set
of timelike vectors. -/
theorem connectedComponentIn_of_mem_neg_futureCone {v : Fin (n + 1) → ℝ}
    (hv : v ∈ -futureCone n) :
    connectedComponentIn {w : Fin (n + 1) → ℝ | 0 < form (n + 1) w w} v = -futureCone n := by
  have hT : v ∈ {w : Fin (n + 1) → ℝ | 0 < form (n + 1) w w} :=
    ((mem_neg_futureCone_iff v).1 hv).2
  refine Subset.antisymm ?_ ?_
  · refine IsPreconnected.subset_right_of_subset_union isOpen_futureCone isOpen_futureCone.neg
      disjoint_futureCone_neg ?_ ⟨v, mem_connectedComponentIn hT, hv⟩
      isPreconnected_connectedComponentIn
    rw [← setOf_form_self_pos_eq]
    exact connectedComponentIn_subset _ _
  · exact convex_futureCone.neg.isPreconnected.subset_connectedComponentIn hv
      (setOf_form_self_pos_eq (n := n) ▸ subset_union_right)

/-- The first vector of the standard basis lies in the future cone. -/
theorem single_zero_mem_futureCone : (Pi.single 0 1 : Fin (n + 1) → ℝ) ∈ futureCone n := by
  refine ⟨by simp, ?_⟩
  rw [form_self_succ]
  simp

/-- The negative of the first vector of the standard basis lies in the negative of the future cone.
-/
theorem neg_single_zero_mem_neg_futureCone :
    -(Pi.single 0 1 : Fin (n + 1) → ℝ) ∈ -futureCone n := by
  rw [Set.mem_neg, neg_neg]
  exact single_zero_mem_futureCone

/-- The image of the negative of a set under a linear automorphism is the negative of the
image. -/
theorem image_neg_eq_neg_image (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (C : Set (Fin n → ℝ)) :
    A '' (-C) = -(A '' C) := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨-v, hv, by rw [map_neg]⟩
  · rintro ⟨v, hv, hw⟩
    exact ⟨-v, by rwa [Set.mem_neg, neg_neg], by rw [map_neg, hw, neg_neg]⟩

/-- An isometry of Minkowski space maps the future cone into itself or into its negative: the
image is connected and consists of timelike vectors. -/
theorem image_futureCone_subset_or {A : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)}
    (hA : A ∈ orthogonalGroup (n + 1)) :
    A '' futureCone n ⊆ futureCone n ∨ A '' futureCone n ⊆ -futureCone n := by
  have hc : Continuous A := A.toLinearMap.continuous_of_finiteDimensional
  refine IsPreconnected.subset_or_subset isOpen_futureCone isOpen_futureCone.neg
    disjoint_futureCone_neg ?_ (convex_futureCone.isPreconnected.image _ hc.continuousOn)
  rw [← setOf_form_self_pos_eq]
  rintro _ ⟨v, hv, rfl⟩
  rw [mem_ofPred_eq, hA v v]
  exact hv.2

/-- An isometry of Minkowski space that maps the future cone into itself maps it onto itself. -/
theorem image_futureCone_eq_of_subset {A : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)}
    (hA : A ∈ orthogonalGroup (n + 1)) (h : A '' futureCone n ⊆ futureCone n) :
    A '' futureCone n = futureCone n := by
  refine Subset.antisymm h fun v hv => ?_
  have hAi : A.symm ∈ orthogonalGroup (n + 1) := inv_mem hA
  rcases image_futureCone_subset_or hAi with h' | h'
  · exact ⟨A.symm v, h' ⟨v, hv, rfl⟩, A.apply_symm_apply v⟩
  · exfalso
    have h1 : A.symm (Pi.single 0 1) ∈ -futureCone n := h' ⟨_, single_zero_mem_futureCone, rfl⟩
    have h2 : A (-A.symm (Pi.single 0 1)) ∈ futureCone n := h ⟨_, h1, rfl⟩
    rw [map_neg, A.apply_symm_apply] at h2
    exact Set.disjoint_left.1 disjoint_futureCone_neg h2 neg_single_zero_mem_neg_futureCone

/-- An isometry of Minkowski space maps the future cone onto itself or onto its negative. -/
theorem image_futureCone_eq_or {A : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)}
    (hA : A ∈ orthogonalGroup (n + 1)) :
    A '' futureCone n = futureCone n ∨ A '' futureCone n = -futureCone n := by
  rcases image_futureCone_subset_or hA with h | h
  · exact Or.inl (image_futureCone_eq_of_subset hA h)
  · right
    let N : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) := LinearEquiv.neg ℝ
    have hB : N * A ∈ orthogonalGroup (n + 1) := mul_mem (fun v w => by simp [N]) hA
    have h' : (N * A) '' futureCone n ⊆ futureCone n := by
      rintro _ ⟨v, hv, rfl⟩
      exact h ⟨v, hv, rfl⟩
    have h2 := image_futureCone_eq_of_subset hB h'
    have h3 : (N * A) '' futureCone n = -(A '' futureCone n) := by
      ext w
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v, hv, by simp [N]⟩
      · rintro ⟨v, hv, hw⟩
        exact ⟨v, hv, by simp [N, hw]⟩
    rw [h3] at h2
    exact neg_eq_iff_eq_neg.1 h2

/-- A set that is the future cone or its negative is mapped by an isometry of Minkowski space
onto itself or onto its negative. -/
theorem image_eq_or_of_eq_futureCone_or {C : Set (Fin (n + 1) → ℝ)}
    (hC : C = futureCone n ∨ C = -futureCone n)
    {A : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)} (hA : A ∈ orthogonalGroup (n + 1)) :
    A '' C = C ∨ A '' C = -C := by
  rcases hC with rfl | rfl
  · exact image_futureCone_eq_or hA
  · rw [image_neg_eq_neg_image, neg_neg]
    rcases image_futureCone_eq_or hA with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h, neg_neg])

end MinkowskiSpace
