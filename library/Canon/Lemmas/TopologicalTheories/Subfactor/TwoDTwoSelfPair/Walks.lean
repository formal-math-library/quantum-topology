import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.GradedSquare

/-!
# Walks in the frames of a row

The product of partial isometries of a frame along a walk lies in the level of its length and
absorbs the projection at its end. Walks with different ends have zero corners, and the square of
a walk with its adjoint splits over the edges at its end. Against a walk of the row `1` a walk of
the row `0` is collapsed edge by edge to a multiple of a vertical edge by the cells.

## Main definitions

* `FarTopology.Subfactor.EndsAt`: membership and absorption.

## Main results

* `FarTopology.Subfactor.EndsAt.mul_star_eq_sum`,
  `FarTopology.Subfactor.EndsAt.corner_two_steps`: the splittings.
* `FarTopology.Subfactor.collapse_step`: one edge of the collapse.
-/

noncomputable section

open scoped ComplexConjugate

namespace FarTopology.Subfactor

open LambdaLattice SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

section Row

variable {i : ℕ} {G : GradedShape} (F : RowFrame L i G)

/-- An element of the level `j` that absorbs the projection of the vertex `a` at that level. -/
structure EndsAt (P : 𝔄) (a : G.V) (j : ℕ) : Prop where
  /-- The vertex occurs at the level. -/
  isAt : G.At a j
  /-- The element lies in the level. -/
  mem : P ∈ L.alg i (i + j)
  /-- It absorbs the projection. -/
  mul_proj : P * F.proj a j = P

variable {F}

/-- The unit ends at the base. -/
theorem endsAt_one : EndsAt F 1 G.base 0 :=
  ⟨GradedShape.at_base, one_mem _, by rw [F.proj_base, one_mul]⟩

variable {P Q : 𝔄} {a b : G.V} {j : ℕ}

/-- One edge more. -/
theorem EndsAt.step (h : EndsAt F P a j) (hab : G.adj a b) :
    EndsAt F (P * F.hop a b j) b (j + 1) :=
  ⟨h.isAt.succ hab,
    mul_mem (mem_row_of_le (Nat.le_succ j) h.mem) (F.hop_mem a b j hab h.isAt),
    by rw [mul_assoc, F.hop_mul_proj hab h.isAt]⟩

/-- The corner between two ends is a multiple of the projection. -/
theorem EndsAt.exists_smul (h : EndsAt F P a j) (h' : EndsAt F Q a j) {z : 𝔄}
    (hz : z ∈ L.alg i (i + j)) : ∃ c : ℂ, star P * z * Q = c • F.proj a j := by
  refine ⟨_, F.eq_smul_proj h.isAt (mul_mem (mul_mem (star_mem h.mem) hz) h'.mem) ?_
    (by rw [mul_assoc, h'.mul_proj])⟩
  conv_rhs => rw [← h.mul_proj]
  rw [star_mul, F.star_proj h.isAt, mul_assoc, mul_assoc, mul_assoc]

/-- The corner between different ends vanishes. -/
theorem EndsAt.corner_ne (h : EndsAt F P a j) (h' : EndsAt F Q b j) (hne : a ≠ b) {z : 𝔄}
    (hz : z ∈ L.alg i (i + j)) : star P * z * Q = 0 := by
  refine F.eq_zero_of_ne hne h.isAt h'.isAt (mul_mem (mul_mem (star_mem h.mem) hz) h'.mem) ?_
    (by rw [mul_assoc, h'.mul_proj])
  conv_rhs => rw [← h.mul_proj]
  rw [star_mul, F.star_proj h.isAt, mul_assoc, mul_assoc, mul_assoc]

/-- The square with the adjoint splits over the edges at the end. -/
theorem EndsAt.mul_star_eq_sum (h : EndsAt F P a j) :
    P * star P =
      ∑ b, (if G.adj a b then P * F.hop a b j * star (P * F.hop a b j) else 0) := by
  conv_lhs => arg 1; rw [← h.mul_proj, ← F.sum_hop a j h.isAt]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · simp only [star_mul, mul_assoc]
  · simp

/-- Against an end two levels up only the walks of two edges to it remain. -/
theorem EndsAt.corner_two_steps (h : EndsAt F P a j) {R : 𝔄} (hR : EndsAt F R b (j + 1 + 1))
    {z : 𝔄} (hz : z ∈ L.alg i (i + (j + 1 + 1))) :
    star R * z * (P * star P) = ∑ d, (if G.adj a d ∧ G.adj d b then
      star R * z * (P * F.hop a d j * F.hop d b (j + 1)) *
        star (P * F.hop a d j * F.hop d b (j + 1)) else 0) := by
  rw [h.mul_star_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases had : G.adj a d
  · rw [if_pos had, (h.step had).mul_star_eq_sum, Finset.mul_sum, Finset.sum_eq_single b]
    · by_cases hdb : G.adj d b
      · rw [if_pos hdb, if_pos ⟨had, hdb⟩, mul_assoc (star R * z)]
      · rw [if_neg hdb, if_neg fun h => hdb h.2, mul_zero]
    · intro e _ hne
      split_ifs with hde
      · rw [← mul_assoc, hR.corner_ne ((h.step had).step hde) (Ne.symm hne) hz, zero_mul]
      · rw [mul_zero]
    · exact fun h => absurd (Finset.mem_univ b) h
  · rw [if_neg had, if_neg fun h => had h.1, mul_zero]

end Row

variable {G H : GradedShape} {F : RowFrame L 0 G} {F' : RowFrame L 1 H} {V : VertShape G H}
  (U : VertFrame F F' V)

/-- One edge in each row multiplies a collapse by the conjugate cell. -/
theorem collapse_step {P Q : 𝔄} {κ : ℂ} {a b : G.V} {c d : H.V} {j : ℕ}
    (h : star P * Q = κ • U.vert a c j) (hs : V.IsSquare a b c d) (hc : H.At c j) :
    star (P * F'.hop c d j) * (Q * F.hop a b (j + 1)) =
      (κ * conj (U.cell a b c d)) • U.vert b d (j + 1) := by
  obtain ⟨hab, hcd, hac, hbd⟩ := hs
  rw [star_mul, mul_assoc, ← mul_assoc (star P), h, smul_mul_assoc, mul_smul_comm,
    U.vert_mul_hop_eq_sum hc hac hab, Finset.mul_sum, Finset.sum_eq_single d]
  · rw [if_pos ⟨hcd, hbd⟩, mul_smul_comm, ← mul_assoc, F'.star_hop_mul_hop c d j hcd hc,
      U.proj_mul_vert b d (j + 1) hbd (hc.succ hcd), smul_smul,
      U.cellAt_eq_cell ⟨hab, hcd, hac, hbd⟩ hc]
  · intro d' _ hne
    split_ifs with hd'
    · rw [mul_smul_comm, ← mul_assoc, F'.star_hop_mul_hop_ne hcd hd'.1 (Ne.symm hne) hc,
        zero_mul, smul_zero]
    · rw [mul_zero]
  · exact fun h => absurd (Finset.mem_univ d) h

include U in
/-- Ends without a vertical edge between them are orthogonal. -/
theorem star_mul_eq_zero {P Q : 𝔄} {a : G.V} {c : H.V} {j : ℕ} (hP : EndsAt F' P c j)
    (hQ : EndsAt F Q a (j + 1)) (h : ¬V.vadj a c) : star P * Q = 0 := by
  have h0 := U.corner_eq hP.isAt hQ.isAt (z := star P * Q)
    (mul_mem (star_mem (mem_zero_of_mem_one hP.mem)) hQ.mem) ?_
    (by rw [mul_assoc, hQ.mul_proj])
  · rwa [if_neg h] at h0
  · conv_rhs => rw [← hP.mul_proj]
    rw [star_mul, F'.star_proj hP.isAt, mul_assoc]

end FarTopology.Subfactor

end
