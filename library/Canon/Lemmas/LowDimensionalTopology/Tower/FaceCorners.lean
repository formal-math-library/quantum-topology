/-
The closed faces of a listed complex on its members.
-/
import Canon.Lemmas.NormalSurfaces.Conjugacy.EdgeImage
import Canon.Lemmas.NormalSurfaces.Decide.ListedComplex

/-!
# Faces on members

The space of a list is the union of the closed faces on its members, whose corners are the labels
listed there.

## Main results

* `LowDimensionalTopology.Tower.mem_space_iff_faceSet`: the space as a union of faces.
* `LowDimensionalTopology.Tower.faceSet_sortLabels`: sorting a member keeps its face.
* `LowDimensionalTopology.Tower.linearMap_eq_sum`: a linear map of weights is given by the corners.

This file contains auxiliary lemmas only.
-/

open Set NormalSurfaces Manifold3
open NormalSurfaces.Conjugacy (faceSet mem_faceSet)

namespace LowDimensionalTopology.Tower

variable {d : ℕ × List (List ℕ)}

/-- The space of a list consists of the faces on its members. -/
theorem mem_space_iff_faceSet {u : Fin (d.1 + 1) → ℝ} :
    u ∈ tetrahedraSpace d ↔ ∃ l ∈ d.2, u ∈ faceSet d.1 l :=
  NormalSurfaces.Conjugacy.mem_tetrahedraSpace.trans
    (exists_congr fun _ => and_congr_right fun _ => mem_faceSet.symm)

/-- The face on a member belongs to the space. -/
theorem faceSet_member_subset {l : List ℕ} (hl : l ∈ d.2) :
    faceSet d.1 l ⊆ tetrahedraSpace d :=
  NormalSurfaces.Conjugacy.faceSet_subset hl (List.Subset.refl l)

/-- The face on a sorted member is that on the member. -/
theorem faceSet_sortLabels (n : ℕ) (l : List ℕ) : faceSet n (sortLabels n l) = faceSet n l := by
  ext u
  simp only [mem_faceSet, mem_sortLabels, not_and]
  exact and_congr_right fun _ => forall_congr' fun i =>
    ⟨fun h hi => h fun _ => hi, fun h hi => h (hi (Nat.lt_succ_iff.1 i.isLt))⟩

/-- The corners of a member are in its face. -/
theorem single_mem_faceSet {n : ℕ} {m : List ℕ} {i : Fin (n + 1)} (hi : (i : ℕ) ∈ m) :
    (Pi.single i 1 : Fin (n + 1) → ℝ) ∈ faceSet n m :=
  mem_faceSet.2 ⟨single_mem_stdSimplex ℝ i, fun j hj =>
    Pi.single_eq_of_ne (fun h : j = i => hj (h ▸ hi)) _⟩

/-- The labels of the support of a point are labels of its member. -/
theorem mem_of_mem_faceSet {n : ℕ} {l : List ℕ} {u : Fin (n + 1) → ℝ}
    (hu : u ∈ faceSet n l) {i : Fin (n + 1)} (hi : u i ≠ 0) : (i : ℕ) ∈ l :=
  not_not.1 fun h => hi ((mem_faceSet.1 hu).2 i h)

/-- A combination of vertices weights each of its vertices. -/
theorem combination_ne_zero {n m : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (ν : Fin n → Fin m)
    {i : Fin n} (hi : w i ≠ 0) :
    (∑ j, w j • (Pi.single (ν j) 1 : Fin m → ℝ)) (ν i) ≠ 0 := by
  have hle := Finset.single_le_sum
    (f := fun j => w j * (Pi.single (ν j) 1 : Fin m → ℝ) (ν i))
    (fun j _ => mul_nonneg (hw j) ((single_mem_stdSimplex ℝ (ν j)).1 _)) (Finset.mem_univ i)
  simp only [Pi.single_eq_same, mul_one] at hle
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact (((hw i).lt_of_ne' hi).trans_le hle).ne'

/-- A linear map of weights at the vertices. -/
theorem linearMap_eq_sum {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]
    (L : (Fin n → ℝ) →ₗ[ℝ] W) (u : Fin n → ℝ) : L u = ∑ k, u k • L (Pi.single k 1) := by
  conv_lhs => rw [pi_eq_sum_univ' u]
  rw [map_sum]
  simp only [map_smul]

end LowDimensionalTopology.Tower
