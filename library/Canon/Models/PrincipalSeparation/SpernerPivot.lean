import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Basic

open Finset Equiv

namespace PrincipalSeparation

/-- The `j`-th vertex of Kuhn's simplex `(v, σ)`: the coordinate `i` is raised by one when `i`
comes among the first `j` steps `σ 0, …, σ (j - 1)`. -/
def kuhnPt {d : ℕ} (v : Fin d → ℕ) (σ : Perm (Fin d)) (j : ℕ) : Fin d → ℕ :=
  fun i ↦ v i + if (σ.symm i : ℕ) < j then 1 else 0

/-- Every vertex of Kuhn's simplex `(v, σ)` lies in the unit cell `[v, v + 1]`. -/
theorem kuhnPt_mem_cell {d : ℕ} (v : Fin d → ℕ) (σ : Perm (Fin d)) (j : ℕ) (i : Fin d) :
    v i ≤ kuhnPt v σ j i ∧ kuhnPt v σ j i ≤ v i + 1 := by
  unfold kuhnPt
  split_ifs <;> omega

/-- The first vertex of Kuhn's simplex `(v, σ)` is `v`. -/
theorem kuhnPt_zero {d : ℕ} (v : Fin d → ℕ) (σ : Perm (Fin d)) : kuhnPt v σ 0 = v := by
  funext i
  simp [kuhnPt]

/-- The facet of Kuhn's simplex `(v, σ)` opposite its `j`-th vertex, as a set of grid points. -/
def facetPts {d : ℕ} (v : Fin d → ℕ) (σ : Perm (Fin d)) (j : Fin (d + 1)) :
    Finset (Fin d → ℕ) :=
  (univ.erase j).image fun k : Fin (d + 1) ↦ kuhnPt v σ k

/-- Moving the base point one step along `σ 0` and rotating the steps shifts the vertices by
one place. -/
theorem kuhnPt_rotate {n : ℕ} (v : Fin (n + 1) → ℕ) (σ : Perm (Fin (n + 1))) (k : ℕ)
    (hk : k ≤ n) :
    kuhnPt (fun i ↦ v i + if i = σ 0 then 1 else 0) (σ * finRotate (n + 1)) k =
      kuhnPt v σ (k + 1) := by
  funext i
  simp only [kuhnPt]
  set t := σ.symm i with ht
  set s := (finRotate (n + 1)).symm t with hs
  have h1 : (σ * finRotate (n + 1)).symm i = s := by
    rw [Equiv.symm_apply_eq, Perm.mul_apply, hs, Equiv.apply_symm_apply, ht,
      Equiv.apply_symm_apply]
  have h2 : (t : ℕ) = if s = Fin.last n then 0 else (s : ℕ) + 1 := by
    rw [← coe_finRotate, hs, Equiv.apply_symm_apply]
  have h3 : i = σ 0 ↔ (t : ℕ) = 0 := by
    rw [ht, ← Equiv.symm_apply_eq, Fin.val_eq_zero_iff]
  rw [h1]
  by_cases hsl : s = Fin.last n
  · have ht0 : (t : ℕ) = 0 := by rw [h2, if_pos hsl]
    have hsv : (s : ℕ) = n := by rw [hsl, Fin.val_last]
    rw [if_pos (h3.2 ht0), ht0, hsv]
    simp only [show ¬ n < k by omega, if_false, show 0 < k + 1 by omega, if_true]
  · have ht1 : (t : ℕ) = (s : ℕ) + 1 := by rw [h2, if_neg hsl]
    rw [if_neg (fun h ↦ by have := h3.1 h; omega), ht1]
    by_cases hsk : (s : ℕ) < k
    · simp only [hsk, if_true, show (s : ℕ) + 1 < k + 1 by omega]
    · simp only [hsk, if_false, show ¬ (s : ℕ) + 1 < k + 1 by omega]

/-- The facet opposite the last vertex of the rotated simplex is the facet opposite the first
vertex of the simplex. -/
theorem facetPts_rotate {n : ℕ} (v : Fin (n + 1) → ℕ) (σ : Perm (Fin (n + 1))) :
    facetPts (fun i ↦ v i + if i = σ 0 then 1 else 0) (σ * finRotate (n + 1)) (Fin.last _) =
      facetPts v σ 0 := by
  ext p
  simp only [facetPts, mem_image, mem_erase, mem_univ, and_true]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hkn : (k : ℕ) ≤ n := by
      have := Fin.val_lt_last hk
      omega
    refine ⟨⟨k + 1, by omega⟩, fun h ↦ ?_, (kuhnPt_rotate v σ k hkn).symm⟩
    have := congrArg Fin.val h
    simp at this
  · rintro ⟨k, hk, rfl⟩
    have hk0 : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
    refine ⟨⟨k - 1, by omega⟩, fun h ↦ ?_, ?_⟩
    · have := congrArg Fin.val h
      simp at this
      omega
    · have := kuhnPt_rotate v σ (k - 1) (by omega)
      rw [show (k : ℕ) - 1 + 1 = k by omega] at this
      exact this

/-- Swapping the steps `j - 1` and `j` of a simplex moves only its `j`-th vertex. -/
theorem kuhnPt_swap {n : ℕ} (v : Fin (n + 1) → ℕ) (σ : Perm (Fin (n + 1))) (j : ℕ)
    (hj0 : 0 < j) (hj : j ≤ n) (k : ℕ) (hk : k ≠ j) :
    kuhnPt v (σ * swap (Fin.ofNat (n + 1) (j - 1)) (Fin.ofNat (n + 1) j)) k = kuhnPt v σ k := by
  funext i
  simp only [kuhnPt]
  set a : Fin (n + 1) := Fin.ofNat (n + 1) (j - 1) with ha
  set b : Fin (n + 1) := Fin.ofNat (n + 1) j with hb
  have hav : (a : ℕ) = j - 1 := by
    rw [ha, Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hbv : (b : ℕ) = j := by
    rw [hb, Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have h1 : (σ * swap a b).symm i = swap a b (σ.symm i) := by
    rw [Equiv.symm_apply_eq, Perm.mul_apply, swap_apply_self, Equiv.apply_symm_apply]
  rw [h1]
  set t := σ.symm i
  by_cases hta : t = a
  · rw [hta, swap_apply_left, hav, hbv]
    by_cases hkj : j < k
    · simp only [hkj, if_true, show j - 1 < k by omega]
    · simp only [hkj, if_false, show ¬ j - 1 < k by omega]
  · by_cases htb : t = b
    · rw [htb, swap_apply_right, hav, hbv]
      by_cases hkj : j < k
      · simp only [hkj, if_true, show j - 1 < k by omega]
      · simp only [hkj, if_false, show ¬ j - 1 < k by omega]
    · rw [swap_apply_of_ne_of_ne hta htb]

/-- Swapping the steps `j - 1` and `j` keeps the facet opposite the `j`-th vertex. -/
theorem facetPts_swap {n : ℕ} (v : Fin (n + 1) → ℕ) (σ : Perm (Fin (n + 1)))
    (j : Fin (n + 2)) (hj0 : j ≠ 0) (hj : j ≠ Fin.last _) :
    facetPts v (σ * swap (Fin.ofNat (n + 1) (j - 1)) (Fin.ofNat (n + 1) j)) j =
      facetPts v σ j := by
  have hj0' : 0 < (j : ℕ) := Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h)
  have hj' : (j : ℕ) ≤ n := by
    have := Fin.val_lt_last hj
    omega
  unfold facetPts
  refine image_congr fun k hk ↦ ?_
  have hkj : (k : ℕ) ≠ j := fun h ↦ (mem_erase.1 hk).1 (Fin.ext h)
  exact kuhnPt_swap v σ j hj0' hj' k hkj

end PrincipalSeparation
