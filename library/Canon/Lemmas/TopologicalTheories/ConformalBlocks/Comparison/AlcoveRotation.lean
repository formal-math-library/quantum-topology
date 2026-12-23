/-
Rotations of the weights of level K of sl_N.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.BoxTop

/-!
# Rotations of the alcove

A weight of level `K` is the list of differences of coordinates `l` on the indices which decrease
and differ by at most `K`.  Rotating the indices by `k`, with `K` added to those which do not wrap
round, is a bijection of the weights of level `K` which carries the weights of the vectors of the
vector representation to one another.

## Main definitions

* `FarTopology.ConformalBlocks.weightCoords`, `FarTopology.ConformalBlocks.coordsWeight`.
* `FarTopology.ConformalBlocks.rotateWeight`: the rotation.

## Main results

* `FarTopology.ConformalBlocks.rotateWeight_mem`, `rotateWeight_neg_rotateWeight`,
  `rotateWeight_add_boxShift`.
-/

noncomputable section

open QuantumGroup

namespace FarTopology.ConformalBlocks

variable {n : ℕ} {K : ℕ}

/-- The coordinates of a weight, the last one zero. -/
def weightCoords (w : Fin (n + 1) → ℤ) (a : Fin (n + 2)) : ℤ :=
  ∑ j : Fin (n + 1), if (a : ℕ) ≤ j then w j else 0

/-- The weight of some coordinates: their differences. -/
def coordsWeight (l : Fin (n + 2) → ℤ) (i : Fin (n + 1)) : ℤ :=
  l i.castSucc - l i.succ

/-- The indices which do not wrap round under the rotation by `k`. -/
def cutDegree (k a : Fin (n + 2)) : ℤ :=
  if k ≤ a then 1 else 0

/-- **The rotation** of weights by `k` at level `K`. -/
def rotateWeight (K : ℕ) (k : Fin (n + 2)) (w : Fin (n + 1) → ℤ) : Fin (n + 1) → ℤ :=
  coordsWeight fun a => weightCoords w (a + k) + K * cutDegree k (a + k)

/-- The weight of the coordinates of a weight. -/
theorem coordsWeight_weightCoords (w : Fin (n + 1) → ℤ) : coordsWeight (weightCoords w) = w := by
  funext i
  rw [coordsWeight, weightCoords, weightCoords, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ i) h)]
  · simp
  · have : (i : ℕ) ≠ j := fun h => hj (Fin.ext h.symm)
    simp only [Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega

/-- The coordinates of a weight of coordinates differ from them by a constant. -/
theorem weightCoords_coordsWeight (l : Fin (n + 2) → ℤ) (a : Fin (n + 2)) :
    weightCoords (coordsWeight l) a = l a - l (Fin.last (n + 1)) := by
  induction a using Fin.reverseInduction with
  | last =>
    rw [sub_self, weightCoords]
    exact Finset.sum_eq_zero fun j _ => if_neg (by simp only [Fin.val_last]; omega)
  | cast i ih =>
    have h : weightCoords (coordsWeight l) i.castSucc -
        weightCoords (coordsWeight l) i.succ = coordsWeight l i :=
      congrFun (coordsWeight_weightCoords (coordsWeight l)) i
    rw [coordsWeight] at h
    linarith

/-- Coordinates differing by a constant have one weight. -/
theorem coordsWeight_eq_of_eq_add {l l' : Fin (n + 2) → ℤ} {c : ℤ} (h : ∀ a, l a = l' a + c) :
    coordsWeight l = coordsWeight l' :=
  funext fun i => by rw [coordsWeight, coordsWeight, h, h]; ring

/-- The coordinates decrease. -/
theorem weightCoords_antitone {w : Fin (n + 1) → ℤ} (hw : ∀ i, 0 ≤ w i) {a b : Fin (n + 2)}
    (hab : a ≤ b) : weightCoords w b ≤ weightCoords w a :=
  Finset.sum_le_sum fun j _ => by
    have : (a : ℕ) ≤ b := hab
    have := hw j
    split_ifs <;> omega

/-- The coordinates differ by at most the level. -/
theorem weightCoords_le_add {w : Fin (n + 1) → ℤ} (hw : ∀ i, 0 ≤ w i) (hK : ∑ i, w i ≤ K)
    (a b : Fin (n + 2)) : weightCoords w a ≤ weightCoords w b + K := by
  have h0 : weightCoords w 0 = ∑ i, w i := Finset.sum_congr rfl fun j _ => if_pos (Nat.zero_le _)
  have h1 := weightCoords_antitone hw (Fin.zero_le a)
  have h2 : 0 ≤ weightCoords w b := Finset.sum_nonneg fun j _ => by
    have := hw j
    split_ifs <;> omega
  omega

/-- The sum of the differences. -/
theorem sum_coordsWeight (l : Fin (n + 2) → ℤ) :
    ∑ i, coordsWeight l i = l 0 - l (Fin.last (n + 1)) := by
  rw [← weightCoords_coordsWeight l 0]
  exact Finset.sum_congr rfl fun j _ => (if_pos (Nat.zero_le _)).symm

/-- An index which does not wrap round stays above `k`, one which does falls below. -/
theorem le_add_iff_val (k a : Fin (n + 2)) : k ≤ a + k ↔ (a : ℕ) + k < n + 2 := by
  rw [Fin.le_def, Fin.val_add_eq_ite]
  split_ifs <;> omega

/-- **Rotations keep the level.** -/
theorem rotateWeight_mem (k : Fin (n + 2))
    (w : {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K}) :
    rotateWeight K k w.1 ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K := by
  obtain ⟨hw, hK⟩ := (CartanDatum.mem_levelWeights_typeA_iff (by omega)).mp w.2
  have hanti := fun a b h => weightCoords_antitone (n := n) hw (a := a) (b := b) h
  have hspread := weightCoords_le_add (n := n) hw hK
  refine (CartanDatum.mem_levelWeights_typeA_iff (by omega)).mpr ⟨fun (i : Fin (n + 1)) => ?_, ?_⟩
  · show 0 ≤ coordsWeight _ i
    simp only [coordsWeight, cutDegree, le_add_iff_val, Fin.val_castSucc, Fin.val_succ]
    by_cases h1 : (i : ℕ) + k < n + 2
    · by_cases h2 : (i : ℕ) + 1 + k < n + 2
      · have := hanti (i.castSucc + k) (i.succ + k) (by
          rw [Fin.le_def, Fin.val_add_eq_ite, Fin.val_add_eq_ite]
          simp only [Fin.val_castSucc, Fin.val_succ]
          split_ifs <;> omega)
        simp only [h1, h2, if_true]
        linarith
      · have := hspread (i.succ + k) (i.castSucc + k)
        simp only [h1, h2, if_true, if_false]
        linarith
    · have h2 : ¬((i : ℕ) + 1 + k < n + 2) := by omega
      have := hanti (i.castSucc + k) (i.succ + k) (by
        rw [Fin.le_def, Fin.val_add_eq_ite, Fin.val_add_eq_ite]
        simp only [Fin.val_castSucc, Fin.val_succ]
        split_ifs <;> omega)
      simp only [h1, h2, if_false]
      linarith
  · show ∑ i : Fin (n + 1), coordsWeight _ i ≤ _
    rw [sum_coordsWeight]
    simp only [cutDegree, le_add_iff_val, Fin.val_zero, Fin.val_last]
    rcases eq_or_ne (k : ℕ) 0 with hk | hk
    · have := hspread (0 + k) (Fin.last (n + 1) + k)
      simp only [hk, if_pos (show 0 + 0 < n + 2 by omega), if_pos (show n + 1 + 0 < n + 2 by omega)]
      linarith
    · have := hanti (Fin.last (n + 1) + k) (0 + k) (by
        rw [zero_add, Fin.le_def, Fin.val_add_eq_ite]
        simp only [Fin.val_last]
        split_ifs <;> omega)
      simp only [if_pos (show 0 + (k : ℕ) < n + 2 by omega),
        if_neg (show ¬(n + 1 + (k : ℕ) < n + 2) by omega)]
      linarith

/-- The two cuts of opposite rotations add up to a constant. -/
theorem cutDegree_add_cutDegree_neg (k a : Fin (n + 2)) :
    cutDegree k a + cutDegree (-k) (a - k) = if k = 0 then 2 else 1 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [cutDegree]
  have hk' : (k : ℕ) ≠ 0 := Fin.val_ne_zero_iff.2 hk
  rw [if_neg hk]
  simp only [cutDegree, Fin.le_def, Fin.val_neg, if_neg hk]
  rcases lt_or_ge (a : ℕ) k with h | h
  · have hv : ((a - k : Fin (n + 2)) : ℕ) = n + 2 + a - k := by
      rw [Fin.coe_sub_iff_lt.2 h]
    rw [hv, if_neg (by omega), if_pos (by omega)]
    rfl
  · have hv : ((a - k : Fin (n + 2)) : ℕ) = a - k := Fin.coe_sub_iff_le.2 h
    rw [hv, if_pos h, if_neg (by omega)]
    rfl

/-- **Opposite rotations undo one another.** -/
theorem rotateWeight_neg_rotateWeight (k : Fin (n + 2)) (w : Fin (n + 1) → ℤ) :
    rotateWeight K (-k) (rotateWeight K k w) = w := by
  conv_rhs => rw [← coordsWeight_weightCoords w]
  refine coordsWeight_eq_of_eq_add (c := (K : ℤ) * (if k = 0 then 2 else 1) -
    (weightCoords w (Fin.last (n + 1) + k) + K * cutDegree k (Fin.last (n + 1) + k)))
    fun a => ?_
  have h := cutDegree_add_cutDegree_neg k a
  rw [rotateWeight, weightCoords_coordsWeight, ← sub_eq_add_neg, sub_add_cancel]
  linear_combination (K : ℤ) * h

/-- The weights of the vector representation are those of the coordinate vectors. -/
theorem boxShift_eq_coordsWeight (j : Fin (n + 2)) :
    boxShift (n + 2) j = coordsWeight fun a => if a = j then 1 else 0 := by
  funext i
  simp [boxShift, coordsWeight, Fin.ext_iff]

/-- **Rotations move the vectors of the vector representation.** -/
theorem rotateWeight_add_boxShift (k j : Fin (n + 2)) (w : Fin (n + 1) → ℤ) :
    rotateWeight K k (fun i => w i + boxShift (n + 2) j i) =
      fun i => rotateWeight K k w i + boxShift (n + 2) (j - k) i := by
  have hl : (fun i : Fin (n + 1) => w i + boxShift (n + 2) j i) =
      coordsWeight fun a => weightCoords w a + if a = j then 1 else 0 := by
    funext i
    rw [boxShift_eq_coordsWeight]
    conv_lhs => rw [← coordsWeight_weightCoords w]
    simp only [coordsWeight]
    ring
  funext i
  rw [hl, boxShift_eq_coordsWeight]
  simp only [rotateWeight, coordsWeight, weightCoords_coordsWeight, eq_sub_iff_add_eq]
  ring

end FarTopology.ConformalBlocks

end
