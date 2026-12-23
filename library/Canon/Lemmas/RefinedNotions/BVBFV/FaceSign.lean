/-
The sign of the order of the points at a face in the bulk.
-/
import Canon.FieldTheory.BVBFV.GraphOrder
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ClusterFace
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ClusterStrata
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.SortingDeterminant
import Canon.Lemmas.FieldTheoryResults.BVBFV.Collapse.Sign

/-!
# The orientation of a face in the bulk

A face of the configuration space where bulk points come together is oriented by the order of the
points: the first point of the collapse stands for the point of collapse, and the others come first.

* `RefinedNotions.sign_points`: **the sign of the order of the coordinates** is that of this order.
-/

namespace RefinedNotions

open _root_.BVBFV

variable {n k m : ℕ}

/-- The sign of bringing numbers into another order is that of sorting the latter. -/
theorem reorderingSign_finRange (d : ℤ) {L : List (Fin k)} (h : (List.finRange k).Perm L) :
    reorderingSign (fun _ => d) (List.finRange k) L =
      sortingSign (keyed (fun _ => d) Fin.val L) := by
  classical
  have hL : L.Nodup := h.nodup_iff.1 (List.nodup_finRange k)
  have hi := FieldTheoryResults.BVBFV.pairwise_idxOf hL
  have e := sortingSign_perm (fun _ => d) (f := Fin.val) (g := fun a => L.idxOf a) h
    ((List.nodup_finRange k).map Fin.val_injective)
    ((h.map _).nodup_iff.2 (List.pairwise_map.2 (hi.imp ne_of_lt))) (hi.imp le_of_lt)
  rw [sortingSign_eq_one (l := keyed (fun _ => d) Fin.val (List.finRange k))
    (List.pairwise_map.2 ((List.pairwise_lt_finRange k).imp le_of_lt)), eq_comm,
    ← eq_inv_mul_iff_mul_eq, mul_one, Int.units_inv_eq_self] at e
  rw [e]
  unfold reorderingSign
  convert rfl

/-- The points of a cluster, the first one last, and then the other points. -/
theorem rotate_sort_append (T : InteriorStratum k) :
    T.1.sort.rotate 1 ++ T.1ᶜ.sort =
      T.points (Sum.inl 1) :: ((List.finRange _).map fun i => T.points (Sum.inl i.succ.succ)) ++
        T.points (Sum.inl 0) :: (List.finRange _).map fun i => T.points (Sum.inr i) := by
  rw [← Finset.listMap_orderEmbOfFin_finRange T.1 (Nat.sub_add_cancel T.2).symm,
    ← Finset.listMap_orderEmbOfFin_finRange T.1ᶜ rfl, List.finRange_succ, List.map_cons,
    List.rotate_cons_succ, List.rotate_zero, List.finRange_succ]
  simp [InteriorStratum.points, Function.comp_def]

/-- The order of the coordinates at a face, with the boundary points last. -/
theorem sortingSign_interiorClusterOrder {j o : ℕ} (σ : Fin (j + 2) ⊕ Fin o ≃ Fin k) :
    sortingSign (interiorClusterOrder (n := n) (m := m) σ) =
      (((o + 1) * (n + 1) + m * n : ℤ) * (j * (n + 1))).negOnePow *
        sortingSign (keyed (fun _ => (n : ℤ) + 1) Fin.val
          (σ (Sum.inl 1) :: ((List.finRange j).map fun i => σ (Sum.inl i.succ.succ)) ++
            σ (Sum.inl 0) :: (List.finRange o).map fun i => σ (Sum.inr i))) := by
  let a (x : Fin k) : ℤ × ℕ := ((n : ℤ) + 1, x.1)
  let A := (List.finRange o).map fun i => a (σ (Sum.inr i))
  let Y := (List.finRange m).map fun i => ((n : ℤ), k + i.1)
  let b := (List.finRange j).map fun i => a (σ (Sum.inl i.succ.succ))
  have hY : ∀ x : Fin k, ∀ y ∈ Y, (a x).2 < y.2 := fun x y hy => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    exact x.2.trans_le (Nat.le_add_right _ _)
  have e := sortingSign_swap_blocks [a (σ (Sum.inl 1))] (a (σ (Sum.inl 0)) :: (A ++ Y)) b [] (by
    intro x hx y hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    rcases List.mem_cons.1 hx with rfl | hx
    · simp [a, Fin.val_inj, Fin.ext_iff]
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
      simp [a, Fin.val_inj]
    · exact (hY _ x hx).ne)
  have eY := sortingSign_append ([a (σ (Sum.inl 1))] ++ b ++ a (σ (Sum.inl 0)) :: A) Y
  rw [crossParity_eq_zero (fun x hx y hy => by
      have : ∃ z, x = a z := by
        simp only [List.mem_append, List.mem_cons, List.mem_map, b, A, List.not_mem_nil] at hx
        aesop
      obtain ⟨z, rfl⟩ := this
      exact (hY z y hy).le), sortingSign_eq_one (l := Y) (List.pairwise_map.2
      ((List.pairwise_lt_finRange m).imp fun h => by simpa using h.le))] at eY
  have eD : degreeTotal (a (σ (Sum.inl 0)) :: (A ++ Y)) = (o + 1) * (n + 1) + m * n := by
    simp [degreeTotal, a, A, Y, Function.comp_def]
    ring
  have eb : degreeTotal b = j * (n + 1) := by simp [degreeTotal, a, b, Function.comp_def]
  rw [eD, eb] at e
  simp only [List.append_nil, mul_one, Int.negOnePow_zero] at e eY
  have e₁ : interiorClusterOrder (n := n) (m := m) σ =
      [a (σ (Sum.inl 1))] ++ (a (σ (Sum.inl 0)) :: (A ++ Y) ++ b) := by
    simp [interiorClusterOrder, a, A, Y, b]
  have e₂ : [a (σ (Sum.inl 1))] ++ (b ++ a (σ (Sum.inl 0)) :: (A ++ Y)) =
      [a (σ (Sum.inl 1))] ++ b ++ a (σ (Sum.inl 0)) :: A ++ Y := by simp
  rw [e₁, e, e₂, eY]
  simp [keyed, a, A, b, Function.comp_def]

/-- **The orientation of a face** where bulk points come together, by the order of the points. -/
theorem sign_points (T : InteriorStratum k) :
    (((((T.1ᶜ.card + 1) * (n + 1) + m * n) * ((T.1.card - 2) * (n + 1) + n) + n * m : ℕ) :
        ℤ).negOnePow * sortingSign (interiorClusterOrder (n := n) (m := m) T.points)) =
      reorderingSign (fun _ => (n : ℤ) + 1) (List.finRange k)
        (T.1.sort.rotate 1 ++ T.1ᶜ.sort) := by
  have hp : (List.finRange k).Perm (T.1.sort.rotate 1 ++ T.1ᶜ.sort) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_finRange k) ?_).2 fun a => ?_
    · refine List.nodup_append.2 ⟨List.nodup_rotate.2 (Finset.sort_nodup _ _),
        Finset.sort_nodup _ _, fun a ha b hb h => ?_⟩
      rw [List.mem_rotate, Finset.mem_sort] at ha
      rw [Finset.mem_sort, Finset.mem_compl] at hb
      exact hb (h ▸ ha)
    · simp [em]
  rw [reorderingSign_finRange _ hp, rotate_sort_append, sortingSign_interiorClusterOrder,
    ← mul_assoc, ← Int.negOnePow_add, Int.negOnePow_even, one_mul]
  obtain ⟨a, ha⟩ := Int.even_mul_succ_self n
  refine ⟨((T.1ᶜ.card + 1) * (n + 1) + m * n) * (((T.1.card - 2 : ℕ) : ℤ) * (n + 1)) +
    (T.1ᶜ.card + 1 + m) * a, ?_⟩
  push_cast
  linear_combination (T.1ᶜ.card + 1 + m : ℤ) * ha

end RefinedNotions
