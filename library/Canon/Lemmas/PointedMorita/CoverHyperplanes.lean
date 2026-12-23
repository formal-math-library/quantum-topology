import Canon.Lemmas.PointedMorita.ClosedCovers

/-!
# The number of hyperplanes of a cover

A cover of the axes of `ℝⁿ` by closed intervals determines at most as many hyperplanes in a
direction as there are pairs of neighbouring intervals, and exactly as many if all neighbours touch
without overlapping.

## Main results

* `FactorizationHomology.ClosedCover.card_hyperplanes_eq_iff`
* `FactorizationHomology.ClosedCover.hyperplanes_eq_singleton`: the hyperplane at which two halves
  of space meet.
-/

noncomputable section

namespace FactorizationHomology.ClosedCover

variable {n m : ℕ} (R : ClosedCover n m) (d : Fin n)

theorem card_hyperplanes :
    (R.hyperplanes d).card =
      ({j | R.left d (Fin.succ j) = R.right d (Fin.castSucc j)} : Finset (Fin _)).card := by
  refine Finset.card_image_of_injOn ?_
  have key {i j} (hi : R.left d (Fin.succ i) = R.right d (Fin.castSucc i))
      (hj : R.left d (Fin.succ j) = R.right d (Fin.castSucc j)) (h : i < j) :
      (R.left d i.succ).toReal < (R.left d j.succ).toReal := by
    have h₁ : R.left d i.succ < R.left d j.succ := (R.left_lt_right d i.succ).trans_le
      ((R.monotone_right d (Fin.succ_le_castSucc_iff.2 h)).trans hj.ge)
    have h₂ {k} (hk : R.left d (Fin.succ k) = R.right d (Fin.castSucc k)) :=
      EReal.coe_toReal ((R.left_lt_right d (Fin.succ k)).trans_le le_top).ne
        (hk ▸ bot_le.trans_lt (R.left_lt_right d _)).ne'
    rwa [← EReal.coe_lt_coe_iff, h₂ hi, h₂ hj]
  intro i hi j hj h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (key (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2 hij).ne
  · exact hij
  · exact absurd h (key (Finset.mem_filter.1 hj).2 (Finset.mem_filter.1 hi).2 hij).ne'

/-- A cover determines at most as many hyperplanes as its multi-index says. -/
theorem card_hyperplanes_le :
    (R.hyperplanes d).card ≤ (R.index (Fin.castAdd m d.castSucc)).len :=
  (R.card_hyperplanes d).trans_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin _))

/-- **A cover determines as many hyperplanes as its multi-index says if and only if all neighbouring
intervals touch without overlapping.** -/
theorem card_hyperplanes_eq_iff :
    (R.hyperplanes d).card = (R.index (Fin.castAdd m d.castSucc)).len ↔
      ∀ j, R.left d (Fin.succ j) = R.right d (Fin.castSucc j) := by
  rw [card_hyperplanes]
  refine (Eq.congr_right (Finset.card_fin _).symm).trans (Finset.card_filter_eq_iff.trans ?_)
  simp only [Finset.mem_univ, true_imp_iff]

variable {R d} in
/-- Two halves of an axis that touch at `a` determine the hyperplane with the coordinate `a`. -/
theorem hyperplanes_eq_singleton {a : ℝ} (h : (R.index (Fin.castAdd m d.castSucc)).len = 1)
    (h₁ : R.right d 0 = a) (h₂ : R.left d (Fin.last _) = a) : R.hyperplanes d = {a} := by
  have hj (j : Fin ((R.index (Fin.castAdd m d.castSucc)).len + 1)) : j = 0 ∨ j = Fin.last _ := by
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last]
    omega
  ext x
  rw [mem_hyperplanes, Finset.mem_singleton]
  constructor
  · intro h
    have h₃ := h 0
    have h₄ := h (Fin.last _)
    rw [R.left_zero, h₁, Set.mem_Ioo, and_iff_right (EReal.bot_lt_coe x), not_lt] at h₃
    rw [R.right_last, h₂, Set.mem_Ioo, and_iff_left (EReal.coe_lt_top x), not_lt] at h₄
    exact le_antisymm (EReal.coe_le_coe_iff.1 h₄) (EReal.coe_le_coe_iff.1 h₃)
  · rintro rfl j ⟨h₃, h₄⟩
    rcases hj j with rfl | rfl
    · exact (h₄.trans_eq h₁).false
    · exact (h₂.symm.trans_lt h₃).false

end FactorizationHomology.ClosedCover
