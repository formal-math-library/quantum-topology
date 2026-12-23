import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.DrawnBraid
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.HandleArc
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.SurgeryPlaces

/-!
# The lanes of a drawn closed braid

The strands of a closed braid, drawn straight at the letters and lifted over the handles, on the
places of the code of surgery on the braid read from the other side: at each step a strand goes
from a place to the next one, along the straight lane between the two.

## Main definitions

* `Canon.SurgeryDiagram.strandsOf`: the drawn closed braid, lifted over the handles;
* `Canon.SurgeryDiagram.placeAt`: the place of a strand at each step.

## Main results

* `Canon.SurgeryDiagram.placeAt_add_one`: the next place is given by `BraidSurgery.flow`;
* `Canon.SurgeryDiagram.strandsOf_point`: the lane of one step.
-/

noncomputable section

open Real (smoothTransition)
open Set
open scoped ContDiff

namespace Canon.SurgeryDiagram

open BraidGroup BraidWord

/-- The size of a handle, in steps of the braid. -/
def handleScale : ℝ := 1 / 64

/-- The lift of the strand over a handle during its step. -/
def laneHeight (u : ℝ) : ℝ := handleScale * overHeight ((u - 1 / 2) / handleScale)

theorem isLift_laneHeight : IsLift laneHeight where
  contDiff := contDiff_const.mul (contDiff_overHeight.comp (by fun_prop))
  nonneg u := mul_nonneg (by norm_num [handleScale]) (overHeight_nonneg _)
  pos_half := by
    have h := three_halves_le_overLevel ((0 : ℝ) ^ 2)
    refine mul_pos (by norm_num [handleScale]) ?_
    rw [sub_self, zero_div, overHeight, zero_pow two_ne_zero] at *
    linarith
  eq_zero u hu := by
    refine mul_eq_zero_of_right _ (overHeight_eq_zero ?_)
    rw [handleScale]
    rcases hu with hu | hu <;> nlinarith

/-- The step is near its middle value only near the middle. -/
theorem abs_sub_half_lt_of_diagStep {u : ℝ} (h : |diagStep u - 1 / 2| < 1 / 8) :
    |u - 1 / 2| < 1 / 8 := by
  have e : Real.exp (-(3 / 8)⁻¹) * (5 / 3) ≤ Real.exp (-(5 / 8)⁻¹) := by
    rw [show -((5 : ℝ) / 8)⁻¹ = -(3 / 8)⁻¹ + 16 / 15 by norm_num, Real.exp_add]
    nlinarith [Real.add_one_le_exp (16 / 15 : ℝ), Real.exp_pos (-(3 / 8 : ℝ)⁻¹)]
  have hlo : smoothTransition (3 / 8) ≤ 3 / 8 := by
    rw [smoothTransition, div_le_iff₀ (smoothTransition.pos_denom _)]
    norm_num [expNegInvGlue] at e ⊢
    linarith
  have hhi : 5 / 8 ≤ smoothTransition (5 / 8) := by
    rw [smoothTransition, le_div_iff₀ (smoothTransition.pos_denom _)]
    norm_num [expNegInvGlue] at e ⊢
    linarith
  obtain ⟨hw₀, hw₁⟩ : stepWindow u ∈ Icc (0 : ℝ) 1 :=
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  rw [abs_lt] at h ⊢
  constructor
  · by_contra! hu
    have := smoothTransition.monotone (show u ≤ 3 / 8 by linarith)
    unfold diagStep at h
    nlinarith [mul_nonneg hw₀ (show (0 : ℝ) ≤ 3 / 8 - u by linarith),
      mul_nonneg (sub_nonneg.2 hw₁) (show 0 ≤ 3 / 8 - smoothTransition u by linarith)]
  · by_contra! hu
    have := smoothTransition.monotone (show 5 / 8 ≤ u by linarith)
    unfold diagStep at h
    nlinarith [mul_nonneg hw₀ (show (0 : ℝ) ≤ u - 5 / 8 by linarith),
      mul_nonneg (sub_nonneg.2 hw₁) (show 0 ≤ smoothTransition u - 5 / 8 by linarith)]

variable {n : ℕ} (w : BraidWord (n + 1))

/-- The word read from the other side, on which the code is. -/
abbrev codeWord : BraidWord (n + 1) := w.map (Prod.map Fin.rev _root_.id)

theorem length_codeWord : (codeWord w).length = w.length := List.length_map _

theorem placeBefore_succ {m : ℕ} : ∀ (w : BraidWord m) (k : Fin w.length) (p : Fin m),
    placeBefore w (k + 1) p =
      Equiv.swap (left (w.get k).1) (right (w.get k).1) (placeBefore w k p)
  | [], k, _ => k.elim0
  | l :: w, ⟨0, _⟩, p => by simp [placeBefore_cons, placeBefore_zero]
  | l :: w, ⟨k + 1, hk⟩, p => by
    have h := placeBefore_succ w ⟨k, by simpa using hk⟩ (Equiv.swap (left l.1) (right l.1) p)
    simpa [placeBefore_cons] using h

theorem placeBefore_length {m : ℕ} (w : BraidWord m) :
    placeBefore w w.length = Layer.bottom (Layer.ofWord w) := by
  simp [placeBefore]

theorem val_finRotate {m : ℕ} (i : Fin m) : (finRotate m i : ℕ) = (i + 1) % m := by
  have := i.neZero
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

theorem exchange_rev (t : Fin w.length) (x : Fin (n + 1)) :
    BraidSurgery.exchange (codeWord w) (t.cast (length_codeWord w).symm) x.rev =
      (Equiv.swap (left (w.get t).1) (right (w.get t).1) x).rev := by
  simp only [BraidSurgery.exchange, List.get_eq_getElem, Fin.val_cast, List.getElem_map,
    Prod.map_fst]
  rw [← Fin.rev_injective.swap_apply, Equiv.swap_comm]
  congr 2 <;> · apply Fin.ext; simp [left, right] <;> omega

variable [NeZero w.length]

/-- The drawn closed braid, lifted over the handles, in turns. -/
def strandsOf : StrandSystem (n + 1) :=
  (drawnTrack isLift_laneHeight w).close w.length le_rfl
    (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _)))

/-- The number of the letter of a step, counted round the closed braid. -/
def stepIndex (k : ℤ) : Fin w.length :=
  ⟨(k % w.length).toNat, by
    have h0 : (0 : ℤ) < w.length := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have := Int.emod_lt_of_pos k h0
    omega⟩

/-- The place of the strand from `p` before the step `k`, on the word read from the other side. -/
def placeAt (p : Fin (n + 1)) (k : ℤ) : BraidSurgery.Place (codeWord w) :=
  ((stepIndex w k).cast (length_codeWord w).symm,
    (placeBefore w (stepIndex w k) (((strandsOf w).perm ^ (k / w.length)) p)).rev)

theorem val_stepIndex (k : ℤ) : ((stepIndex w k : ℕ) : ℤ) = k % w.length :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast NeZero.ne w.length))

theorem placeAt_zero (p : Fin (n + 1)) :
    placeAt w p 0 = (⟨0, by simp [Nat.pos_of_ne_zero (NeZero.ne w.length)]⟩, p.rev) := by
  have h : (stepIndex w 0 : ℕ) = 0 := by simp [stepIndex]
  simp [placeAt, h, placeBefore_zero, Fin.ext_iff]

/-- The next place is that of the flow. -/
theorem placeAt_add_one (p : Fin (n + 1)) (k : ℤ) :
    placeAt w p (k + 1) = BraidSurgery.flow (codeWord w) (placeAt w p k) := by
  have hL : 0 < w.length := Nat.pos_of_ne_zero (NeZero.ne _)
  have hk := val_stepIndex w k
  have hk1 := val_stepIndex w (k + 1)
  have hmod := Int.emod_add_mul_ediv k w.length
  set r := stepIndex w k with hr
  have hflow : BraidSurgery.flow (codeWord w) (placeAt w p k) =
      (finRotate _ (r.cast (length_codeWord w).symm),
        (placeBefore w (r + 1) (((strandsOf w).perm ^ (k / w.length)) p)).rev) := by
    rw [placeBefore_succ w r, ← exchange_rev]
    simp [BraidSurgery.flow, placeAt, hr]
  rw [hflow, placeAt]
  rcases Nat.lt_or_eq_of_le (show (r : ℕ) + 1 ≤ w.length from r.2) with h | h
  · have he : ((k + 1) % w.length : ℤ) = ((r : ℕ) + 1 : ℕ) ∧
        (k + 1) / w.length = k / w.length :=
      ((Int.ediv_emod_unique (by exact_mod_cast hL)).2
        ⟨by push_cast; linarith, by omega, by exact_mod_cast h⟩).symm
    have hi : (stepIndex w (k + 1) : ℕ) = r + 1 := by exact_mod_cast hk1.trans he.1
    rw [hi, he.2]
    refine Prod.ext (Fin.ext ?_) rfl
    simp only [Fin.val_cast, val_finRotate, hi, length_codeWord]
    exact (Nat.mod_eq_of_lt h).symm
  · have he : ((k + 1) % w.length : ℤ) = 0 ∧ (k + 1) / w.length = k / w.length + 1 :=
      ((Int.ediv_emod_unique (by exact_mod_cast hL)).2
        ⟨by nlinarith, le_rfl, by exact_mod_cast hL⟩).symm
    have hi : (stepIndex w (k + 1) : ℕ) = 0 := by exact_mod_cast hk1.trans he.1
    rw [hi, he.2, h, placeBefore_length, placeBefore_zero, Equiv.Perm.one_apply]
    refine Prod.ext (Fin.ext ?_) ?_
    · simp only [Fin.val_cast, val_finRotate, hi, length_codeWord, h, Nat.mod_self]
    · refine congrArg Fin.rev ?_
      rw [show k / (w.length : ℤ) + 1 = 1 + k / w.length from add_comm _ _, zpow_one_add,
        Equiv.Perm.mul_apply]
      rfl

/-- Every place is on a strand. -/
theorem exists_placeAt (x : BraidSurgery.Place (codeWord w)) :
    ∃ p, placeAt w p (x.1 : ℕ) = x := by
  have ht : (x.1 : ℕ) < w.length := by simpa [length_codeWord] using x.1.2
  refine ⟨(placeBefore w x.1).symm x.2.rev, ?_⟩
  have hi : (stepIndex w (x.1 : ℕ) : ℕ) = x.1 := by
    have h := val_stepIndex w (x.1 : ℕ)
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ht)] at h
    exact_mod_cast h
  simp [placeAt, hi, Int.ediv_eq_zero_of_lt, ht, Prod.ext_iff, Fin.ext_iff]

/-- The position across the plane in a step from the position `q` to `q'`. -/
def laneX (q q' : Fin (n + 1)) (u : ℝ) : ℝ :=
  ((n : ℝ) + 1 - (q : ℕ)) + (((q : ℕ) : ℝ) - (q' : ℕ)) * diagStep u

/-- The lane of one step. -/
theorem strandsOf_point (p : Fin (n + 1)) (k : ℤ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (strandsOf w).point p ((k + u) / w.length) =
      (laneX (placeAt w p k).2 (placeAt w p (k + 1)).2 u,
        if (placeAt w p k).2 = BraidSurgery.overPos (codeWord w) (placeAt w p k).1 then
          laneHeight u else 0) := by
  set f : ℝ → ℝ × ℝ := fun u => (laneX (placeAt w p k).2 (placeAt w p (k + 1)).2 u,
    if (placeAt w p k).2 = BraidSurgery.overPos (codeWord w) (placeAt w p k).1 then
      laneHeight u else 0) with hf
  have hc : Continuous f := by
    refine Continuous.prodMk ?_ ?_
    · exact continuous_const.add (continuous_const.mul contDiff_diagStep.continuous)
    · split_ifs
      · exact isLift_laneHeight.contDiff.continuous
      · exact continuous_const
  refine Set.EqOn.closure (f := fun u => (strandsOf w).point p ((k + u) / w.length)) (g := f)
    (s := Ico 0 1) (fun u hu => ?_) (((strandsOf w).contDiff p).continuous.comp (by fun_prop)) hc
    (by rwa [closure_Ico (by norm_num)])
  have hL : (0 : ℝ) < w.length := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hmod : (((stepIndex w k : ℕ) : ℝ)) + w.length * (k / w.length : ℤ) = (k : ℝ) := by
    have := Int.emod_add_mul_ediv k w.length
    rw [← val_stepIndex] at this
    exact_mod_cast this
  set r := stepIndex w k with hr
  have hr1 : ((r : ℕ) : ℝ) + 1 ≤ w.length := by exact_mod_cast r.2
  have hfl : ⌊((k : ℝ) + u) / w.length⌋ = k / w.length := by
    rw [Int.floor_eq_iff, le_div_iff₀ hL, div_lt_iff₀ hL]
    constructor <;> nlinarith [hu.1, hu.2, (Nat.cast_nonneg (r : ℕ) : (0 : ℝ) ≤ _)]
  have hfr : Int.fract (((k : ℝ) + u) / w.length) * w.length = (r : ℕ) + u := by
    rw [← Int.self_sub_floor, hfl, sub_mul, div_mul_cancel₀ _ hL.ne']
    linarith
  set P := ((strandsOf w).perm ^ (k / w.length)) p with hP
  have hmem : ((r : ℕ) : ℝ) + u ∈ Icc ((r : ℕ) : ℝ) ((r : ℕ) + 1) :=
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  show (drawnX w (((strandsOf w).perm ^ ⌊_⌋) p) (Int.fract _ * w.length),
    drawnZ laneHeight w (((strandsOf w).perm ^ ⌊_⌋) p) (Int.fract _ * w.length)) = f u
  rw [hfl, hfr, drawnX_layer w r P hmem, drawnZ_layer isLift_laneHeight w r P hmem, hf,
    placeAt_add_one]
  simp only [BraidSurgery.flow, placeAt, ← hr, ← hP, Equiv.trans_apply, add_sub_cancel_left]
  refine Prod.ext ?_ ?_
  · simp only [laneX, Equiv.prodCongr_apply, Prod.map_snd, Equiv.refl_apply,
      Equiv.sigmaEquivProd_apply, Equiv.sigmaEquivProd_symm_apply, Equiv.sigmaCongrRight_apply,
      exchange_rev, Fin.val_rev]
    simp only [Nat.add_sub_add_right, Nat.cast_sub (Fin.is_le _)]
    ring
  · show (if placeBefore w r P = frontPos (w.get r) then _ else _) = ite _ _ _
    congr 1
    refine propext ?_
    rw [Fin.rev_eq_iff]
    simp only [BraidSurgery.overPos, frontPos, List.get_eq_getElem, Fin.val_cast,
      List.getElem_map, Prod.map_fst, Prod.map_snd, id_eq]
    cases (w[(r : ℕ)]).2 <;> simp [left, right, Fin.ext_iff] <;> omega

end Canon.SurgeryDiagram
