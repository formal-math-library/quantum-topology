import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.Lanes

/-!
# Handles in the strip of a drawn closed braid

Strip coordinates `(τ, x, z)` are the step of the braid, the place across the plane and the height;
they go to space by the sweep with one turn for the length of the word. At each step a small box
carries handle coordinates `(X, W, H)`, the first axis along the strand that is under there and the
second along the strand that is over.

## Main definitions

* `Canon.SurgeryDiagram.stripPoint`: the point in space;
* `Canon.SurgeryDiagram.toStrip`: handle coordinates at a step, in the strip.

## Main results

* `Canon.SurgeryDiagram.laneX_overPos`, `Canon.SurgeryDiagram.laneX_underPos`: the two lanes at a
  letter;
* `Canon.SurgeryDiagram.abs_laneX_sub`: other lanes keep apart.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.SurgeryDiagram

open BraidSurgery (Place exchange overPos underPos)

variable {n : ℕ}

/-- Whether the strand from the lower left is over at a letter, as a sign. -/
def handleSign (v : BraidWord (n + 1)) (t : Fin v.length) : ℝ := if (v.get t).2 then 1 else -1

theorem handleSign_sq (v : BraidWord (n + 1)) (t : Fin v.length) : handleSign v t ^ 2 = 1 := by
  unfold handleSign
  split_ifs <;> norm_num

theorem abs_handleSign (v : BraidWord (n + 1)) (t : Fin v.length) : |handleSign v t| = 1 := by
  unfold handleSign
  split_ifs <;> norm_num

theorem handleSign_ne_zero (v : BraidWord (n + 1)) (t : Fin v.length) : handleSign v t ≠ 0 :=
  fun h => by simpa [h] using handleSign_sq v t

/-- The place across the plane of a crossing. -/
def letterMid (v : BraidWord (n + 1)) (t : Fin v.length) : ℝ :=
  (n : ℝ) + 1 / 2 - ((v.get t).1 : ℕ)

/-- The lane from a place to the next. -/
def laneOf (v : BraidWord (n + 1)) (t : Fin v.length) (q : Fin (n + 1)) (u : ℝ) : ℝ :=
  laneX q (exchange v t q) u

theorem laneX_overPos (v : BraidWord (n + 1)) (t : Fin v.length) (u : ℝ) :
    laneOf v t (overPos v t) u = letterMid v t - handleSign v t * (diagStep u - 1 / 2) := by
  unfold laneOf laneX exchange overPos handleSign letterMid
  cases (v.get t).2 <;> simp <;> ring

theorem laneX_underPos (v : BraidWord (n + 1)) (t : Fin v.length) (u : ℝ) :
    laneOf v t (underPos v t) u = letterMid v t + handleSign v t * (diagStep u - 1 / 2) := by
  unfold laneOf laneX exchange underPos handleSign letterMid
  cases (v.get t).2 <;> simp <;> ring

/-- A strand that does not cross stays away from the crossing. -/
theorem laneX_other {v : BraidWord (n + 1)} {t : Fin v.length} {q : Fin (n + 1)}
    (ho : q ≠ overPos v t) (hu : q ≠ underPos v t) (u : ℝ) :
    laneOf v t q u = (n : ℝ) + 1 - (q : ℕ) ∧ 3 / 2 ≤ |(n : ℝ) + 1 - (q : ℕ) - letterMid v t| := by
  have hq : (q : ℕ) ≠ ((v.get t).1 : ℕ) ∧ (q : ℕ) ≠ ((v.get t).1 : ℕ) + 1 := by
    revert ho hu
    unfold overPos underPos
    generalize v.get t = l
    rcases l with ⟨i, b⟩
    cases b <;> simp [Fin.ext_iff] <;> omega
  refine ⟨?_, ?_⟩
  · have he : exchange v t q = q :=
      Equiv.swap_apply_of_ne_of_ne (fun e => hq.1 (congrArg Fin.val e))
        fun e => hq.2 (congrArg Fin.val e)
    simp [laneOf, laneX, he]
  · set i : ℕ := ((v.get t).1 : ℕ) with hi
    have : (q : ℕ) + 1 ≤ i ∨ i + 2 ≤ (q : ℕ) := by omega
    rw [letterMid, ← hi, le_abs]
    rcases this with h | h
    · left
      have : ((q : ℕ) : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith
    · right
      have : (i : ℝ) + 2 ≤ (q : ℕ) := by exact_mod_cast h
      linarith

/-- Two lanes are near each other only near a crossing. -/
theorem abs_laneX_sub {v : BraidWord (n + 1)} {t : Fin v.length} {q q' : Fin (n + 1)}
    (hne : q ≠ q') {u : ℝ}
    (h : |laneOf v t q u - laneOf v t q' u| < 1 / 16) :
    |u - 1 / 2| < 1 / 32 ∧ (q = overPos v t ∧ q' = underPos v t ∨
      q = underPos v t ∧ q' = overPos v t) := by
  obtain ⟨hd₀, hd₁⟩ := diagStep_mem u
  have key : ∀ q : Fin (n + 1),
      ((q = overPos v t ∨ q = underPos v t) ∧ |laneOf v t q u - letterMid v t| ≤ 1 / 2) ∨
      (q ≠ overPos v t ∧ q ≠ underPos v t ∧ 3 / 2 ≤ |laneOf v t q u - letterMid v t| ∧
        laneOf v t q u = (n : ℝ) + 1 - (q : ℕ)) := fun q => by
    rcases eq_or_ne q (overPos v t) with rfl | ho
    · refine .inl ⟨.inl rfl, ?_⟩
      rw [laneX_overPos, sub_sub_cancel_left, abs_neg, abs_mul, abs_handleSign, one_mul, abs_le]
      constructor <;> linarith
    rcases eq_or_ne q (underPos v t) with rfl | hun
    · refine .inl ⟨.inr rfl, ?_⟩
      rw [laneX_underPos, add_sub_cancel_left, abs_mul, abs_handleSign, one_mul, abs_le]
      constructor <;> linarith
    obtain ⟨e, hb⟩ := laneX_other ho hun u
    exact .inr ⟨ho, hun, e ▸ hb, e⟩
  have tri := abs_sub_abs_le_abs_sub (laneOf v t q u - letterMid v t)
    (laneOf v t q' u - letterMid v t)
  have tri' := abs_sub_abs_le_abs_sub (laneOf v t q' u - letterMid v t)
    (laneOf v t q u - letterMid v t)
  rw [sub_sub_sub_cancel_right] at tri tri'
  rw [abs_sub_comm (laneOf v t q' u) (laneOf v t q u)] at tri'
  rcases key q with ⟨hq, hb⟩ | ⟨-, -, hb, e⟩ <;> rcases key q' with ⟨hq', hb'⟩ | ⟨-, -, hb', e'⟩
  · have hcr : q = overPos v t ∧ q' = underPos v t ∨ q = underPos v t ∧ q' = overPos v t := by
      rcases hq with rfl | rfl <;> rcases hq' with rfl | rfl <;> simp at hne ⊢
    have h2 : |2 * (diagStep u - 1 / 2)| < 1 / 16 := by
      set x := diagStep u - 1 / 2 with hx
      set ε := handleSign v t with hε
      rcases hcr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [laneX_overPos, laneX_underPos, ← hx, ← hε] at h <;> ring_nf at h ⊢ <;>
        simpa [abs_mul, hε, abs_handleSign] using h
    rw [abs_mul, abs_two] at h2
    have hu := abs_sub_half_lt_of_diagStep (u := u) (by linarith)
    rw [diagStep_eq_self hu.le] at h2
    exact ⟨by linarith, hcr⟩
  · linarith
  · linarith
  · rw [e, e'] at h
    refine absurd (Fin.ext ?_) hne
    rw [abs_lt] at h
    rcases lt_trichotomy (q : ℕ) q' with hl | hl | hl
    · have : ((q : ℕ) : ℝ) + 1 ≤ (q' : ℕ) := by exact_mod_cast hl
      linarith
    · exact hl
    · have : ((q' : ℕ) : ℝ) + 1 ≤ (q : ℕ) := by exact_mod_cast hl
      linarith

variable (w : BraidWord (n + 1))

/-- A point of the strip in space. -/
def stripPoint (P : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  StrandSystem.sweep (P.1 / w.length) P.2

theorem contDiff_stripPoint : ContDiff ℝ ∞ (stripPoint w) :=
  StrandSystem.contDiff_sweep (contDiff_fst.div_const _) contDiff_snd

variable [NeZero w.length]

/-- One point in space is one point of the strip up to turns. -/
theorem stripPoint_eq_iff {P Q : ℝ × ℝ × ℝ} :
    stripPoint w P = stripPoint w Q ↔ P.2 = Q.2 ∧ ∃ j : ℤ, Q.1 = P.1 + j * w.length := by
  have hL : (w.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  refine ⟨fun h => ?_, fun ⟨h, j, hj⟩ => ?_⟩
  · obtain ⟨h2, j, hj⟩ := StrandSystem.sweep_eq_sweep h
    refine ⟨h2, j, ?_⟩
    field_simp at hj
    linarith
  · rw [stripPoint, stripPoint, h, hj, add_div, mul_div_cancel_right₀ _ hL,
      StrandSystem.sweep_add_int]

/-- The letter of a step, on the word read from the other side. -/
def codeStep (k : ℤ) : Fin (codeWord w).length :=
  (stepIndex w k).cast (length_codeWord w).symm

theorem placeAt_fst (p : Fin (n + 1)) (k : ℤ) : (placeAt w p k).1 = codeStep w k := rfl

theorem codeStep_add_mul (k j : ℤ) : codeStep w (k + j * w.length) = codeStep w k := by
  simp [codeStep, stepIndex]

theorem codeStep_natCast (t : Fin (codeWord w).length) : codeStep w (t : ℕ) = t := by
  have ht : (t : ℕ) < w.length := by simpa [length_codeWord] using t.2
  have h := val_stepIndex w (t : ℕ)
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ht)] at h
  exact Fin.ext (by simpa [codeStep] using (by exact_mod_cast h :
    (stepIndex w (t : ℕ) : ℕ) = t))

/-- The lane of one step. -/
theorem strandsOf_laneOf (p : Fin (n + 1)) (k : ℤ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (strandsOf w).point p ((k + u) / w.length) =
      (laneOf (codeWord w) (codeStep w k) (placeAt w p k).2 u,
        if (placeAt w p k).2 = overPos (codeWord w) (codeStep w k) then laneHeight u else 0) := by
  rw [strandsOf_point w p k hu, placeAt_add_one]
  rfl

/-- Handle coordinates at a step, in the strip. -/
def toStrip (k : ℤ) (P : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (k + 1 / 2 + handleScale * (P.1 - handleSign (codeWord w) (codeStep w k) * P.2.1),
    letterMid (codeWord w) (codeStep w k) +
      handleScale * (handleSign (codeWord w) (codeStep w k) * P.1 + P.2.1),
    handleScale * P.2.2)

theorem contDiff_toStrip (k : ℤ) : ContDiff ℝ ∞ (toStrip w k) := by
  unfold toStrip
  fun_prop

theorem toStrip_injective (k : ℤ) : Function.Injective (toStrip w k) := fun P Q h => by
  simp only [toStrip, handleScale, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hs := handleSign_sq (codeWord w) (codeStep w k)
  have e1 : P.1 - handleSign (codeWord w) (codeStep w k) * P.2.1 =
      Q.1 - handleSign (codeWord w) (codeStep w k) * Q.2.1 := by linarith
  have e2 : handleSign (codeWord w) (codeStep w k) * P.1 + P.2.1 =
      handleSign (codeWord w) (codeStep w k) * Q.1 + Q.2.1 := by linarith
  have hX : P.1 = Q.1 := by
    linear_combination (1 / 2 : ℝ) * e1 + handleSign (codeWord w) (codeStep w k) / 2 * e2 -
      (P.1 - Q.1) / 2 * hs
  exact Prod.ext hX (Prod.ext (by rw [hX] at e2; linarith) (by linarith))

/-- The places in the strip of a box of handle coordinates. -/
theorem abs_toStrip_sub_le (k : ℤ) {P : ℝ × ℝ × ℝ} {c : ℝ} (hP : |P.1| + |P.2.1| ≤ c) :
    |(toStrip w k P).1 - (k + 1 / 2)| ≤ handleScale * c ∧
      |(toStrip w k P).2.1 - letterMid (codeWord w) (codeStep w k)| ≤ handleScale * c := by
  have hs := abs_handleSign (codeWord w) (codeStep w k)
  simp only [toStrip, add_sub_cancel_left, abs_mul, abs_of_pos (show (0 : ℝ) < handleScale by
    norm_num [handleScale])]
  refine ⟨mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (by norm_num [handleScale]),
    mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (by norm_num [handleScale])⟩ <;>
    simpa [abs_mul, hs] using hP

end Canon.SurgeryDiagram
