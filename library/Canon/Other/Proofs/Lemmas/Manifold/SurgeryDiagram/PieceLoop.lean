import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.CapCurve
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.HandleStrip
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.PieceSteps
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# The circle along both sides of a piece

In the strip: from the tunnel where a piece begins along its left side, round the hole of the
tunnel where it stops, back along its right side and round the hole of the first tunnel. The
parameter is in units of the size of a handle.

## Main definitions

* `Canon.SurgeryDiagram.pieceLoop`: the circle.

## Main results

* `Canon.SurgeryDiagram.pieceLoop_cases`: the four stretches;
* `Canon.SurgeryDiagram.contDiff_pieceLoop`.
-/

noncomputable section

open Set
open scoped ContDiff Topology

namespace Canon.SurgeryDiagram

open BraidSurgery (tunnel pieceSteps stop overPos)

variable {n : ℕ} (w : BraidWord (n + 1)) [NeZero w.length]

/-- The strand through a place. -/
def strandAt (x : BraidSurgery.Place (codeWord w)) : Fin (n + 1) := (exists_placeAt w x).choose

theorem placeAt_strandAt (x : BraidSurgery.Place (codeWord w)) :
    placeAt w (strandAt w x) (x.1 : ℕ) = x := (exists_placeAt w x).choose_spec

/-- Along a strand the places are those of the flow. -/
theorem placeAt_strandAt_add (x : BraidSurgery.Place (codeWord w)) (j : ℕ) :
    placeAt w (strandAt w x) ((x.1 : ℕ) + (j : ℤ)) = (BraidSurgery.flow (codeWord w) ^ j) x := by
  induction j with
  | zero => simpa using placeAt_strandAt w x
  | succ j ih =>
    rw [Nat.cast_succ, ← add_assoc, placeAt_add_one, ih, pow_succ', Equiv.Perm.mul_apply]

variable (t : Fin (codeWord w).length)

/-- The strand of a piece. -/
def pieceStrand : Fin (n + 1) := strandAt w (tunnel (codeWord w) t)

theorem placeAt_pieceStrand (j : ℕ) :
    placeAt w (pieceStrand w t) ((t : ℕ) + (j : ℤ)) =
      (BraidSurgery.flow (codeWord w) ^ j) (tunnel (codeWord w) t) :=
  placeAt_strandAt_add w (tunnel (codeWord w) t) j

theorem codeStep_stop :
    codeStep w ((t : ℕ) + (pieceSteps (codeWord w) t : ℤ)) = stop (codeWord w) t := by
  rw [← placeAt_fst w (pieceStrand w t), placeAt_pieceStrand,
    BraidSurgery.flow_pow_pieceSteps]
  rfl

/-- A line along the piece, by the distance from its beginning. -/
def pieceSide (σ τ : ℝ) : ℝ × ℝ × ℝ :=
  ((t : ℕ) + 1 / 2 + handleScale * τ,
    ((strandsOf w).point (pieceStrand w t) (((t : ℕ) + 1 / 2 + handleScale * τ) / w.length)).1 +
      σ * (handleScale / 4), 0)

/-- The sign at the first tunnel. -/
def startSign : ℝ := handleSign (codeWord w) t

/-- The sign at the last tunnel. -/
def stopSign : ℝ := handleSign (codeWord w) (stop (codeWord w) t)

/-- The distance between the tunnels. -/
def pieceSpan : ℝ := 64 * pieceSteps (codeWord w) t

/-- The parameter at the middle of the turn at the last tunnel. -/
def stopParam : ℝ := pieceSpan w t - 2 + (stopSign w t - startSign w t) / 8

/-- The period of the circle. -/
def piecePeriod : ℝ := 2 * pieceSpan w t - 4

/-- Round the hole at the beginning. -/
def capStart (r : ℝ) : ℝ × ℝ × ℝ :=
  toStrip w (t : ℕ) (capCurve (-startSign w t) (startSign w t * r))

/-- Round the hole at the end. -/
def capStop (r : ℝ) : ℝ × ℝ × ℝ :=
  toStrip w ((t : ℕ) + (pieceSteps (codeWord w) t : ℤ))
    (capCurve (stopSign w t) (-(stopSign w t * (r - stopParam w t))))

/-- The distance from the beginning on the way forth. -/
def forthTime (r : ℝ) : ℝ := r + 1 + startSign w t / 8

/-- The distance from the beginning on the way back. -/
def backTime (r : ℝ) : ℝ := pieceSpan w t - stopSign w t / 8 - (r - stopParam w t) - 1

omit [NeZero w.length] in
theorem sixtyFour_le_pieceSpan : 64 ≤ pieceSpan w t := by
  have : (1 : ℝ) ≤ pieceSteps (codeWord w) t := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  rw [pieceSpan]
  linarith

omit [NeZero w.length] in
theorem sign_bounds : |startSign w t| ≤ 1 ∧ |stopSign w t| ≤ 1 :=
  ⟨(abs_handleSign _ _).le, (abs_handleSign _ _).le⟩

omit [NeZero w.length] in
theorem piecePeriod_pos : 0 < piecePeriod w t := by
  have := sixtyFour_le_pieceSpan w t
  unfold piecePeriod
  linarith

/-- One period of the circle. -/
def pieceBody (r : ℝ) : ℝ × ℝ × ℝ :=
  if r ≤ 3 then capStart w t r
  else if r < stopParam w t - 3 then pieceSide w t 1 (forthTime w t r)
  else if r ≤ stopParam w t + 3 then capStop w t r
  else pieceSide w t (-1) (backTime w t r)

/-- The circle along both sides of a piece. -/
def pieceLoop (r : ℝ) : ℝ × ℝ × ℝ :=
  pieceBody w t (toIcoMod (piecePeriod_pos w t) (-3) r)

theorem periodic_pieceLoop : Function.Periodic (pieceLoop w t) (piecePeriod w t) := fun r => by
  rw [pieceLoop, pieceLoop, toIcoMod_add_right]

/-- A point of a straight stretch of a turn is on the line along the strand over. -/
theorem toStrip_overSide {p : Fin (n + 1)} {k : ℤ}
    (hk : (placeAt w p k).2 = overPos (codeWord w) (codeStep w k)) {X W τ : ℝ}
    (hτ : X - handleSign (codeWord w) (codeStep w k) * W = τ) (h8 : |τ| ≤ 8) :
    toStrip w k (X, W, 0) = ((k : ℝ) + 1 / 2 + handleScale * τ,
      ((strandsOf w).point p (((k : ℝ) + 1 / 2 + handleScale * τ) / w.length)).1 +
        2 * handleScale * (handleSign (codeWord w) (codeStep w k) * X), 0) := by
  have hb : |handleScale * τ| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < handleScale by norm_num [handleScale]), handleScale]
    linarith
  rw [add_assoc (k : ℝ), strandsOf_laneOf w p k ⟨by linarith [(abs_le.1 hb).1],
    by linarith [(abs_le.1 hb).2]⟩, hk, laneX_overPos,
    diagStep_eq_self (by rwa [add_sub_cancel_left]), ← hτ]
  simp only [toStrip, mul_zero, Prod.mk.injEq, and_true]
  refine ⟨by ring, ?_⟩
  linear_combination (-handleScale * W) * handleSign_sq (codeWord w) (codeStep w k)

theorem capStart_eq_side {r : ℝ} (h1 : 1 ≤ |r|) (h6 : |r| ≤ 6) :
    capStart w t r = if 0 ≤ r then pieceSide w t 1 (forthTime w t r)
      else pieceSide w t (-1) (1 - r - startSign w t / 8) := by
  have hk : (placeAt w (pieceStrand w t) ((t : ℕ) : ℤ)).2 =
      overPos (codeWord w) (codeStep w ((t : ℕ) : ℤ)) := by
    have := placeAt_pieceStrand w t 0
    simp only [Nat.cast_zero, add_zero, pow_zero, Equiv.Perm.one_apply] at this
    rw [this, codeStep_natCast]
    rfl
  have hε := handleSign_sq (codeWord w) t
  have hεa := abs_handleSign (codeWord w) t
  have he : |startSign w t * r| = |r| := by rw [startSign, abs_mul, hεa, one_mul]
  rw [capStart, capCurve_of_one_le (by rw [he]; exact h1), he]
  simp only [startSign] at *
  rcases le_or_gt 0 r with hr | hr
  · rw [abs_of_nonneg hr] at h1 h6
    rw [if_pos hr, toStrip_overSide w hk (τ := forthTime w t r) ?_ ?_, pieceSide, codeStep_natCast]
    · simp only [forthTime, startSign, Int.cast_natCast, Prod.mk.injEq, and_true,
        true_and]
      unfold handleSign
      split_ifs <;> norm_num <;> linarith
    · simp only [codeStep_natCast, forthTime, startSign, abs_of_nonneg hr]
      unfold handleSign
      split_ifs <;> norm_num <;> linarith
    · have := abs_le.1 hεa.le
      simp only [forthTime, startSign, abs_le]
      constructor <;> linarith
  · rw [abs_of_neg hr] at h1 h6
    rw [if_neg hr.not_ge, toStrip_overSide w hk (τ := 1 - r - handleSign (codeWord w) t / 8) ?_ ?_,
      pieceSide, codeStep_natCast]
    · simp only [Int.cast_natCast, Prod.mk.injEq, and_true, true_and]
      unfold handleSign
      split_ifs <;> norm_num <;> linarith
    · rw [codeStep_natCast, abs_of_neg hr]
      unfold handleSign
      split_ifs <;> norm_num <;> linarith
    · have := abs_le.1 hεa.le
      rw [abs_le]
      constructor <;> linarith

theorem capStop_eq_side {r : ℝ} (h1 : 1 ≤ |r - stopParam w t|) (h6 : |r - stopParam w t| ≤ 6) :
    capStop w t r = if r ≤ stopParam w t then pieceSide w t 1 (forthTime w t r)
      else pieceSide w t (-1) (backTime w t r) := by
  set k : ℤ := (t : ℕ) + (pieceSteps (codeWord w) t : ℤ) with hkdef
  have hk : (placeAt w (pieceStrand w t) k).2 = overPos (codeWord w) (codeStep w k) := by
    rw [hkdef, placeAt_pieceStrand, BraidSurgery.flow_pow_pieceSteps, codeStep_stop]
    rfl
  have hkc : (k : ℝ) = (t : ℕ) + (pieceSteps (codeWord w) t : ℕ) := by rw [hkdef]; push_cast; rfl
  have hc : codeStep w k = stop (codeWord w) t := codeStep_stop w t
  have hεa := abs_handleSign (codeWord w) (stop (codeWord w) t)
  set q := r - stopParam w t with hq
  have he : |(-(stopSign w t * q))| = |q| := by rw [stopSign, abs_neg, abs_mul, hεa, one_mul]
  have hscale : ∀ x : ℝ, handleScale * (pieceSpan w t + x) =
      (pieceSteps (codeWord w) t : ℕ) + handleScale * x := fun x => by
    rw [pieceSpan, handleScale]; ring
  rw [capStop, capCurve_of_one_le (by rw [he]; exact h1), he]
  rcases le_or_gt r (stopParam w t) with hr | hr
  · have hq0 : q ≤ 0 := by linarith
    rw [abs_of_nonpos hq0] at h1 h6
    rw [if_pos hr, toStrip_overSide w hk (τ := q - 1 + stopSign w t / 8) ?_ ?_, pieceSide,
      show forthTime w t r = pieceSpan w t + (q - 1 + stopSign w t / 8) by
        rw [hq, forthTime, stopParam]; ring, hscale, hkc, hc]
    · simp only [Prod.mk.injEq, and_true]
      refine ⟨by ring, ?_⟩
      rw [show ((t : ℕ) : ℝ) + (pieceSteps (codeWord w) t : ℕ) + 1 / 2 +
          handleScale * (q - 1 + stopSign w t / 8) = (t : ℕ) + 1 / 2 +
          ((pieceSteps (codeWord w) t : ℕ) + handleScale * (q - 1 + stopSign w t / 8)) by ring]
      unfold stopSign handleSign
      split_ifs <;> norm_num <;> linarith
    · rw [hc, abs_of_nonpos hq0]
      unfold stopSign handleSign
      split_ifs <;> norm_num <;> linarith
    · have := abs_le.1 hεa.le
      rw [stopSign, abs_le]
      constructor <;> linarith
  · have hq0 : 0 < q := by linarith
    rw [abs_of_pos hq0] at h1 h6
    rw [if_neg hr.not_ge, toStrip_overSide w hk (τ := -q - 1 - stopSign w t / 8) ?_ ?_, pieceSide,
      show backTime w t r = pieceSpan w t + (-q - 1 - stopSign w t / 8) by
        rw [hq, backTime]; ring, hscale, hkc, hc]
    · simp only [Prod.mk.injEq, and_true]
      refine ⟨by ring, ?_⟩
      rw [show ((t : ℕ) : ℝ) + (pieceSteps (codeWord w) t : ℕ) + 1 / 2 +
          handleScale * (-q - 1 - stopSign w t / 8) = (t : ℕ) + 1 / 2 +
          ((pieceSteps (codeWord w) t : ℕ) + handleScale * (-q - 1 - stopSign w t / 8)) by ring]
      unfold stopSign handleSign
      split_ifs <;> norm_num <;> linarith
    · rw [hc, abs_of_pos hq0]
      unfold stopSign handleSign
      split_ifs <;> norm_num <;> linarith
    · have := abs_le.1 hεa.le
      rw [stopSign, abs_le]
      constructor <;> linarith

omit [NeZero w.length] in
theorem backTime_add_piecePeriod (r : ℝ) :
    backTime w t (r + piecePeriod w t) = 1 - r - startSign w t / 8 := by
  rw [backTime, piecePeriod, stopParam]
  ring

/-- The four stretches of the circle, with overlaps. -/
theorem pieceLoop_cases (r : ℝ) :
    (r ∈ Ioo (-11 / 2 : ℝ) (11 / 2) → pieceLoop w t r = capStart w t r) ∧
      (r ∈ Ioo (2 : ℝ) (stopParam w t - 2) →
        pieceLoop w t r = pieceSide w t 1 (forthTime w t r)) ∧
      (r ∈ Ioo (stopParam w t - 11 / 2) (stopParam w t + 11 / 2) → pieceLoop w t r = capStop w t r) ∧
      (r ∈ Ioo (stopParam w t + 2) (piecePeriod w t - 2) →
        pieceLoop w t r = pieceSide w t (-1) (backTime w t r)) := by
  have hN := sixtyFour_le_pieceSpan w t
  obtain ⟨h0, h1⟩ := sign_bounds w t
  rw [abs_le] at h0 h1
  have hP : piecePeriod w t = 2 * pieceSpan w t - 4 := rfl
  have hR : stopParam w t = pieceSpan w t - 2 + (stopSign w t - startSign w t) / 8 := rfl
  have hmod : ∀ r ∈ Ico (-3 : ℝ) (piecePeriod w t - 3), pieceLoop w t r = pieceBody w t r :=
    fun r hr => by
      rw [pieceLoop, (toIcoMod_eq_self _).2 ⟨hr.1, by linarith [hr.2]⟩]
  have hlow : ∀ r ∈ Ioo (-11 / 2 : ℝ) (-3), pieceLoop w t r = capStart w t r := fun r hr => by
    have ha : |r| = -r := abs_of_neg (by linarith [hr.2])
    rw [← periodic_pieceLoop w t r, hmod _ ⟨by linarith [hr.1], by linarith [hr.2]⟩, pieceBody,
      if_neg (by linarith [hr.1]), if_neg (by linarith [hr.1]), if_neg (by linarith [hr.1]),
      backTime_add_piecePeriod, capStart_eq_side w t (by rw [ha]; linarith [hr.2])
        (by rw [ha]; linarith [hr.1]), if_neg (by linarith [hr.2])]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases lt_or_ge r (-3) with h' | h'
    · exact hlow r ⟨h.1, h'⟩
    rw [hmod r ⟨h', by linarith [h.2]⟩, pieceBody]
    split_ifs with a b
    · rfl
    · rw [capStart_eq_side w t (le_abs.2 (.inl (by linarith)))
        (abs_le.2 ⟨by linarith, by linarith [h.2]⟩), if_pos (by linarith)]
    all_goals linarith [h.2]
  · rw [hmod r ⟨by linarith [h.1], by linarith [h.2]⟩, pieceBody]
    split_ifs with a b c
    · rw [capStart_eq_side w t (le_abs.2 (.inl (by linarith [h.1])))
        (abs_le.2 ⟨by linarith [h.1], by linarith⟩), if_pos (by linarith [h.1])]
    · rfl
    · rw [capStop_eq_side w t (le_abs.2 (.inr (by linarith [h.2])))
        (abs_le.2 ⟨by linarith, by linarith⟩), if_pos (by linarith [h.2])]
    · linarith [h.2]
  · rw [hmod r ⟨by linarith [h.1], by linarith [h.2]⟩, pieceBody]
    split_ifs with a b c
    · linarith [h.1]
    · rw [capStop_eq_side w t (le_abs.2 (.inr (by linarith)))
        (abs_le.2 ⟨by linarith [h.1], by linarith⟩), if_pos (by linarith)]
    · rfl
    · rw [capStop_eq_side w t (le_abs.2 (.inl (by linarith)))
        (abs_le.2 ⟨by linarith, by linarith [h.2]⟩), if_neg (by linarith)]
  · rcases lt_or_ge r (piecePeriod w t - 3) with h' | h'
    · rw [hmod r ⟨by linarith [h.1], h'⟩, pieceBody]
      split_ifs with a b c
      · linarith [h.1]
      · linarith [h.1]
      · rw [capStop_eq_side w t (le_abs.2 (.inl (by linarith [h.1])))
          (abs_le.2 ⟨by linarith, by linarith⟩), if_neg (by linarith [h.1])]
      · rfl
    · have hr := periodic_pieceLoop w t (r - piecePeriod w t)
      rw [sub_add_cancel] at hr
      rw [hr, hmod _ ⟨by linarith, by linarith [h.2]⟩, pieceBody, if_pos (by linarith [h.2]),
        capStart_eq_side w t (le_abs.2 (.inr (by linarith [h.2])))
          (abs_le.2 ⟨by linarith, by linarith [h.2]⟩), if_neg (by linarith [h.2]),
        ← backTime_add_piecePeriod, sub_add_cancel]

theorem contDiff_pieceSide (σ : ℝ) : ContDiff ℝ ∞ (pieceSide w t σ) := by
  unfold pieceSide
  exact (contDiff_const.add (contDiff_const.mul contDiff_id)).prodMk
    ((((contDiff_fst.comp ((strandsOf w).contDiff (pieceStrand w t))).comp
      (by fun_prop : ContDiff ℝ ∞ fun τ : ℝ =>
        (((t : ℕ) : ℝ) + 1 / 2 + handleScale * τ) / w.length)).add contDiff_const).prodMk
      contDiff_const)

/-- Near each parameter the circle is one of its stretches. -/
theorem exists_stretch (r₀ : ℝ) :
    ∃ (m : ℤ) (g : ℝ → ℝ × ℝ × ℝ), (g = capStart w t ∨ g = capStop w t ∨
        g = (fun r => pieceSide w t 1 (forthTime w t r)) ∨
        g = fun r => pieceSide w t (-1) (backTime w t r)) ∧
      pieceLoop w t =ᶠ[𝓝 r₀] fun r => g (r - m * piecePeriod w t) := by
  set m := toIcoDiv (piecePeriod_pos w t) (-3) r₀
  have hs : r₀ - m * piecePeriod w t ∈ Ico (-3 : ℝ) (-3 + piecePeriod w t) := by
    have := toIcoMod_mem_Ico (piecePeriod_pos w t) (-3) r₀
    rwa [toIcoMod, zsmul_eq_mul] at this
  obtain ⟨g, hg, a, b, hs', he⟩ : ∃ g, (g = capStart w t ∨ g = capStop w t ∨
      g = (fun r => pieceSide w t 1 (forthTime w t r)) ∨
      g = fun r => pieceSide w t (-1) (backTime w t r)) ∧ ∃ a b,
        r₀ - m * piecePeriod w t ∈ Ioo a b ∧ ∀ r ∈ Ioo a b, pieceLoop w t r = g r := by
    have hN := sixtyFour_le_pieceSpan w t
    obtain ⟨h0, h1⟩ := sign_bounds w t
    rw [abs_le] at h0 h1
    have hP : piecePeriod w t = 2 * pieceSpan w t - 4 := rfl
    have hR : stopParam w t = pieceSpan w t - 2 + (stopSign w t - startSign w t) / 8 := rfl
    rcases lt_or_ge (r₀ - m * piecePeriod w t) 4 with h | h
    · exact ⟨_, .inl rfl, _, _, ⟨by linarith [hs.1], by linarith⟩,
        fun r hr => (pieceLoop_cases w t r).1 hr⟩
    rcases lt_or_ge (r₀ - m * piecePeriod w t) (stopParam w t - 3) with h' | h'
    · exact ⟨_, .inr (.inr (.inl rfl)), _, _, ⟨by linarith, by linarith⟩,
        fun r hr => (pieceLoop_cases w t r).2.1 hr⟩
    rcases lt_or_ge (r₀ - m * piecePeriod w t) (stopParam w t + 4) with h'' | h''
    · exact ⟨_, .inr (.inl rfl), _, _, ⟨by linarith, by linarith⟩,
        fun r hr => (pieceLoop_cases w t r).2.2.1 hr⟩
    · exact ⟨_, .inr (.inr (.inr rfl)), _, _, ⟨by linarith, by linarith [hs.2]⟩,
        fun r hr => (pieceLoop_cases w t r).2.2.2 hr⟩
  refine ⟨m, g, hg, ?_⟩
  filter_upwards [(continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
    (Ioo_mem_nhds hs'.1 hs'.2)] with r hr
  rw [← he (r - m * piecePeriod w t) hr, (periodic_pieceLoop w t).sub_int_mul_eq]

/-- The circle is smooth. -/
theorem contDiff_pieceLoop : ContDiff ℝ ∞ (pieceLoop w t) := by
  refine contDiff_iff_contDiffAt.2 fun r₀ => ?_
  obtain ⟨m, g, hg, he⟩ := exists_stretch w t r₀
  refine ContDiffAt.congr_of_eventuallyEq ?_ he
  refine (ContDiff.comp ?_ (contDiff_id.sub contDiff_const)).contDiffAt
  rcases hg with rfl | rfl | rfl | rfl
  · exact (contDiff_toStrip w _).comp ((contDiff_capCurve _).comp (by fun_prop))
  · exact (contDiff_toStrip w _).comp ((contDiff_capCurve _).comp (by fun_prop))
  · exact (contDiff_pieceSide w t 1).comp (by unfold forthTime; fun_prop)
  · exact (contDiff_pieceSide w t (-1)).comp (by unfold backTime; fun_prop)

end Canon.SurgeryDiagram
