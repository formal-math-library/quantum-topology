import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.PieceLoop
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.Spots

/-!
# The spots of a piece

Every point of the circle along a piece is a spot which tells the piece and the parameter. Hence
the circle does not meet itself and circles of different pieces are disjoint.

## Main definitions

* `Canon.SurgeryDiagram.IsPieceSpot`: a spot on a piece at a parameter.

## Main results

* `Canon.SurgeryDiagram.exists_isPieceSpot`: every point of the circle is one;
* `Canon.SurgeryDiagram.IsPieceSpot.unique`: a spot is on one piece, at one parameter.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.SurgeryDiagram

open BraidSurgery (tunnel pieceSteps stop overPos underPos flow Role)

variable {n : ℕ} (w : BraidWord (n + 1)) [NeZero w.length]

/-- A step of a piece, with the time in it, beyond the first tunnel and before the last. -/
def IsPieceStep (t : Fin (codeWord w).length) (j : ℕ) (u : ℝ)
    (x : BraidSurgery.Place (codeWord w)) : Prop :=
  (flow (codeWord w) ^ j) (tunnel (codeWord w) t) = x ∧ (0 < j ∨ 1 / 2 < u) ∧
    (j < pieceSteps (codeWord w) t ∨ j = pieceSteps (codeWord w) t ∧ u < 1 / 2)

/-- The parameters of a line of a piece at a distance from its beginning. -/
def IsSideParam (t : Fin (codeWord w).length) (r : Role) (τ ρ : ℝ) : Prop :=
  r = .left ∧ forthTime w t ρ = τ ∨ r = .right ∧ backTime w t ρ = τ

/-- A spot on the circle of a piece at a parameter. -/
def IsPieceSpot (t : Fin (codeWord w).length) : Spot w → ℝ → Prop
  | .lane t' q r u, ρ =>
      ∃ j, IsPieceStep w t j u (t', q) ∧ IsSideParam w t r (64 * ((j : ℝ) + u) - 32) ρ
  | .handle t' r p, ρ =>
      r = some .new ∧ t' = t ∧ p = startSign w t * ρ ∨
      r = some .old ∧ t' = stop (codeWord w) t ∧ p = -(stopSign w t * (ρ - stopParam w t)) ∨
      ∃ j r', r = some r' ∧ 0 < j ∧ j < pieceSteps (codeWord w) t ∧
        (flow (codeWord w) ^ j) (tunnel (codeWord w) t) = (t', underPos (codeWord w) t') ∧
        IsSideParam w t r' (64 * (j : ℝ) + p - handleSign (codeWord w) t' * sideSign r' / 8) ρ

variable {w}

omit [NeZero w.length] in
theorem IsPieceStep.unique {t t' : Fin (codeWord w).length} {j j' : ℕ} {u : ℝ}
    {x : BraidSurgery.Place (codeWord w)} (h : IsPieceStep w t j u x)
    (h' : IsPieceStep w t' j' u x) : t = t' ∧ j = j' := by
  obtain ⟨e, h0, hK⟩ := h
  obtain ⟨e', h0', hK'⟩ := h'
  rcases hK with hK | ⟨rfl, hu⟩ <;> rcases hK' with hK' | ⟨rfl, hu'⟩
  · exact BraidSurgery.eq_of_flow_pow_eq _ hK hK' (e.trans e'.symm)
  · rw [← e, BraidSurgery.flow_pow_pieceSteps] at e'
    obtain ⟨-, rfl⟩ := BraidSurgery.eq_of_flow_pow_eq _ hK (j := j) (t' := stop _ t') (j' := 0)
      (Nat.succ_pos _) (by rw [← e']; rfl)
    rcases h0 with h0 | h0
    · exact absurd h0 (lt_irrefl 0)
    · linarith
  · rw [← e', BraidSurgery.flow_pow_pieceSteps] at e
    obtain ⟨-, rfl⟩ := BraidSurgery.eq_of_flow_pow_eq _ hK' (j := j') (t' := stop _ t) (j' := 0)
      (Nat.succ_pos _) (by rw [← e]; rfl)
    rcases h0' with h0' | h0'
    · exact absurd h0' (lt_irrefl 0)
    · linarith
  · rw [BraidSurgery.flow_pow_pieceSteps] at e e'
    obtain rfl := (BraidSurgery.bijective_stop _).1 (congrArg Prod.fst (e.trans e'.symm))
    exact ⟨rfl, rfl⟩

omit [NeZero w.length] in
theorem IsSideParam.unique {t : Fin (codeWord w).length} {r : Role} {τ ρ ρ' : ℝ}
    (h : IsSideParam w t r τ ρ) (h' : IsSideParam w t r τ ρ') : ρ = ρ' := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rcases h' with ⟨e, h'⟩ | ⟨e, h'⟩ <;>
    first | exact absurd e (by decide) | skip
  · unfold forthTime at *
    linarith
  · unfold backTime at *
    linarith

omit [NeZero w.length] in
/-- A spot is on one piece, at one parameter. -/
theorem IsPieceSpot.unique {t t' : Fin (codeWord w).length} {S : Spot w} {ρ ρ' : ℝ}
    (h : IsPieceSpot w t S ρ) (h' : IsPieceSpot w t' S ρ') : t = t' ∧ ρ = ρ' := by
  cases S with
  | lane s q r u =>
    obtain ⟨j, hj, hρ⟩ := h
    obtain ⟨j', hj', hρ'⟩ := h'
    obtain ⟨rfl, rfl⟩ := hj.unique hj'
    exact ⟨rfl, hρ.unique hρ'⟩
  | handle s r p =>
    have hside : ∀ {t : Fin (codeWord w).length} {r' : Role} {τ ρ : ℝ},
        IsSideParam w t r' τ ρ → r' ≠ .new ∧ r' ≠ .old := fun hh => by
      rcases hh with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
    rcases h with ⟨rfl, rfl, hp⟩ | ⟨rfl, rfl, hp⟩ | ⟨j, r', rfl, h0, hK, e, hρ⟩ <;>
      rcases h' with ⟨hr, ht, hp'⟩ | ⟨hr, ht, hp'⟩ | ⟨j', r'', hr, h0', hK', e', hρ'⟩
    · subst ht
      exact ⟨rfl, mul_left_cancel₀ (handleSign_ne_zero _ _) (hp.symm.trans hp')⟩
    · simp at hr
    · exact absurd (Option.some.inj hr).symm (hside hρ').1
    · simp at hr
    · obtain rfl := (BraidSurgery.bijective_stop _).1 ht
      exact ⟨rfl, sub_left_injective
        (mul_left_cancel₀ (handleSign_ne_zero _ _) (neg_injective (hp.symm.trans hp')))⟩
    · exact absurd (Option.some.inj hr).symm (hside hρ').2
    · exact absurd (Option.some.inj hr) (hside hρ).1
    · exact absurd (Option.some.inj hr) (hside hρ).2
    · obtain rfl := Option.some.inj hr
      obtain ⟨rfl, rfl⟩ := BraidSurgery.eq_of_flow_pow_eq _ hK hK' (e.trans e'.symm)
      exact ⟨rfl, hρ.unique hρ'⟩

variable (w)

omit [NeZero w.length] in
theorem abs_capCurve_le {s p : ℝ} (hs : s ^ 2 = 1) (hp : |p| ≤ 1) :
    |(capCurve s p).1| ≤ 1 ∧ |(capCurve s p).2.1| ≤ 2 := by
  have hb0 : 0 ≤ capBlend p := Real.smoothTransition.nonneg _
  have hb1 : capBlend p ≤ 1 := Real.smoothTransition.le_one _
  refine ⟨?_, ?_⟩
  · show |capX p| ≤ 1
    have h0 := Real.smoothTransition.nonneg (3 * p + 1 / 2)
    have h1 := Real.smoothTransition.le_one (3 * p + 1 / 2)
    rw [capX, abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 4 / 5 by norm_num)]
    have : |2 * Real.smoothTransition (3 * p + 1 / 2) - 1| ≤ 1 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have : |1 - 27 / 32 * capBlend p| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg (2 * Real.smoothTransition (3 * p + 1 / 2) - 1),
      abs_nonneg (1 - 27 / 32 * capBlend p)]
  · have hY : capY p ≤ 4 := by
      have hp2 : p ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg p]
      unfold capY
      nlinarith [mul_le_mul_of_nonneg_left
        (show (|p| + 1) ^ 2 ≤ 4 by nlinarith [abs_nonneg p]) hb0,
        mul_le_mul_of_nonneg_left (show 3 / 10 + 18 / 5 * p ^ 2 ≤ (4 : ℝ) by linarith)
          (sub_nonneg.2 hb1)]
    have h0 : 0 ≤ capY p := le_trans (by norm_num) (three_tenths_le_capY p)
    have hΦ : potential (capX p) (capY p) ≤ 4 :=
      (mul_le_of_le_one_right h0 (weight_le_one _)).trans hY
    refine abs_le_of_sq_le_sq (b := 2) ?_ (by norm_num)
    show (s * √(potential (capX p) (capY p))) ^ 2 ≤ 2 ^ 2
    rw [mul_pow, hs, Real.sq_sqrt (potential_cap_pos p).le]
    linarith

omit [NeZero w.length] in
/-- A point of a curve round a hole near its middle is in the box of the handle. -/
theorem capCurve_box {σ q η : ℝ} (hσ : σ ^ 2 = 1) (hη : |η| = 1) (hq : |q| < 51 / 8)
    (hfar : 1 < |q| → |(if 0 ≤ q then 1 / 8 else -(1 / 8)) - η * (σ * (|q| + 1))| < 6) :
    |(capCurve σ q).1| + |(capCurve σ q).2.1| < 10 ∧
      |(capCurve σ q).1 - η * (capCurve σ q).2.1| < 6 := by
  rcases le_or_gt |q| 1 with hq1 | hq1
  · obtain ⟨hX, hW⟩ := abs_capCurve_le hσ hq1
    refine ⟨by linarith, lt_of_le_of_lt (abs_sub _ _) ?_⟩
    rw [abs_mul, hη]
    linarith
  · rw [capCurve_of_one_le hq1.le]
    refine ⟨?_, hfar hq1⟩
    have hσ1 : |σ| = 1 := by nlinarith [sq_abs σ, abs_nonneg σ]
    show |_| + |σ * (|q| + 1)| < 10
    rw [abs_mul, hσ1, one_mul, abs_of_nonneg (show 0 ≤ |q| + 1 by positivity)]
    split_ifs <;> norm_num <;> linarith

/-- A step of the strip is the step of its letter. -/
theorem stripPoint_step (k : ℤ) (τ : ℝ) (P : ℝ × ℝ) :
    stripPoint w ((k : ℝ) + τ, P) = stripPoint w (((codeStep w k : ℕ) : ℝ) + τ, P) := by
  refine (stripPoint_eq_iff w).2 ⟨rfl, -(k / w.length), ?_⟩
  have h := Int.emod_add_mul_ediv k w.length
  rw [← val_stepIndex] at h
  have : ((stepIndex w k : ℕ) : ℝ) + (w.length : ℝ) * ((k / w.length : ℤ) : ℝ) = (k : ℝ) := by
    exact_mod_cast h
  show ((stepIndex w k : ℕ) : ℝ) + τ = _
  push_cast
  linarith

/-- Handle coordinates at a step are those at its letter. -/
theorem stripPoint_toStrip (k : ℤ) (P : ℝ × ℝ × ℝ) :
    stripPoint w (toStrip w k P) = stripPoint w (toStrip w (codeStep w k : ℕ) P) := by
  simp only [toStrip, codeStep_natCast, add_assoc, Int.cast_natCast]
  exact stripPoint_step w k _ _

variable (t : Fin (codeWord w).length)

/-- A point of a line of a piece away from its two tunnels is a spot. -/
theorem exists_isPieceSpot_side {r : Role} (hr : r = .left ∨ r = .right) {τ ρ : ℝ}
    (hτ : τ ∈ Icc (6 : ℝ) (pieceSpan w t - 6)) (hρ : IsSideParam w t r τ ρ) :
    ∃ S : Spot w, S.IsValid w ∧ S.point w = stripPoint w (pieceSide w t (sideSign r) τ) ∧
      IsPieceSpot w t S ρ := by
  set A := (32 + τ) / 64 with hA
  set j := ⌊A⌋₊ with hj
  have hA0 : 0 ≤ A := by rw [hA]; linarith [hτ.1]
  set u := A - j with hu
  have hu0 : u ∈ Ico (0 : ℝ) 1 :=
    ⟨by linarith [Nat.floor_le hA0], by linarith [Nat.lt_floor_add_one A]⟩
  have hτeq : τ = 64 * ((j : ℝ) + u) - 32 := by rw [hu, hA]; ring
  set K := pieceSteps (codeWord w) t with hK
  have hspan : pieceSpan w t = 64 * (K : ℝ) := rfl
  rw [hspan] at hτ
  have hjK : j ≤ K := Nat.lt_add_one_iff.1 ((Nat.floor_lt hA0).2 (by
    push_cast; rw [hA]; linarith [hτ.2]))
  set x := (flow (codeWord w) ^ j) (tunnel (codeWord w) t) with hx
  have hend : j = 0 ∨ j = K → 3 / 32 ≤ |u - 1 / 2| := by
    rintro (h | h) <;> rw [hu, h, hA]
    · exact le_abs.2 (.inl (by push_cast; linarith [hτ.1]))
    · exact le_abs.2 (.inr (by linarith [hτ.2]))
  have hstep : IsPieceStep w t j u x := by
    refine ⟨rfl, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos j with h | h
      · refine .inr ?_
        rw [hu, h, hA]
        push_cast
        linarith [hτ.1]
      · exact .inl h
    · rcases hjK.lt_or_eq with h | h
      · exact .inl h
      · refine .inr ⟨h, ?_⟩
        rw [hu, h, hA]
        linarith [hτ.2]
  have hplace := placeAt_pieceStrand w t j
  have hcode : codeStep w ((t : ℕ) + (j : ℤ)) = x.1 := by
    rw [← placeAt_fst w (pieceStrand w t), hplace]
  have hpt : stripPoint w (pieceSide w t (sideSign r) τ) = stripPoint w (((x.1 : ℕ) : ℝ) + u,
      laneOf (codeWord w) x.1 x.2 u + sideSign r * sideShift, 0) := by
    have e : ((t : ℕ) : ℝ) + 1 / 2 + handleScale * τ = (((t : ℕ) + (j : ℤ) : ℤ) : ℝ) + u := by
      rw [hτeq, handleScale]; push_cast; ring
    rw [pieceSide, e, strandsOf_laneOf w _ _ (Ico_subset_Icc_self hu0), hplace, hcode,
      stripPoint_step, hcode]
    rfl
  rw [hpt]
  by_cases hnear : |u - 1 / 2| < 3 / 32 ∧
      (x.2 = overPos (codeWord w) x.1 ∨ x.2 = underPos (codeWord w) x.1)
  · obtain ⟨hnear, hcr⟩ := hnear
    have hj0 : 0 < j := Nat.pos_of_ne_zero fun h => absurd (hend (.inl h)) hnear.not_ge
    have hjK' : j < K := hjK.lt_of_ne fun h => absurd (hend (.inr h)) hnear.not_ge
    have hun : x.2 = underPos (codeWord w) x.1 := hcr.resolve_left fun h => by
      have := BraidSurgery.isTunnel_flow_pow (codeWord w) hj0 hjK'
      simp [BraidSurgery.isTunnel, ← hx, h] at this
    set τ' := 64 * (u - 1 / 2) with hτ'
    have h8 : |τ'| < 6 := by rw [hτ', abs_mul, abs_of_pos (show (0 : ℝ) < 64 by norm_num)]; linarith
    have hline : IsLine r := hr.elim .inl fun h => .inr (.inr h)
    have hne := (BraidSurgery.underPos_ne_overPos (v := codeWord w) x.1)
    refine ⟨.handle x.1 (some r) (τ' + handleSign (codeWord w) x.1 * sideSign r / 8), ?_, ?_,
      .inr (.inr ⟨j, r, rfl, hj0, hjK', Prod.ext rfl hun, ?_⟩)⟩
    · have h1 := abs_sideSign_le r
      have hε := abs_handleSign (codeWord w) x.1
      simp only [Spot.IsValid, modelPoint_line _ hline]
      refine ⟨?_, by
        rw [show τ' + handleSign (codeWord w) x.1 * sideSign r / 8 -
          handleSign (codeWord w) x.1 * (sideSign r / 8) = τ' by ring]
        exact h8⟩
      have hA8 : |handleSign (codeWord w) x.1 * sideSign r / 8| ≤ 1 / 8 ∧
          |sideSign r / 8| ≤ 1 / 8 := by
        rw [abs_div, abs_div, abs_mul, hε, one_mul, abs_of_pos (show (0 : ℝ) < 8 by norm_num)]
        exact ⟨by linarith, by linarith⟩
      refine lt_of_le_of_lt (add_le_add (abs_add_le _ _) le_rfl) ?_
      linarith [hA8.1, hA8.2]
    · have := Spot.point_ofHandle (w := w) (t := x.1) (q := x.2) (r := r) (τ := τ')
        (.inr ⟨hun, hline⟩) (by linarith)
      simp only [Spot.handleCurve, hun, if_neg hne] at this
      rw [Spot.point, Spot.strip, this, hun, show 1 / 2 + handleScale * τ' = u by
        rw [hτ', handleScale]; ring]
    · rwa [show 64 * (j : ℝ) + (τ' + handleSign (codeWord w) x.1 * sideSign r / 8) -
        handleSign (codeWord w) x.1 * sideSign r / 8 = τ by rw [hτ', hτeq]; ring]
  · refine ⟨.lane x.1 x.2 r u, ⟨hr.elim .inl fun h => .inr (.inr h), hu0, ?_⟩, rfl,
      j, hstep, hτeq ▸ hρ⟩
    rw [not_and_or, not_lt, not_or] at hnear
    exact hnear.symm

/-- Every point of the circle is a spot at that parameter, up to periods. -/
theorem exists_isPieceSpot (r₀ : ℝ) :
    ∃ (S : Spot w) (m : ℤ), S.IsValid w ∧ S.point w = stripPoint w (pieceLoop w t r₀) ∧
      IsPieceSpot w t S (r₀ - m * piecePeriod w t) := by
  set a := -5 - startSign w t / 8 with ha
  set m := toIocDiv (piecePeriod_pos w t) a r₀
  set ρ := r₀ - m * piecePeriod w t with hρ
  have hs : ρ ∈ Ioc a (a + piecePeriod w t) := by
    have := toIocMod_mem_Ioc (piecePeriod_pos w t) a r₀
    rwa [toIocMod, zsmul_eq_mul] at this
  have hloop : pieceLoop w t r₀ = pieceLoop w t ρ :=
    ((periodic_pieceLoop w t).sub_int_mul_eq _).symm
  have hN := sixtyFour_le_pieceSpan w t
  obtain ⟨h0, h1⟩ := sign_bounds w t
  rw [abs_le] at h0 h1
  have hP : piecePeriod w t = 2 * pieceSpan w t - 4 := rfl
  have hR : stopParam w t = pieceSpan w t - 2 + (stopSign w t - startSign w t) / 8 := rfl
  by_cases hA : ρ < 5 - startSign w t / 8
  · refine ⟨.handle t (some .new) (startSign w t * ρ), m, ?_, ?_, .inl ⟨rfl, rfl, rfl⟩⟩
    · refine capCurve_box (by rw [neg_sq]; exact handleSign_sq _ _) (abs_handleSign _ _) ?_ ?_
      · rw [abs_mul, startSign, abs_handleSign, one_mul, abs_lt]
        constructor <;> linarith [hs.1]
      · intro hq
        rw [abs_mul, startSign, abs_handleSign, one_mul] at hq ⊢
        simp only [startSign] at ha hA hs
        have := hs.1
        rw [lt_abs] at hq
        unfold handleSign at *
        split_ifs at * <;> rw [abs_lt] <;> rcases le_or_gt 0 ρ with hr | hr <;>
          first
            | (rw [abs_of_nonneg hr] at *; constructor <;> linarith)
            | (rw [abs_of_neg hr] at *; constructor <;> linarith)
    · rw [hloop, (pieceLoop_cases w t ρ).1 ⟨by linarith [hs.1], by linarith⟩]
      rfl
  rw [not_lt] at hA
  by_cases hB : ρ ≤ stopParam w t - 5 - stopSign w t / 8
  · obtain ⟨S, hS, hp, hspot⟩ := exists_isPieceSpot_side w t (.inl rfl) (τ := forthTime w t ρ)
      ⟨by unfold forthTime; linarith, by unfold forthTime; linarith⟩ (.inl ⟨rfl, rfl⟩)
    exact ⟨S, m, hS, by rw [hp, hloop, (pieceLoop_cases w t ρ).2.1 ⟨by linarith, by linarith⟩]; rfl,
      hspot⟩
  rw [not_le] at hB
  by_cases hC : ρ < stopParam w t + 5 - stopSign w t / 8
  · refine ⟨.handle (stop (codeWord w) t) (some .old) (-(stopSign w t * (ρ - stopParam w t))), m,
      ?_, ?_, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩
    · refine capCurve_box (handleSign_sq _ _) (abs_handleSign _ _) ?_ ?_
      · rw [abs_neg, abs_mul, stopSign, abs_handleSign, one_mul, abs_lt]
        constructor <;> linarith
      · intro hq
        rw [abs_neg, abs_mul, stopSign, abs_handleSign, one_mul] at hq ⊢
        simp only [stopSign] at hB hC
        rw [lt_abs] at hq
        unfold handleSign at *
        split_ifs at * <;> rw [abs_lt] <;>
          rcases le_or_gt 0 (ρ - stopParam w t) with hr | hr <;>
          first
            | (rw [abs_of_nonneg hr] at *; constructor <;> linarith)
            | (rw [abs_of_neg hr] at *; constructor <;> linarith)
    · rw [hloop, (pieceLoop_cases w t ρ).2.2.1 ⟨by linarith, by linarith⟩, capStop,
        stripPoint_toStrip, codeStep_stop]
      rfl
  rw [not_lt] at hC
  have hback : backTime w t ρ ≤ pieceSpan w t - 6 ∧ 6 ≤ backTime w t ρ := by
    constructor
    · unfold backTime; linarith
    · have := hs.2
      unfold backTime
      linarith
  obtain ⟨S, hS, hp, hspot⟩ := exists_isPieceSpot_side w t (.inr rfl) (τ := backTime w t ρ)
    ⟨hback.2, hback.1⟩ (.inr ⟨rfl, rfl⟩)
  refine ⟨S, m, hS, ?_, hspot⟩
  rw [hp, hloop, (pieceLoop_cases w t ρ).2.2.2 ⟨by linarith, by linarith [hs.2]⟩]
  rfl

/-- The circle does not meet itself, and circles of different pieces are disjoint. -/
theorem stripPoint_pieceLoop_eq {t t' : Fin (codeWord w).length} {r r' : ℝ}
    (h : stripPoint w (pieceLoop w t r) = stripPoint w (pieceLoop w t' r')) :
    t = t' ∧ ∃ m : ℤ, r' = r + m * piecePeriod w t := by
  obtain ⟨S, m, hS, hp, hs⟩ := exists_isPieceSpot w t r
  obtain ⟨S', m', hS', hp', hs'⟩ := exists_isPieceSpot w t' r'
  obtain rfl := Spot.point_injOn hS hS' (hp.trans (h.trans hp'.symm))
  obtain ⟨rfl, e⟩ := hs.unique hs'
  exact ⟨rfl, m' - m, by push_cast; linarith⟩

end Canon.SurgeryDiagram
