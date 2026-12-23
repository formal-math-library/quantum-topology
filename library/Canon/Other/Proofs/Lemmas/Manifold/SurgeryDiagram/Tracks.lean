import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.PieceSpots

/-!
# The circle of a component

The strand through a place, followed until it returns there, is a closed curve of spots. It does
not meet itself, and two of them meet only if the strands are of one component.

## Main definitions

* `Canon.SurgeryDiagram.trackLoop`: the strand from a place, in steps;
* `Canon.SurgeryDiagram.trackPeriod`: the steps until it returns;
* `Canon.SurgeryDiagram.IsTrackSpot`: a spot on it at a parameter.

## Main results

* `Canon.SurgeryDiagram.exists_isTrackSpot`, `Canon.SurgeryDiagram.IsTrackSpot.unique`.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.SurgeryDiagram

open BraidSurgery (tunnel overPos underPos flow Role)

variable {n : ℕ} (w : BraidWord (n + 1)) [NeZero w.length]

theorem placeAt_add_mul (p : Fin (n + 1)) (k j : ℤ) :
    placeAt w p (k + j * w.length) = placeAt w (((strandsOf w).perm ^ j) p) k := by
  have hL : (w.length : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne w.length
  have hs : stepIndex w (k + j * w.length) = stepIndex w k := by simp [stepIndex]
  rw [placeAt, placeAt, hs, Int.add_mul_ediv_right _ _ hL, zpow_add, Equiv.Perm.mul_apply]

theorem placeAt_inj {p p' : Fin (n + 1)} {k : ℤ} (h : placeAt w p k = placeAt w p' k) : p = p' := by
  simpa [placeAt] using congrArg Prod.snd h

/-- The steps until a strand returns to a place. -/
def trackPeriod (x : BraidSurgery.Place (codeWord w)) : ℕ := ((flow (codeWord w)).toList x).length

/-- The strand from a place, in steps. -/
def trackLoop (x : BraidSurgery.Place (codeWord w)) (ρ : ℝ) : ℝ × ℝ × ℝ :=
  ((x.1 : ℕ) + ρ, (strandsOf w).point (strandAt w x) (((x.1 : ℕ) + ρ) / w.length))

theorem contDiff_trackLoop (x : BraidSurgery.Place (codeWord w)) :
    ContDiff ℝ ∞ (trackLoop w x) :=
  (contDiff_const.add contDiff_id).prodMk
    (((strandsOf w).contDiff _).comp (by fun_prop))

omit [NeZero w.length] in
theorem flow_pow_trackPeriod (x : BraidSurgery.Place (codeWord w)) :
    (flow (codeWord w) ^ trackPeriod w x) x = x := by
  rw [trackPeriod, Equiv.Perm.length_toList, ← Equiv.Perm.pow_mod_card_support_cycleOf_self_apply,
    Nat.mod_self]
  rfl

/-- After a period the strand is where it was. -/
theorem stripPoint_trackLoop_add (x : BraidSurgery.Place (codeWord w)) (ρ : ℝ) :
    stripPoint w (trackLoop w x (ρ + trackPeriod w x)) = stripPoint w (trackLoop w x ρ) := by
  have hret : placeAt w (strandAt w x) ((x.1 : ℕ) + (trackPeriod w x : ℤ)) =
      placeAt w (strandAt w x) (x.1 : ℕ) := by
    rw [placeAt_strandAt_add, flow_pow_trackPeriod, placeAt_strandAt]
  have hc := congrArg (fun y : BraidSurgery.Place (codeWord w) => ((y.1 : ℕ) : ℤ)) hret
  simp only [placeAt, Fin.val_cast, val_stepIndex] at hc
  obtain ⟨j, hj⟩ := Int.ModEq.dvd (show (trackPeriod w x : ℤ) ≡ 0 [ZMOD w.length] from
    Int.ModEq.add_left_cancel' ((x.1 : ℕ) : ℤ) (by rw [Int.ModEq, add_zero]; exact hc))
  have hj' : (trackPeriod w x : ℤ) = -j * w.length := by linarith
  rw [hj', placeAt_add_mul] at hret
  have hp := placeAt_inj w hret
  refine (stripPoint_eq_iff w).2 ⟨?_, j, ?_⟩
  · simp only [trackLoop]
    rw [show (((x.1 : ℕ) : ℝ) + (ρ + (trackPeriod w x : ℕ))) / w.length =
        (((x.1 : ℕ) : ℝ) + ρ) / w.length + ((-j : ℤ) : ℝ) by
      have : ((trackPeriod w x : ℕ) : ℝ) = -(j : ℝ) * w.length := by exact_mod_cast hj'
      have hL : (w.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
      rw [this]; field_simp; push_cast; ring, StrandSystem.point_add_intCast, hp]
  · have : ((trackPeriod w x : ℕ) : ℝ) = -(j : ℝ) * w.length := by exact_mod_cast hj'
    simp only [trackLoop]
    linarith

/-- A spot on the strand from a place, at a parameter. -/
def IsTrackSpot (x : BraidSurgery.Place (codeWord w)) : Spot w → ℝ → Prop
  | .lane t q r u, ρ => r = .centre ∧ ∃ i < trackPeriod w x,
      (flow (codeWord w) ^ i) x = (t, q) ∧ ρ = i + u
  | .handle t r p, ρ => ∃ i < trackPeriod w x,
      r = none ∧ (flow (codeWord w) ^ i) x = tunnel (codeWord w) t ∧
        ρ = i + (1 / 2 - handleScale * (handleSign (codeWord w) t * p)) ∨
      r = some .centre ∧ (flow (codeWord w) ^ i) x = (t, underPos (codeWord w) t) ∧
        ρ = i + (1 / 2 + handleScale * p)

variable {w}

omit [NeZero w.length] in
theorem trackStep_inj {x : BraidSurgery.Place (codeWord w)} {i i' : ℕ}
    (hi : i < trackPeriod w x) (hi' : i' < trackPeriod w x)
    (h : (flow (codeWord w) ^ i) x = (flow (codeWord w) ^ i') x) : i = i' :=
  (Equiv.Perm.nodup_toList _ _).getElem_inj_iff.1
    (((Equiv.Perm.getElem_toList _ _ i hi).trans h).trans
      (Equiv.Perm.getElem_toList _ _ i' hi').symm)

omit [NeZero w.length] in
/-- The strands through one spot are of one component, and from one place at one parameter. -/
theorem IsTrackSpot.unique {x y : BraidSurgery.Place (codeWord w)} {S : Spot w} {ρ ρ' : ℝ}
    (h : IsTrackSpot w x S ρ) (h' : IsTrackSpot w y S ρ') :
    (flow (codeWord w)).SameCycle x y ∧ (x = y → ρ = ρ') := by
  have key : ∀ {z : BraidSurgery.Place (codeWord w)} {i i' : ℕ}, i < trackPeriod w x →
      i' < trackPeriod w y → (flow (codeWord w) ^ i) x = z → (flow (codeWord w) ^ i') y = z →
      (flow (codeWord w)).SameCycle x y ∧ (x = y → i = i') := fun hi hi' e e' =>
    ⟨Equiv.Perm.sameCycle_pow_left.1 (Equiv.Perm.sameCycle_pow_right.1
      (show (flow (codeWord w)).SameCycle ((flow (codeWord w) ^ _) x) ((flow (codeWord w) ^ _) y) by
        rw [e, e'])),
      fun hxy => by subst hxy; exact trackStep_inj hi hi' (e.trans e'.symm)⟩
  cases S with
  | lane t q r u =>
    obtain ⟨-, i, hi, e, hρ⟩ := h
    obtain ⟨-, i', hi', e', hρ'⟩ := h'
    obtain ⟨hc, hii⟩ := key hi hi' e e'
    exact ⟨hc, fun hxy => by rw [hρ, hρ', hii hxy]⟩
  | handle t r p =>
    obtain ⟨i, hi, (⟨rfl, e, hρ⟩ | ⟨rfl, e, hρ⟩)⟩ := h <;>
      obtain ⟨i', hi', (⟨hr, e', hρ'⟩ | ⟨hr, e', hρ'⟩)⟩ := h' <;> try simp at hr
    all_goals
      obtain ⟨hc, hii⟩ := key hi hi' e e'
      exact ⟨hc, fun hxy => by rw [hρ, hρ', hii hxy]⟩

variable (w)

/-- Every point of the strand is a spot. -/
theorem exists_isTrackSpot (x : BraidSurgery.Place (codeWord w))
    (hx : x ∈ (flow (codeWord w)).support) (ρ₀ : ℝ) :
    ∃ (S : Spot w) (m : ℤ), S.IsValid w ∧ S.point w = stripPoint w (trackLoop w x ρ₀) ∧
      IsTrackSpot w x S (ρ₀ - m * trackPeriod w x) := by
  have hm : (0 : ℝ) < trackPeriod w x := by
    exact_mod_cast Equiv.Perm.length_toList_pos_of_mem_support _ _ hx
  set m := ⌊ρ₀ / trackPeriod w x⌋ with hmdef
  set ρ := ρ₀ - m * trackPeriod w x with hρdef
  have hρ : 0 ≤ ρ ∧ ρ < trackPeriod w x := by
    have h1 := Int.floor_le (ρ₀ / trackPeriod w x)
    have h2 := Int.lt_floor_add_one (ρ₀ / trackPeriod w x)
    rw [← hmdef, le_div_iff₀ hm] at h1
    rw [← hmdef, div_lt_iff₀ hm] at h2
    constructor <;> linarith
  have hper : Function.Periodic (fun ρ => stripPoint w (trackLoop w x ρ))
      (trackPeriod w x : ℝ) := fun r => stripPoint_trackLoop_add w x r
  have hloop : stripPoint w (trackLoop w x ρ₀) = stripPoint w (trackLoop w x ρ) :=
    (hper.sub_int_mul_eq m).symm
  set i := ⌊ρ⌋₊ with hidef
  set u := ρ - i with hu
  have hu0 : u ∈ Ico (0 : ℝ) 1 :=
    ⟨by linarith [Nat.floor_le hρ.1], by linarith [Nat.lt_floor_add_one ρ]⟩
  have hi : i < trackPeriod w x := (Nat.floor_lt hρ.1).2 hρ.2
  set y := (flow (codeWord w) ^ i) x with hy
  have hcode : codeStep w ((x.1 : ℕ) + (i : ℤ)) = y.1 := by
    rw [← placeAt_fst w (strandAt w x), placeAt_strandAt_add]
  have hpt : stripPoint w (trackLoop w x ρ) = stripPoint w (((y.1 : ℕ) : ℝ) + u,
      laneOf (codeWord w) y.1 y.2 u,
      if y.2 = overPos (codeWord w) y.1 then laneHeight u else 0) := by
    have e : ((x.1 : ℕ) : ℝ) + ρ = (((x.1 : ℕ) + (i : ℤ) : ℤ) : ℝ) + u := by
      rw [hu]; push_cast; ring
    rw [trackLoop, e, strandsOf_laneOf w _ _ (Ico_subset_Icc_self hu0), placeAt_strandAt_add,
      hcode, stripPoint_step, hcode]
  rw [hloop, hpt]
  by_cases hnear : |u - 1 / 2| < 3 / 32 ∧
      (y.2 = overPos (codeWord w) y.1 ∨ y.2 = underPos (codeWord w) y.1)
  · obtain ⟨hnear, hcr⟩ := hnear
    set τ := 64 * (u - 1 / 2) with hτ
    have h6 : |τ| < 6 := by
      rw [hτ, abs_mul, abs_of_pos (show (0 : ℝ) < 64 by norm_num)]; linarith
    have hus : 1 / 2 + handleScale * τ = u := by rw [hτ, handleScale]; ring
    have hε := abs_handleSign (codeWord w) y.1
    have hε2 := handleSign_sq (codeWord w) y.1
    have hne := (BraidSurgery.underPos_ne_overPos (v := codeWord w) y.1)
    rcases hcr with ho | hun
    · refine ⟨.handle y.1 none (-(handleSign (codeWord w) y.1 * τ)), m, ?_, ?_,
        i, hi, .inl ⟨rfl, Prod.ext rfl ho, ?_⟩⟩
      · simp only [Spot.IsValid, modelPoint]
        refine ⟨by rw [abs_zero, abs_neg, abs_mul, hε]; linarith, ?_⟩
        rwa [show (0 : ℝ) - handleSign (codeWord w) y.1 * -(handleSign (codeWord w) y.1 * τ) = τ by
          linear_combination τ * hε2]
      · have := Spot.point_ofHandle (w := w) (t := y.1) (q := y.2) (r := Role.centre) (τ := τ)
          (.inl ⟨ho, rfl⟩) (by linarith)
        simp only [Spot.handleCurve, if_pos ho, hus, sideSign, zero_mul, add_zero] at this
        rw [Spot.point, Spot.strip, this, if_pos ho]
      · rw [show handleSign (codeWord w) y.1 * -(handleSign (codeWord w) y.1 * τ) = -τ by
          linear_combination (-τ) * hε2, mul_neg, sub_neg_eq_add, hus, hu]
        ring
    · refine ⟨.handle y.1 (some .centre) τ, m, ?_, ?_, i, hi, .inr ⟨rfl, Prod.ext rfl hun, ?_⟩⟩
      · simp only [Spot.IsValid, modelPoint, sideSign]
        norm_num
        exact ⟨by linarith, h6⟩
      · have := Spot.point_ofHandle (w := w) (t := y.1) (q := y.2) (r := Role.centre) (τ := τ)
          (.inr ⟨hun, .inr (.inl rfl)⟩) (by linarith)
        simp only [Spot.handleCurve, hun, if_neg hne, sideSign, mul_zero, zero_div, add_zero,
          zero_mul, hus] at this
        rw [Spot.point, Spot.strip, this, hun, if_neg hne]
      · rw [hus, hu]; ring
  · refine ⟨.lane y.1 y.2 .centre u, m, ⟨.inr (.inl rfl), hu0, ?_⟩, ?_, rfl, i, hi, rfl,
      by rw [hu]; ring⟩
    · rw [not_and_or, not_lt, not_or] at hnear
      exact hnear.symm
    · simp only [Spot.point, Spot.strip, sideSign, zero_mul, add_zero]
      refine congrArg (stripPoint w) (Prod.ext rfl (Prod.ext rfl ?_))
      show (0 : ℝ) = if _ then _ else _
      split_ifs with ho
      · rw [not_and_or, not_lt, not_or] at hnear
        have hfar := hnear.resolve_right fun h => h.1 ho
        refine (mul_eq_zero_of_right _ (overHeight_eq_zero ?_)).symm
        rw [handleScale]
        rw [le_abs] at hfar
        rcases hfar with h | h <;> nlinarith
      · rfl

/-- Strands which meet are of one component; one strand meets itself only after a period. -/
theorem stripPoint_trackLoop_eq {x y : BraidSurgery.Place (codeWord w)}
    (hx : x ∈ (flow (codeWord w)).support) (hy : y ∈ (flow (codeWord w)).support) {r r' : ℝ}
    (h : stripPoint w (trackLoop w x r) = stripPoint w (trackLoop w y r')) :
    (flow (codeWord w)).SameCycle x y ∧ (x = y → ∃ m : ℤ, r' = r + m * trackPeriod w x) := by
  obtain ⟨S, m, hS, hp, hs⟩ := exists_isTrackSpot w x hx r
  obtain ⟨S', m', hS', hp', hs'⟩ := exists_isTrackSpot w y hy r'
  obtain rfl := Spot.point_injOn hS hS' (hp.trans (h.trans hp'.symm))
  obtain ⟨hc, he⟩ := hs.unique hs'
  refine ⟨hc, fun hxy => ⟨m' - m, ?_⟩⟩
  have := he hxy
  subst hxy
  push_cast
  linarith

end Canon.SurgeryDiagram
