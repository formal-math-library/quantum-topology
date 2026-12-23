import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.TraceMoves
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# The trace at a slope depends on the slope alone

A primitive slope with first entry above one in size is in one way the sum of two neighbours on
the same side, and this decomposition computes its trace from shorter slopes. The function so
defined satisfies the relation of all neighbours, so along any moves from the free triple the
trace at a slope is its value.

## Main results

* `Canon.UnorientedVirtualTangleDiagram.slopeTrace_add_add_sub`
* `Canon.UnorientedVirtualTangleDiagram.isTwistStable_eq_slopeTrace`
* `Canon.UnorientedVirtualTangleDiagram.slopeTrace_sheared`
-/

noncomputable section

namespace Canon.UnorientedVirtualTangleDiagram

variable {R : Type*} [CommRing R]

/-- A neighbour of a slope between it and zero. -/
def IsSlopeParent (p v : ℤ × ℤ) : Prop :=
  0 < p.1 * v.1 ∧ p.1.natAbs < v.1.natAbs ∧ slopeDet p v = 1

theorem IsSlopeParent.unique {p q v : ℤ × ℤ} (hp : IsSlopeParent p v) (hq : IsSlopeParent q v) :
    p = q := by
  obtain ⟨hp₁, hp₂, hp₃⟩ := hp
  obtain ⟨hq₁, hq₂, hq₃⟩ := hq
  simp only [slopeDet] at hp₃ hq₃
  have hdvd : v.1 ∣ p.1 - q.1 := by
    refine IsCoprime.dvd_of_dvd_mul_right (z := v.2) ⟨-p.2, p.1, by linear_combination hp₃⟩
      ⟨p.2 - q.2, ?_⟩
    linear_combination hp₃ - hq₃
  have hlt : (p.1 - q.1).natAbs < v.1.natAbs := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hp₁ with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hq₁ with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have h₁ : p.1 = q.1 := sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hlt)
  refine Prod.ext h₁ (mul_left_cancel₀ (show v.1 ≠ 0 from right_ne_zero_of_mul hp₁.ne') ?_)
  rw [h₁] at hp₃
  linear_combination hq₃ - hp₃

theorem IsSlopeParent.neg {p v : ℤ × ℤ} (h : IsSlopeParent p v) : IsSlopeParent (-p) (-v) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨by simpa using h₁, by simpa using h₂, ?_⟩
  rw [← h₃]
  simp only [slopeDet, Prod.fst_neg, Prod.snd_neg]
  ring

theorem IsSlopeParent.natAbs_sub {p v : ℤ × ℤ} (h : IsSlopeParent p v) :
    (v - p).1.natAbs < v.1.natAbs ∧ (v - p - p).1.natAbs < v.1.natAbs := by
  have := h.2.1
  simp only [Prod.fst_sub]
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h.1 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- A primitive slope with first entry above one in size has such a neighbour. -/
theorem exists_isSlopeParent {v : ℤ × ℤ} (hv : IsCoprime v.1 v.2) (h : 1 < v.1.natAbs) :
    ∃ p, IsSlopeParent p v := by
  have key : ∀ a b : ℤ, IsCoprime a b → 1 < a → ∃ p, IsSlopeParent p (a, b) := by
    rintro a b ⟨s, t, hst⟩ ha
    have h0 : t % a ≠ 0 := fun h0 => by
      obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h0
      have : a ∣ 1 := ⟨s + k * b, by rw [← hst, hk]; ring⟩
      have := Int.le_of_dvd one_pos this
      omega
    have h1 := Int.emod_nonneg t (b := a) (by omega)
    have h2 := Int.emod_lt_of_pos t (b := a) (by omega)
    refine ⟨(t % a, -s - t / a * b), mul_pos (by show 0 < t % a; omega) (by show 0 < a; omega),
      by show (t % a).natAbs < a.natAbs; omega, ?_⟩
    simp only [slopeDet, Int.emod_def]
    linear_combination hst
  rcases le_or_gt 0 v.1 with h0 | h0
  · exact key v.1 v.2 hv (by omega)
  · obtain ⟨p, hp⟩ := key (-v.1) (-v.2) hv.neg_neg (by omega)
    exact ⟨-p, by simpa using hp.neg⟩

open Classical in
/-- The trace at a slope, from the square `c` of the trace of a meridian and the trace `y` at the
slope `(1, 0)`; it has a meaning at the primitive slopes. -/
def slopeTrace (c y : R) (v : ℤ × ℤ) : R :=
  if h : ∃ p, IsSlopeParent p v then
    have := h.choose_spec.2.1
    have := h.choose_spec.natAbs_sub
    2 * c - slopeTrace c y h.choose * slopeTrace c y (v - h.choose) -
      slopeTrace c y (v - h.choose - h.choose)
  else if v.1 = 0 then 2 else if Even v.2 then y else c - y
termination_by v.1.natAbs
decreasing_by all_goals omega

variable (c y : R)

theorem slopeTrace_of_parent {p v : ℤ × ℤ} (h : IsSlopeParent p v) :
    slopeTrace c y v =
      2 * c - slopeTrace c y p * slopeTrace c y (v - p) - slopeTrace c y (v - p - p) := by
  have hex : ∃ p, IsSlopeParent p v := ⟨p, h⟩
  conv_lhs => rw [slopeTrace, dif_pos hex]
  simp only [hex.choose_spec.unique h]

theorem slopeTrace_of_natAbs_le_one {v : ℤ × ℤ} (h : v.1.natAbs ≤ 1) :
    slopeTrace c y v = if v.1 = 0 then 2 else if Even v.2 then y else c - y := by
  rw [slopeTrace, dif_neg]
  rintro ⟨p, h₁, h₂, -⟩
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h₁ with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

theorem slopeTrace_neg (v : ℤ × ℤ) : slopeTrace c y (-v) = slopeTrace c y v := by
  induction hn : v.1.natAbs using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    by_cases hex : ∃ p, IsSlopeParent p v
    · obtain ⟨p, hp⟩ := hex
      have h2 := hp.natAbs_sub
      rw [slopeTrace_of_parent c y hp, slopeTrace_of_parent c y hp.neg,
        show -v - -p = -(v - p) by abel, show -(v - p) - -p = -(v - p - p) by abel,
        ih _ (hn ▸ hp.2.1) p rfl, ih _ (hn ▸ h2.1) _ rfl, ih _ (hn ▸ h2.2) _ rfl]
    · rw [slopeTrace, dif_neg (fun ⟨p, hp⟩ => hex ⟨-p, by simpa using hp.neg⟩)]
      conv_rhs => rw [slopeTrace, dif_neg hex]
      simp

theorem slopeTrace_sub_comm (v w : ℤ × ℤ) : slopeTrace c y (v - w) = slopeTrace c y (w - v) := by
  rw [← slopeTrace_neg, neg_sub]

/-- The traces at the sum and the difference of two neighbours. -/
theorem slopeTrace_add_add_sub {v w : ℤ × ℤ} (h : (slopeDet v w).natAbs = 1) :
    slopeTrace c y (v + w) + slopeTrace c y (v - w) =
      2 * c - slopeTrace c y v * slopeTrace c y w := by
  have hpos : ∀ v w : ℤ × ℤ, slopeDet v w = 1 → 0 < v.1 → 0 < w.1 →
      slopeTrace c y (v + w) + slopeTrace c y (v - w) =
        2 * c - slopeTrace c y v * slopeTrace c y w := by
    intro v w hd hv hw
    have hp : IsSlopeParent v (v + w) := by
      refine ⟨mul_pos hv (by rw [Prod.fst_add]; omega), by rw [Prod.fst_add]; omega, ?_⟩
      rw [← hd]; simp only [slopeDet, Prod.fst_add, Prod.snd_add]; ring
    rw [slopeTrace_of_parent c y hp, add_sub_cancel_left, slopeTrace_sub_comm c y w v]
    ring
  -- one of them is vertical
  have hzero : ∀ v w : ℤ × ℤ, (slopeDet v w).natAbs = 1 → v.1 = 0 →
      slopeTrace c y (v + w) + slopeTrace c y (v - w) =
        2 * c - slopeTrace c y v * slopeTrace c y w := by
    intro v w hd hv
    simp only [slopeDet, hv, zero_mul, zero_sub, Int.natAbs_neg, Int.natAbs_mul] at hd
    replace hd : w.1.natAbs = 1 ∧ v.2.natAbs = 1 :=
      ⟨Nat.eq_one_of_mul_eq_one_right hd, Nat.eq_one_of_mul_eq_one_left hd⟩
    have hv2 : Odd v.2 := Int.natAbs_odd.1 (hd.2 ▸ odd_one)
    rw [slopeTrace_of_natAbs_le_one c y (v := v) (by omega),
      slopeTrace_of_natAbs_le_one c y (v := w) (by omega),
      slopeTrace_of_natAbs_le_one c y (v := v + w) (by simp only [Prod.fst_add]; omega),
      slopeTrace_of_natAbs_le_one c y (v := v - w) (by simp only [Prod.fst_sub]; omega)]
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, hv, if_true, zero_add,
      zero_sub, neg_eq_zero, show w.1 ≠ 0 by omega, if_false, Int.even_add, Int.even_sub,
      Int.not_even_iff_odd.2 hv2]
    by_cases hb : Even w.2 <;>
      simp only [hb, iff_true, iff_self, if_true, if_false] <;> ring
  have hnonneg : ∀ v w : ℤ × ℤ, (slopeDet v w).natAbs = 1 → 0 ≤ v.1 → 0 ≤ w.1 →
      slopeTrace c y (v + w) + slopeTrace c y (v - w) =
        2 * c - slopeTrace c y v * slopeTrace c y w := by
    intro v w hd hv hw
    rcases hv.eq_or_lt with hv | hv
    · exact hzero v w hd hv.symm
    have hd' : (slopeDet w v).natAbs = 1 := by
      rw [← hd, ← Int.natAbs_neg]; congr 1; simp only [slopeDet]; ring
    have hflip : slopeTrace c y (w + v) + slopeTrace c y (w - v) =
        2 * c - slopeTrace c y w * slopeTrace c y v →
        slopeTrace c y (v + w) + slopeTrace c y (v - w) =
          2 * c - slopeTrace c y v * slopeTrace c y w := fun e => by
      rw [add_comm v, slopeTrace_sub_comm c y v, e]
      ring
    rcases hw.eq_or_lt with hw | hw
    · exact hflip (hzero w v hd' hw.symm)
    rcases Int.natAbs_eq_iff.1 hd with hd | hd
    · exact hpos v w hd hv hw
    · exact hflip (hpos w v (by simp only [slopeDet] at hd ⊢; push_cast at hd; linarith) hw hv)
  have hright : ∀ v w : ℤ × ℤ, (slopeDet v w).natAbs = 1 → 0 ≤ v.1 →
      slopeTrace c y (v + w) + slopeTrace c y (v - w) =
        2 * c - slopeTrace c y v * slopeTrace c y w := by
    intro v w hd hv
    rcases le_total 0 w.1 with hw | hw
    · exact hnonneg v w hd hv hw
    · have := hnonneg v (-w) (by
        rw [← hd, ← Int.natAbs_neg]; congr 1
        simp only [slopeDet, Prod.fst_neg, Prod.snd_neg]; ring) hv (by simpa using hw)
      rwa [← sub_eq_add_neg, sub_neg_eq_add, add_comm, slopeTrace_neg] at this
  rcases le_total 0 v.1 with hv | hv
  · exact hright v w h hv
  · have := hright (-v) w (by
      rw [← h, ← Int.natAbs_neg]; congr 1
      simp only [slopeDet, Prod.fst_neg, Prod.snd_neg]; ring) (by simpa using hv)
    rwa [show -v + w = -(v - w) by abel, show -v - w = -(v + w) by abel, slopeTrace_neg,
      slopeTrace_neg, slopeTrace_neg, add_comm] at this

/-- Along the moves the trace at a slope is the value of the slope. -/
theorem isTwistStable_eq_slopeTrace :
    IsTwistStable c fun v f => f = slopeTrace c y v where
  neg v f h := h.trans (slopeTrace_neg c y v).symm
  step v w x h := by
    have hd : (slopeDet v (v + w)).natAbs = 1 := by
      rw [← h.det]; congr 1; simp only [slopeDet, Prod.fst_add, Prod.snd_add]; ring
    have e := slopeTrace_add_add_sub c y hd
    rw [← add_assoc, sub_add_cancel_left, slopeTrace_neg] at e
    rw [h.fst, h.snd, h.thd]
    linear_combination -e

theorem hasSlopes_slopeTrace_base :
    HasSlopes c (fun v f => f = slopeTrace c y v) (2, y, c - y) (0, 1) (1, 0) := by
  refine ⟨by simp [slopeDet], isTraceTriple_base c y, ?_, ?_, ?_⟩ <;>
    simp [slopeTrace_of_natAbs_le_one]

theorem map_slopeTrace {S : Type*} [CommRing S] (φ : R →+* S) (v : ℤ × ℤ) :
    φ (slopeTrace c y v) = slopeTrace (φ c) (φ y) v := by
  induction hn : v.1.natAbs using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    by_cases hex : ∃ p, IsSlopeParent p v
    · obtain ⟨p, hp⟩ := hex
      have h2 := hp.natAbs_sub
      rw [slopeTrace_of_parent c y hp, slopeTrace_of_parent _ _ hp, map_sub, map_sub, map_mul,
        map_mul, map_ofNat, ih _ (hn ▸ hp.2.1) p rfl, ih _ (hn ▸ h2.1) _ rfl,
        ih _ (hn ▸ h2.2) _ rfl]
    · rw [slopeTrace, dif_neg hex]
      conv_rhs => rw [slopeTrace, dif_neg hex]
      split_ifs <;> simp [map_ofNat]

/-- Shearing the slopes or reflecting them exchanges at most `y` with `c - y`. -/
theorem slopeTrace_sheared (ε : ℤˣ) (k : ℤ) {v : ℤ × ℤ} (hv : IsCoprime v.1 v.2) :
    slopeTrace c y (v.1, ε * v.2 + k * v.1) =
      slopeTrace c (if Even k then y else c - y) v := by
  set g : ℤ × ℤ → R := fun u => slopeTrace c y (u.1, ε * u.2 + k * u.1)
  have hε : ∀ b : ℤ, Even ((ε : ℤ) * b) ↔ Even b := fun b => by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  have hadd : ∀ p q : ℤ × ℤ, (slopeDet p q).natAbs = 1 →
      g (p + q) + g (p - q) = 2 * c - g p * g q := by
    intro p q hd
    have h := slopeTrace_add_add_sub c y (v := (p.1, (ε : ℤ) * p.2 + k * p.1))
      (w := (q.1, (ε : ℤ) * q.2 + k * q.1)) (by
        rw [show slopeDet (p.1, (ε : ℤ) * p.2 + k * p.1) (q.1, (ε : ℤ) * q.2 + k * q.1) =
            ε * slopeDet p q by simp only [slopeDet]; ring, Int.natAbs_mul, hd]
        simp [Int.natAbs_of_isUnit])
    simp only [g, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    rw [Prod.mk_add_mk, Prod.mk_sub_mk] at h
    rw [show (ε : ℤ) * (p.2 + q.2) + k * (p.1 + q.1) =
        ε * p.2 + k * p.1 + (ε * q.2 + k * q.1) by ring,
      show (ε : ℤ) * (p.2 - q.2) + k * (p.1 - q.1) =
        ε * p.2 + k * p.1 - (ε * q.2 + k * q.1) by ring]
    exact h
  show g v = _
  induction hn : v.1.natAbs using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    rcases le_or_gt n 1 with h1 | h1
    · simp only [g]
      rw [slopeTrace_of_natAbs_le_one c y (by show v.1.natAbs ≤ 1; omega),
        slopeTrace_of_natAbs_le_one c _ (hn ▸ h1)]
      split_ifs with h0 hb hk hb' hk hb' <;> first | rfl | skip
      all_goals
        have ho : Odd v.1 := Int.natAbs_odd.1 (by rw [show v.1.natAbs = 1 by omega]; exact odd_one)
        simp_all [Int.even_add, Int.even_mul, Int.not_even_iff_odd.2 ho]
    · obtain ⟨p, hp⟩ := exists_isSlopeParent hv (hn ▸ h1)
      obtain ⟨h₁, h₂⟩ := hp.natAbs_sub
      have hd : slopeDet p (v - p) = 1 := by
        rw [← hp.2.2]; simp only [slopeDet, Prod.fst_sub, Prod.snd_sub]; ring
      have e := hp.2.2
      simp only [slopeDet] at e
      have := hadd p (v - p) (by rw [hd]; rfl)
      rw [add_sub_cancel, show p - (v - p) = -(v - p - p) by abel,
        show g (-(v - p - p)) = g (v - p - p) by
          simp only [g, Prod.fst_neg, Prod.snd_neg]
          rw [← slopeTrace_neg, Prod.neg_mk, neg_neg]
          congr 2; ring] at this
      rw [slopeTrace_of_parent c _ hp, ← ih _ (hn ▸ hp.2.1) ?_ rfl, ← ih _ (hn ▸ h₁) ?_ rfl,
        ← ih _ (hn ▸ h₂) ?_ rfl, eq_sub_of_add_eq this]
      · exact ⟨-p.2, p.1, by simp only [Prod.fst_sub, Prod.snd_sub]; linear_combination e⟩
      · exact ⟨-p.2, p.1, by simp only [Prod.fst_sub, Prod.snd_sub]; linear_combination e⟩
      · exact ⟨v.2, -v.1, by linear_combination e⟩

end Canon.UnorientedVirtualTangleDiagram

end
