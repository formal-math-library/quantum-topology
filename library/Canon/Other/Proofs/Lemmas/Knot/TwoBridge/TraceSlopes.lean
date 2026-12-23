import Canon.Other.Proofs.Lemmas.Algebra.AbsolutelyIrreducible
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.SlopeTop
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# The trace at a slope as a polynomial in `c` and `y`

Along the moves of a continued fraction, from the traces `(2, y, c - y)` of a free pair, the trace
at the slope `(a, b)` is two for `a = 0`, has the part of highest degree `slopeTop (a, b)`, is at
`c = 0` the Chebyshev polynomial of index `a` up to sign, and for odd `a` it is two plus the
linear form of the abelian characters times a square.

## Main results

* `Canon.UnorientedVirtualTangleDiagram.isTwistStable_isSlopeTrace`
* `Canon.UnorientedVirtualTangleDiagram.hasSlopes_base`
-/

noncomputable section

open Polynomial

namespace Canon.UnorientedVirtualTangleDiagram

/-- The linear form that vanishes on the abelian characters, from the parity of a slope. -/
def abelianForm (b : ℤ) : ℤ[X][X] :=
  if Even b then X - C 2 else C (X - 2) - X

theorem prime_abelianForm (b : ℤ) : Prime (abelianForm b) := by
  rw [abelianForm]
  split_ifs
  · exact prime_X_sub_C _
  · rw [← neg_sub]; exact (Associated.refl _).neg_right.prime (prime_X_sub_C _)

/-- The properties of the trace at a slope. -/
structure IsSlopeTrace (v : ℤ × ℤ) (f : ℤ[X][X]) : Prop where
  vertical : v.1 = 0 → f = 2
  natDegree_top : v.1 ≠ 0 → (topHom ℤ f).natDegree = v.1.natAbs
  leadingCoeff_top : v.1 ≠ 0 → (topHom ℤ f).leadingCoeff = slopeTop v
  map_eval_zero : f.map (evalRingHom 0) =
    C (((v.1 + v.2 + 1).negOnePow : ℤˣ) : ℤ) * Chebyshev.C ℤ v.1
  square : Odd v.1 → ∃ g, f - 2 = abelianForm v.2 * g ^ 2

theorem isSlopeTrace_neg {v : ℤ × ℤ} {f : ℤ[X][X]} (h : IsSlopeTrace v f) :
    IsSlopeTrace (-v) f := by
  refine ⟨fun h0 => h.vertical (neg_eq_zero.1 h0), fun h0 => ?_, fun h0 => ?_, ?_, fun hodd => ?_⟩
  · rw [Prod.fst_neg, Int.natAbs_neg]; exact h.natDegree_top (neg_ne_zero.1 h0)
  · rw [slopeTop_neg]; exact h.leadingCoeff_top (neg_ne_zero.1 h0)
  · rw [h.map_eval_zero, Prod.fst_neg, Prod.snd_neg, Chebyshev.C_neg,
      (Int.negOnePow_eq_iff (v.1 + v.2 + 1) (-v.1 + -v.2 + 1)).2 ⟨v.1 + v.2, by ring⟩]
  · obtain ⟨g, hg⟩ := h.square (odd_neg.1 hodd)
    refine ⟨g, ?_⟩
    simpa [abelianForm] using hg

/-- A square times a prime, divided by a square, is the prime times a square. -/
theorem exists_eq_mul_sq {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {L g z h : R} (hL : Prime L) (hg : g ≠ 0) (e : L * g ^ 2 * z = h ^ 2) :
    ∃ k, z = L * k ^ 2 := by
  obtain ⟨h', rfl⟩ := hL.dvd_of_dvd_pow (⟨g ^ 2 * z, by linear_combination -e⟩ : L ∣ h ^ 2)
  have e' : g ^ 2 * z = L * h' ^ 2 := mul_left_cancel₀ hL.ne_zero (by linear_combination e)
  obtain ⟨g₁, h₁, d, hrel, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors g hg h'
  have e₁ : g₁ ^ 2 * z = L * h₁ ^ 2 :=
    mul_left_cancel₀ (pow_ne_zero 2 (left_ne_zero_of_mul hg)) (by linear_combination e')
  have hdvd : g₁ ^ 2 ∣ L := (hrel.pow).dvd_of_dvd_mul_right ⟨z, e₁.symm⟩
  obtain ⟨u, rfl⟩ := hL.irreducible.squarefree g₁ (by rwa [← sq])
  refine ⟨↑u⁻¹ * h₁, ?_⟩
  have hu : (↑u⁻¹ : R) * u = 1 := u.inv_mul
  linear_combination (↑u⁻¹ : R) ^ 2 * e₁ - z * (↑u⁻¹ * u + 1) * hu

section Top

theorem natDegree_two_mul_X_le : (2 * X : ℤ[X][X]).natDegree ≤ 1 :=
  natDegree_mul_le.trans (by simp)

theorem natDegree_four_mul_X_le : (4 * X : ℤ[X][X]).natDegree ≤ 1 :=
  natDegree_mul_le.trans (by simp)

/-- With two linear forms of leading coefficients adding to one, half a twist keeps the second. -/
theorem top_linear {A B : ℤ[X][X]} (hA : A.natDegree = 1) (hB : B.natDegree = 1)
    (hAB : A.leadingCoeff + B.leadingCoeff = 1) :
    (2 * X - 2 * A - B).natDegree = 1 ∧ (2 * X - 2 * A - B).leadingCoeff = B.leadingCoeff := by
  have hle : (2 * X - 2 * A - B).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) hB.le)
    · exact natDegree_two_mul_X_le
    · exact natDegree_mul_le.trans (by simp [hA])
  have hc : (2 * X - 2 * A - B).coeff 1 = B.leadingCoeff := by
    rw [leadingCoeff, hB]
    rw [leadingCoeff, leadingCoeff, hA, hB] at hAB
    simp only [coeff_sub, two_mul, coeff_add, coeff_X_one]
    linear_combination -2 * hAB
  have hne : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 fun h => by simp [h] at hB
  have hdeg := natDegree_eq_of_le_of_coeff_ne_zero hle (hc ▸ hne)
  exact ⟨hdeg, by rw [leadingCoeff, hdeg, hc]⟩

/-- The part of highest degree of a product equal to a square and lower terms. -/
theorem top_mul {A B Z U : ℤ[X][X]} {a : ℕ} (hA : A.natDegree = a) (ha : 2 ≤ a)
    (hB : B.natDegree < a)
    (e : Z * U = A ^ 2 + B ^ 2 - 2 * X * (A + B) + X ^ 2 + 4 * X - 4) :
    (Z * U).natDegree = 2 * a ∧ (Z * U).leadingCoeff = A.leadingCoeff ^ 2 := by
  have hA2 : (A ^ 2).natDegree = 2 * a := by rw [natDegree_pow, hA]
  have hrest : (B ^ 2 - 2 * X * (A + B) + X ^ 2 + 4 * X - 4).natDegree < 2 * a := by
    have h1 : (2 * X * (A + B) : ℤ[X][X]).natDegree ≤ 1 + a := natDegree_mul_le.trans
      (add_le_add natDegree_two_mul_X_le
        (natDegree_add_le_of_degree_le hA.le hB.le))
    have h2 : (B ^ 2).natDegree ≤ 2 * (a - 1) :=
      natDegree_pow_le_of_le 2 (Nat.le_sub_one_of_lt hB)
    have h3 : (4 * X : ℤ[X][X]).natDegree ≤ 1 := natDegree_four_mul_X_le
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt (lt_of_le_of_lt (natDegree_add_le _ _)
      (max_lt (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (lt_of_le_of_lt (natDegree_sub_le _ _)
        (max_lt (h2.trans_lt (by omega)) (h1.trans_lt (by omega))))
        ((natDegree_X_pow_le 2).trans_lt (by omega)))) (h3.trans_lt (by omega)))) ?_)
    rw [natDegree_ofNat]
    omega
  have e' : Z * U = A ^ 2 + (B ^ 2 - 2 * X * (A + B) + X ^ 2 + 4 * X - 4) := by rw [e]; ring
  rw [← hA2] at hrest
  rw [e', natDegree_add_eq_left_of_natDegree_lt hrest, leadingCoeff_add_of_degree_lt'
    (degree_lt_degree hrest), leadingCoeff_pow]
  exact ⟨hA2, rfl⟩

end Top

theorem slopeTop_add_slopeTop {v w : ℤ × ℤ} (hv : v.1.natAbs = 1) (hw : w.1.natAbs = 1)
    (h : Odd (v.2 + w.2)) : slopeTop v + slopeTop w = 1 := by
  rw [slopeTop_of_natAbs_eq_one hv, slopeTop_of_natAbs_eq_one hw]
  rw [Int.odd_add] at h
  rcases Int.even_or_odd v.2 with h' | h'
  · rw [if_pos h', if_neg fun hw' => Int.not_odd_iff_even.2 h' (h.2 hw')]; ring
  · rw [if_neg (Int.not_even_iff_odd.2 h'), if_pos (h.1 h')]; ring

/-- The product of the traces at the two slopes beside a pair. -/
theorem IsTraceTriple.mul_eq {R : Type*} [CommRing R] {c : R} {x : R × R × R}
    (h : IsTraceTriple c x) :
    (2 * c - x.1 * x.2.2 - x.2.1) * x.2.1 =
      x.1 ^ 2 + x.2.2 ^ 2 - 2 * c * (x.1 + x.2.2) + c ^ 2 + 4 * c - 4 := by
  unfold IsTraceTriple at h
  linear_combination -h

section Step

variable {v w : ℤ × ℤ} {x : ℤ[X][X] × ℤ[X][X] × ℤ[X][X]}

theorem HasSlopes.natAbs_eq_one (h : HasSlopes (C X) IsSlopeTrace x v w) :
    (v.1 = 0 → w.1.natAbs = 1 ∧ v.2.natAbs = 1) ∧ ((v + w).1 = 0 → v.1.natAbs = 1 ∧
      (v + w).2.natAbs = 1) := by
  have hd := h.det
  constructor <;> intro h0
  · simp only [slopeDet, h0, zero_mul, zero_sub, Int.natAbs_neg, Int.natAbs_mul] at hd
    exact mul_eq_one.1 hd
  · rw [show slopeDet v w = v.1 * (v + w).2 - (v + w).1 * v.2 by
      simp only [slopeDet, Prod.fst_add, Prod.snd_add]; ring, h0, zero_mul, sub_zero,
      Int.natAbs_mul] at hd
    exact mul_eq_one.1 hd

theorem IsSlopeTrace.natDegree_topHom {u : ℤ × ℤ} {f : ℤ[X][X]} (hf : IsSlopeTrace u f) :
    (topHom ℤ f).natDegree = u.1.natAbs := by
  by_cases hu : u.1 = 0
  · rw [hf.vertical hu, map_ofNat, natDegree_ofNat, hu, Int.natAbs_zero]
  · exact hf.natDegree_top hu

theorem topHom_twist (x : ℤ[X][X] × ℤ[X][X] × ℤ[X][X]) :
    topHom ℤ (2 * C X - x.1 * x.2.2 - x.2.1) =
      2 * X - topHom ℤ x.1 * topHom ℤ x.2.2 - topHom ℤ x.2.1 := by
  simp only [map_mul, map_sub, map_ofNat, topHom_C_X]

/-- The conclusion about the top after half a twist. -/
abbrev HasTopAfterTwist (v w : ℤ × ℤ) (x : ℤ[X][X] × ℤ[X][X] × ℤ[X][X]) : Prop :=
  ((v + v + w).1 = 0 → 2 * C X - x.1 * x.2.2 - x.2.1 = 2) ∧ ((v + v + w).1 ≠ 0 →
    (topHom ℤ (2 * C X - x.1 * x.2.2 - x.2.1)).natDegree = (v + v + w).1.natAbs ∧
    (topHom ℤ (2 * C X - x.1 * x.2.2 - x.2.1)).leadingCoeff = slopeTop (v + v + w))

theorem HasSlopes.top_step_of_fst_eq_zero (h : HasSlopes (C X) IsSlopeTrace x v w) (hp : v.1 = 0) :
    HasTopAfterTwist v w x := by
  obtain ⟨hv0, -⟩ := h.natAbs_eq_one
  obtain ⟨hq, hp'⟩ := hv0 hp
  have hr : (v + w).1.natAbs = 1 := by rwa [Prod.fst_add, hp, zero_add]
  have hzq : (v + v + w).1 = w.1 := by simp [hp]
  refine ⟨fun h0 => by omega, fun _ => ?_⟩
  have hA := h.thd.natDegree_topHom
  have hB := h.snd.natDegree_topHom
  have hsum : (topHom ℤ x.2.2).leadingCoeff + (topHom ℤ x.2.1).leadingCoeff = 1 := by
    rw [h.thd.leadingCoeff_top (by omega), h.snd.leadingCoeff_top (by omega)]
    refine slopeTop_add_slopeTop hr hq ?_
    rw [Prod.snd_add, Int.odd_iff]
    omega
  rw [topHom_twist, h.fst.vertical hp, map_ofNat]
  obtain ⟨h1, h2⟩ := top_linear (hA.trans hr) (hB.trans hq) hsum
  rw [h1, h2, h.snd.leadingCoeff_top (by omega), slopeTop_of_natAbs_eq_one hq,
    slopeTop_of_natAbs_eq_one (v := v + v + w) (by rw [hzq]; exact hq), hzq, hq]
  refine ⟨rfl, ?_⟩
  congr 1
  simp [Int.even_add]

theorem HasSlopes.top_step_of_sum_eq_zero (h : HasSlopes (C X) IsSlopeTrace x v w) (hp : v.1 ≠ 0)
    (hr : (v + w).1 = 0) : HasTopAfterTwist v w x := by
  obtain ⟨-, hr0⟩ := h.natAbs_eq_one
  obtain ⟨hp1, hr'⟩ := hr0 hr
  have hq : w.1.natAbs = 1 := by rw [Prod.fst_add] at hr; omega
  have hzp : (v + v + w).1 = v.1 := by simp only [Prod.fst_add] at hr ⊢; omega
  refine ⟨fun h0 => by omega, fun _ => ?_⟩
  have hA := h.fst.natDegree_topHom
  have hB := h.snd.natDegree_topHom
  have hsum : (topHom ℤ x.1).leadingCoeff + (topHom ℤ x.2.1).leadingCoeff = 1 := by
    rw [h.fst.leadingCoeff_top hp, h.snd.leadingCoeff_top (by omega)]
    refine slopeTop_add_slopeTop hp1 hq ?_
    rw [Prod.snd_add] at hr'
    rw [Int.odd_iff]
    omega
  rw [topHom_twist, h.thd.vertical hr, map_ofNat, mul_comm (topHom ℤ x.1)]
  obtain ⟨h1, h2⟩ := top_linear (hA.trans hp1) (hB.trans hq) hsum
  rw [h1, h2, h.snd.leadingCoeff_top (by omega), slopeTop_of_natAbs_eq_one hq,
    slopeTop_of_natAbs_eq_one (v := v + v + w) (by rw [hzp]; exact hp1), hzp, hp1]
  refine ⟨rfl, ?_⟩
  congr 1
  simp [Int.even_add]

theorem HasSlopes.top_step_of_same_side (h : HasSlopes (C X) IsSlopeTrace x v w)
    (hsame : 0 < v.1 * (v + w).1) : HasTopAfterTwist v w x := by
  have hp := left_ne_zero_of_mul hsame.ne'
  have hr := right_ne_zero_of_mul hsame.ne'
  have hlS := h.fst.leadingCoeff_top (left_ne_zero_of_mul hsame.ne')
  have hlR := h.thd.leadingCoeff_top (right_ne_zero_of_mul hsame.ne')
  have hdvr : (slopeDet v (v + w)).natAbs = 1 := by
    rw [← h.det]; congr 1; simp only [slopeDet, Prod.fst_add, Prod.snd_add]; ring
  have hS0 : topHom ℤ x.1 ≠ 0 := fun h0 =>
    slopeTop_ne_zero v (by rw [← hlS, h0, leadingCoeff_zero])
  have hR0 : topHom ℤ x.2.2 ≠ 0 := fun h0 =>
    slopeTop_ne_zero (v + w) (by rw [← hlR, h0, leadingCoeff_zero])
  have hdSR : (topHom ℤ x.1 * topHom ℤ x.2.2).natDegree = v.1.natAbs + (v + w).1.natAbs := by
    rw [natDegree_mul hS0 hR0, h.fst.natDegree_topHom, h.thd.natDegree_topHom]
  have habs : (v + v + w).1.natAbs = v.1.natAbs + (v + w).1.natAbs := by
    simp only [Prod.fst_add] at hsame ⊢
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hsame with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  refine ⟨fun h0 => by omega, fun _ => ?_⟩
  have hsmall : (2 * X - topHom ℤ x.2.1).natDegree < (topHom ℤ x.1 * topHom ℤ x.2.2).natDegree := by
    rw [hdSR]
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt natDegree_two_mul_X_le (by omega)
    · rw [h.snd.natDegree_topHom]
      simp only [Prod.fst_add] at hsame ⊢
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hsame with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hz' : topHom ℤ (2 * C X - x.1 * x.2.2 - x.2.1) =
      -(topHom ℤ x.1 * topHom ℤ x.2.2) + (2 * X - topHom ℤ x.2.1) := by rw [topHom_twist]; ring
  rw [← natDegree_neg (topHom ℤ x.1 * topHom ℤ x.2.2)] at hsmall
  rw [hz', natDegree_add_eq_left_of_natDegree_lt hsmall, leadingCoeff_add_of_degree_lt'
    (degree_lt_degree hsmall), natDegree_neg, hdSR, leadingCoeff_neg, leadingCoeff_mul, hlS, hlR,
    habs, add_assoc v v w, slopeTop_add hsame hdvr]
  exact ⟨rfl, rfl⟩

/-- On opposite sides the third slope is the sum of the two, with the first one turned. -/
theorem HasSlopes.top_snd (h : HasSlopes (C X) IsSlopeTrace x v w) (hopp : v.1 * (v + w).1 < 0) :
    (w.1.natAbs = v.1.natAbs + (v + w).1.natAbs ∧ w.1 ≠ 0) ∧
      (topHom ℤ x.2.1).leadingCoeff = -(slopeTop v * slopeTop (v + w)) ∧ topHom ℤ x.2.1 ≠ 0 := by
  have hlS := h.fst.leadingCoeff_top (left_ne_zero_of_mul hopp.ne)
  have hlR := h.thd.leadingCoeff_top (right_ne_zero_of_mul hopp.ne)
  have hq : w.1.natAbs = v.1.natAbs + (v + w).1.natAbs ∧ w.1 ≠ 0 := by
    simp only [Prod.fst_add] at hopp ⊢
    rcases mul_neg_iff.1 hopp with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hlT : (topHom ℤ x.2.1).leadingCoeff =
      -((topHom ℤ x.1).leadingCoeff * (topHom ℤ x.2.2).leadingCoeff) := by
    rw [h.snd.leadingCoeff_top hq.2, hlS, hlR, ← slopeTop_neg v]
    conv_lhs => rw [show w = -v + (v + w) by abel]
    refine slopeTop_add (by rw [Prod.fst_neg, neg_mul]; omega) ?_
    rw [← h.det, ← Int.natAbs_neg (slopeDet v w)]
    congr 1
    simp only [slopeDet, Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add]
    ring
  have hT0 : topHom ℤ x.2.1 ≠ 0 := fun h0 => by
    rw [h0, leadingCoeff_zero, eq_comm, neg_eq_zero, hlS, hlR] at hlT
    exact mul_ne_zero (slopeTop_ne_zero _) (slopeTop_ne_zero _) hlT
  exact ⟨hq, hlS ▸ hlR ▸ hlT, hT0⟩

theorem HasSlopes.top_step_of_lt (h : HasSlopes (C X) IsSlopeTrace x v w)
    (hopp : v.1 * (v + w).1 < 0) (hlt : (v + w).1.natAbs < v.1.natAbs) :
    HasTopAfterTwist v w x := by
  have hp := left_ne_zero_of_mul hopp.ne
  have hr := right_ne_zero_of_mul hopp.ne
  have hlS := h.fst.leadingCoeff_top (left_ne_zero_of_mul hopp.ne)
  obtain ⟨hq, hlT, hT0⟩ := h.top_snd hopp
  have hprod := congrArg (topHom ℤ) h.quadric.mul_eq
  simp only [map_mul, map_sub, map_add, map_pow, map_ofNat, topHom_C_X] at hprod
  rw [← topHom_twist] at hprod
  obtain ⟨h1, h2⟩ := top_mul (h.fst.natDegree_topHom) (by omega) (by rw [h.thd.natDegree_topHom]; exact hlt) hprod
  have hz0 : topHom ℤ (2 * C X - x.1 * x.2.2 - x.2.1) ≠ 0 := fun h0 => by
    rw [h0, zero_mul, natDegree_zero] at h1; omega
  rw [natDegree_mul hz0 hT0, h.snd.natDegree_topHom] at h1
  rw [leadingCoeff_mul, hlT, hlS] at h2
  have habs : (v + v + w).1.natAbs + w.1.natAbs = 2 * v.1.natAbs := by
    simp only [Prod.fst_add] at hopp hlt ⊢
    rcases mul_neg_iff.1 hopp with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  refine ⟨fun h0 => by omega, fun h0 => ⟨by omega, ?_⟩⟩
  have hsplit : slopeTop v = -(slopeTop (v + v + w) * slopeTop (v + w)) := by
    rw [← slopeTop_neg (v + w)]
    conv_lhs => rw [show v = v + v + w + -(v + w) by abel]
    refine slopeTop_add ?_ ?_
    · simp only [Prod.fst_add, Prod.fst_neg] at hopp hlt ⊢
      rcases mul_neg_iff.1 hopp with ⟨_, _⟩ | ⟨_, _⟩
      · exact mul_pos (by omega) (by omega)
      · exact mul_pos_of_neg_of_neg (by omega) (by omega)
    · rw [← h.det, ← Int.natAbs_neg (slopeDet v w)]
      congr 1
      simp only [slopeDet, Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add]
      ring
  refine mul_right_cancel₀ (neg_ne_zero.2 (mul_ne_zero (slopeTop_ne_zero v)
    (slopeTop_ne_zero (v + w)))) (h2.trans ?_)
  linear_combination slopeTop v * hsplit

theorem HasSlopes.top_step_of_gt (h : HasSlopes (C X) IsSlopeTrace x v w)
    (hopp : v.1 * (v + w).1 < 0) (hgt : v.1.natAbs < (v + w).1.natAbs) :
    HasTopAfterTwist v w x := by
  have hp := left_ne_zero_of_mul hopp.ne
  have hr := right_ne_zero_of_mul hopp.ne
  have hlR := h.thd.leadingCoeff_top (right_ne_zero_of_mul hopp.ne)
  obtain ⟨hq, hlT, hT0⟩ := h.top_snd hopp
  have hprod := congrArg (topHom ℤ) h.quadric.mul_eq
  simp only [map_mul, map_sub, map_add, map_pow, map_ofNat, topHom_C_X] at hprod
  rw [← topHom_twist] at hprod
  obtain ⟨h1, h2⟩ := top_mul (h.thd.natDegree_topHom) (by omega) (by rw [h.fst.natDegree_topHom]; exact hgt)
    (hprod.trans (by ring))
  have hz0 : topHom ℤ (2 * C X - x.1 * x.2.2 - x.2.1) ≠ 0 := fun h0 => by
    rw [h0, zero_mul, natDegree_zero] at h1; omega
  rw [natDegree_mul hz0 hT0, h.snd.natDegree_topHom] at h1
  rw [leadingCoeff_mul, hlT, hlR] at h2
  have habs : (v + v + w).1.natAbs + w.1.natAbs = 2 * (v + w).1.natAbs := by
    simp only [Prod.fst_add] at hopp hgt ⊢
    rcases mul_neg_iff.1 hopp with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  refine ⟨fun h0 => by omega, fun h0 => ⟨by omega, ?_⟩⟩
  have hsplit : slopeTop (v + w) = -(slopeTop (v + v + w) * slopeTop v) := by
    rw [← slopeTop_neg v]
    conv_lhs => rw [show v + w = v + v + w + -v by abel]
    refine slopeTop_add ?_ ?_
    · simp only [Prod.fst_add, Prod.fst_neg] at hopp hgt ⊢
      rcases mul_neg_iff.1 hopp with ⟨_, _⟩ | ⟨_, _⟩
      · exact mul_pos_of_neg_of_neg (by omega) (by omega)
      · exact mul_pos (by omega) (by omega)
    · rw [← h.det]
      congr 1
      simp only [slopeDet, Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add]
      ring
  refine mul_right_cancel₀ (neg_ne_zero.2 (mul_ne_zero (slopeTop_ne_zero v)
    (slopeTop_ne_zero (v + w)))) (h2.trans ?_)
  linear_combination slopeTop (v + w) * hsplit


theorem HasSlopes.top_step_of_eq (h : HasSlopes (C X) IsSlopeTrace x v w)
    (hopp : v.1 * (v + w).1 < 0) (heq : (v + w).1.natAbs = v.1.natAbs) :
    HasTopAfterTwist v w x := by
  have hlS := h.fst.leadingCoeff_top (left_ne_zero_of_mul hopp.ne)
  have hlR := h.thd.leadingCoeff_top (right_ne_zero_of_mul hopp.ne)
  obtain ⟨hq, hlT, hT0⟩ := h.top_snd hopp
  rw [← hlS, ← hlR] at hlT
  have hprod := congrArg (topHom ℤ) h.quadric.mul_eq
  simp only [map_mul, map_sub, map_add, map_pow, map_ofNat, topHom_C_X] at hprod
  rw [← topHom_twist] at hprod
  have hp1 : v.1.natAbs = 1 := by
    have hd := h.det
    have hdiv : v.1 ∣ slopeDet v w := by
      refine dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left ?_ _)
      simp only [Prod.fst_add] at hopp heq
      refine ⟨-2, ?_⟩
      rcases mul_neg_iff.1 hopp with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    exact Nat.dvd_one.1 (hd ▸ Int.natAbs_dvd_natAbs.2 hdiv)
  have hz0 : (v + v + w).1 = 0 := by
    simp only [Prod.fst_add] at hopp heq ⊢
    rcases mul_neg_iff.1 hopp with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  refine ⟨fun _ => ?_, fun h0 => absurd hz0 h0⟩
  have hT2 : (topHom ℤ x.2.1).natDegree = 2 := by rw [h.snd.natDegree_topHom, hq.1, heq, hp1]
  have hsum : (topHom ℤ x.1).leadingCoeff + (topHom ℤ x.2.2).leadingCoeff = 1 := by
    rw [hlS, hlR]
    refine slopeTop_add_slopeTop hp1 (heq.trans hp1) ?_
    have hd := h.det
    simp only [slopeDet, Prod.fst_add, Prod.snd_add] at hd hz0 ⊢
    rw [show w.1 = -2 * v.1 by omega] at hd
    rcases (show v.1 = 1 ∨ v.1 = -1 by omega) with e | e <;> rw [e] at hd <;> rw [Int.odd_iff] <;>
      omega
  set S := topHom ℤ x.1
  set R := topHom ℤ x.2.2
  set Z := topHom ℤ (2 * C X - x.1 * x.2.2 - x.2.1)
  have hS1 : S.natDegree = 1 := by rw [h.fst.natDegree_topHom, hp1]
  have hR1 : R.natDegree = 1 := by rw [h.thd.natDegree_topHom, heq, hp1]
  have hle : (Z * topHom ℤ x.2.1).natDegree ≤ 2 := by
    rw [hprod]
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le
        ((natDegree_add_le _ _).trans (max_le (natDegree_pow_le_of_le 2 hS1.le)
          (natDegree_pow_le_of_le 2 hR1.le))) ?_)) (natDegree_X_pow_le 2)))
            (natDegree_four_mul_X_le.trans one_le_two))) (by simp))
    exact natDegree_mul_le.trans (add_le_add natDegree_two_mul_X_le
      (natDegree_add_le_of_degree_le hS1.le hR1.le))
  have hcoeff : (Z * topHom ℤ x.2.1).coeff 2 = 2 * (topHom ℤ x.2.1).leadingCoeff := by
    rw [hprod, hlT, ← hlS, ← hlR] at *
    have h4 : (4 : ℤ[X][X]) = C 4 := (map_ofNat C 4).symm
    have h2' : (2 : ℤ[X][X]) = C 2 := (map_ofNat C 2).symm
    rw [leadingCoeff, hS1] at hsum ⊢
    rw [leadingCoeff, hR1] at hsum ⊢
    have hsq : ∀ P : ℤ[X][X], P.natDegree ≤ 1 → (P ^ 2).coeff 2 = P.coeff 1 ^ 2 := fun P hP =>
      coeff_pow_of_natDegree_le (m := 2) hP
    simp only [coeff_sub, coeff_add, h4, h2', mul_assoc, coeff_C_mul, coeff_X_mul, coeff_X_pow,
      coeff_X, coeff_C, hsq S hS1.le, hsq R hR1.le]
    simp only [if_pos, OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero, if_false]
    linear_combination (S.coeff 1 + R.coeff 1 - 1) * hsum
  have hT' : (topHom ℤ x.2.1).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hT0
  have hzne : Z ≠ 0 := fun h0 => by
    rw [h0, zero_mul, coeff_zero, eq_comm] at hcoeff
    exact mul_ne_zero two_ne_zero hT' hcoeff
  have hzdeg : Z.natDegree = 0 := by
    rw [natDegree_mul hzne hT0, hT2] at hle; omega
  obtain ⟨k, hk⟩ := natDegree_eq_zero.1 hzdeg
  refine topHom_injective ?_
  show Z = _
  rw [← hk, coeff_C_mul, ← hT2, ← leadingCoeff] at hcoeff
  rw [map_ofNat, ← hk, mul_right_cancel₀ hT' hcoeff, map_ofNat]

/-- The part of highest degree after half a twist. -/
theorem HasSlopes.top_step (h : HasSlopes (C X) IsSlopeTrace x v w) :
    HasTopAfterTwist v w x := by
  rcases eq_or_ne v.1 0 with hp | hp
  · exact h.top_step_of_fst_eq_zero hp
  rcases eq_or_ne (v + w).1 0 with hr | hr
  · exact h.top_step_of_sum_eq_zero hp hr
  rcases lt_or_gt_of_ne (mul_ne_zero hp hr) with hopp | hsame
  · rcases lt_trichotomy (v + w).1.natAbs v.1.natAbs with hlt | heq | hgt
    · exact h.top_step_of_lt hopp hlt
    · exact h.top_step_of_eq hopp heq
    · exact h.top_step_of_gt hopp hgt
  · exact h.top_step_of_same_side hsame

end Step

/-- Half a twist hands the properties on. -/
theorem isTwistStable_isSlopeTrace : IsTwistStable (C X : ℤ[X][X]) IsSlopeTrace where
  neg _ _ := isSlopeTrace_neg
  step v w x h := by
    obtain ⟨hvert, htop⟩ := h.top_step
    refine ⟨hvert, fun h0 => (htop h0).1, fun h0 => (htop h0).2, ?_, fun hodd => ?_⟩
    · simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat, map_C,
        coe_evalRingHom, eval_X, map_zero, mul_zero, h.fst.map_eval_zero, h.snd.map_eval_zero,
        h.thd.map_eval_zero, Prod.fst_add, Prod.snd_add]
      have hcheb := Chebyshev.C_mul_C ℤ v.1 (v.1 + w.1)
      rw [show v.1 - (v.1 + w.1) = -w.1 by ring, Chebyshev.C_neg,
        show v.1 + (v.1 + w.1) = v.1 + v.1 + w.1 by ring] at hcheb
      have hsgn : C (((v.1 + v.2 + 1).negOnePow : ℤˣ) : ℤ) *
          C (((v.1 + w.1 + (v.2 + w.2) + 1).negOnePow : ℤˣ) : ℤ) =
            (-C (((w.1 + w.2 + 1).negOnePow : ℤˣ) : ℤ) : ℤ[X]) := by
        rw [← C_mul, ← Units.val_mul, ← Int.negOnePow_add, ← C_neg, ← Units.val_neg,
          ← Int.negOnePow_succ,
          (Int.negOnePow_eq_iff _ (w.1 + w.2 + 1 + 1)).2 ⟨v.1 + v.2, by ring⟩]
      rw [(Int.negOnePow_eq_iff (v.1 + v.1 + w.1 + (v.2 + v.2 + w.2) + 1) (w.1 + w.2 + 1)).2
        ⟨v.1 + v.2, by ring⟩]
      linear_combination -(Chebyshev.C ℤ v.1 * Chebyshev.C ℤ (v.1 + w.1)) * hsgn +
        C (((w.1 + w.2 + 1).negOnePow : ℤˣ) : ℤ) * hcheb
    · have hw : Odd w.1 := by
        rw [Prod.fst_add, Prod.fst_add, Int.odd_iff] at hodd
        rw [Int.odd_iff]; omega
      obtain ⟨g, hg⟩ := h.snd.square hw
      have hg0 : g ≠ 0 := fun h0 => by
        have h1 := h.snd.natDegree_top (fun h1 => by simp [h1] at hw)
        rw [sub_eq_zero.1 (hg.trans (by rw [h0]; ring)), map_ofNat, natDegree_ofNat] at h1
        rw [Int.odd_iff] at hw
        omega
      have hb : abelianForm (v + v + w).2 = abelianForm w.2 := by
        simp [abelianForm, Int.even_add]
      rw [hb]
      refine exists_eq_mul_sq (h := x.1 + x.2.2 - C X) (prime_abelianForm _) hg0 ?_
      rw [← hg]
      have := h.quadric
      unfold IsTraceTriple at this
      linear_combination -this

/-- The traces of a free pair. -/
theorem hasSlopes_base :
    HasSlopes (C X : ℤ[X][X]) IsSlopeTrace (2, X, C X - X) (0, 1) (1, 0) := by
  have h2 : IsSlopeTrace ((0, 1) : ℤ × ℤ) 2 :=
    ⟨fun _ => rfl, fun h => absurd rfl h, fun h => absurd rfl h, by simp [Polynomial.map_ofNat],
      fun h => by simp at h⟩
  refine ⟨by simp [slopeDet], isTraceTriple_base _ _, h2, ?_, ?_⟩
  · refine ⟨fun h => by simp at h, fun _ => ?_, fun _ => ?_, by simp, fun _ => ⟨1, ?_⟩⟩
    · rw [topHom_X, natDegree_C_mul X_ne_zero, natDegree_X]; rfl
    · rw [topHom_X, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, mul_one,
        slopeTop_of_natAbs_eq_one (by simp), if_pos (by simp)]
    · simp [abelianForm, map_ofNat]
  · have hform : topHom ℤ (C X - X) = C (1 - X) * X := by
      rw [map_sub, topHom_C_X, topHom_X, C_sub, C_1]; ring
    have hne : (1 - X : ℤ[X]) ≠ 0 := sub_ne_zero.2 fun h => by simpa using congrArg natDegree h
    refine ⟨fun h => by simp at h, fun _ => ?_, fun _ => ?_, ?_, fun _ => ⟨1, ?_⟩⟩
    · rw [hform, natDegree_C_mul hne, natDegree_X]; rfl
    · rw [hform, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, mul_one,
        slopeTop_of_natAbs_eq_one (by simp), if_neg (by simp)]
    · simp
      norm_num
    · simp [abelianForm, map_sub, map_ofNat]
      ring

end Canon.UnorientedVirtualTangleDiagram

end
