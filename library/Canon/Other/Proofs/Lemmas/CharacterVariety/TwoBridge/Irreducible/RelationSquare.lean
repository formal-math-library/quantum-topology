import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Characters
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.TraceSlopes

/-!
# The relation polynomial is an abelian factor times a square

Two less than the trace at a slope with odd first entry `a` is, up to sign, the linear form of the
abelian characters times the square of a monic polynomial of degree `(|a| - 1) / 2` in `y`. The
part of highest degree of that polynomial is a product of powers of `y` and `c - y`. This holds of
the relation polynomial of a two-bridge knot and of the one in the pair at the other side of the
tangle; the parities and exponents come from the pair of the continued fraction.

## Main results

* `Canon.CharacterVariety.exists_squareRoot`
* `Canon.CharacterVariety.exists_slopes_endTraces`
-/

noncomputable section

open Polynomial

namespace Canon.CharacterVariety

open UnorientedVirtualTangleDiagram

/-- The degree in `y` of the trace at a slope and its leading coefficient. -/
theorem IsSlopeTrace.coeff_natAbs {v : ℤ × ℤ} {f : ℤ[X][X]} (h : IsSlopeTrace v f)
    (hv : v.1 ≠ 0) :
    f.natDegree = v.1.natAbs ∧ f.coeff v.1.natAbs = C (((v.1 + v.2 + 1).negOnePow : ℤˣ) : ℤ) := by
  have hdeg := h.natDegree_top hv
  have hle : f.natDegree ≤ v.1.natAbs := natDegree_le_iff_coeff_eq_zero.2 fun j hj => by
    by_contra hne
    have := natDegree_coeff_add_le_topHom hne
    omega
  have h0 := congrArg (coeff · v.1.natAbs) h.map_eval_zero
  rw [coeff_map, coeff_C_mul, ← Chebyshev.C_natAbs] at h0
  obtain ⟨hm, hn⟩ := monic_natDegree_chebyshevC ℤ (Int.natAbs_pos.2 hv)
  rw [show (Chebyshev.C ℤ (v.1.natAbs : ℤ)).coeff v.1.natAbs = 1 by
    conv_lhs => arg 2; rw [← hn]
    exact hm, mul_one] at h0
  have hne : f.coeff v.1.natAbs ≠ 0 := fun hne => by
    rw [hne, map_zero, eq_comm] at h0
    exact Units.ne_zero _ h0
  have hconst : (f.coeff v.1.natAbs).natDegree = 0 := by
    have := natDegree_coeff_add_le_topHom hne
    omega
  obtain ⟨k, hk⟩ := natDegree_eq_zero.1 hconst
  refine ⟨natDegree_eq_of_le_of_coeff_ne_zero hle hne, ?_⟩
  rw [← hk, coe_evalRingHom, eval_C] at h0
  rw [← hk, h0]

/-- A monic root of two less than the trace at a slope. -/
structure IsSquareRoot (v : ℤ × ℤ) (f Φ : ℤ[X][X]) : Prop where
  monic : Φ.Monic
  natDegree_eq : 2 * Φ.natDegree + 1 = v.1.natAbs
  sub_two : ∃ ε : ℤˣ, f - 2 = C (C (ε : ℤ)) * abelianForm v.2 * Φ ^ 2
  two_mul_rootMultiplicity_zero :
    2 * ((topHom ℚ (Φ.map (mapRingHom (Int.castRingHom ℚ)))).leadingCoeff.rootMultiplicity 0) =
      v.1.natAbs - slopeDistance v - if Even v.2 then 1 else 0
  two_mul_rootMultiplicity_one :
    2 * ((topHom ℚ (Φ.map (mapRingHom (Int.castRingHom ℚ)))).leadingCoeff.rootMultiplicity 1) =
      slopeDistance v - if Even v.2 then 0 else 1

theorem natDegree_abelianForm (b : ℤ) :
    (abelianForm b).natDegree = 1 ∧ (abelianForm b).leadingCoeff = if Even b then 1 else -1 := by
  simp only [abelianForm]
  split_ifs
  · exact ⟨natDegree_X_sub_C _, (monic_X_sub_C _).leadingCoeff⟩
  · rw [← neg_sub, natDegree_neg, leadingCoeff_neg, natDegree_X_sub_C,
      (monic_X_sub_C _).leadingCoeff]
    exact ⟨rfl, rfl⟩

theorem leadingCoeff_topHom_abelianForm (b : ℤ) :
    (topHom ℤ (abelianForm b)).leadingCoeff = if Even b then X else 1 - X := by
  rw [abelianForm]
  split_ifs
  · rw [map_sub, topHom_X, map_ofNat, map_ofNat, ← map_ofNat C 2,
      leadingCoeff_sub_of_degree_lt, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, mul_one]
    rw [degree_C_mul_X X_ne_zero]
    exact lt_of_le_of_lt degree_C_le zero_lt_one
  · rw [map_sub C, map_ofNat C, map_sub, map_sub, topHom_X, topHom_C_X, map_ofNat,
      ← map_ofNat C 2, sub_right_comm]
    have hne : (1 - X : ℤ[X]) ≠ 0 := sub_ne_zero.2 fun h => by simpa using congrArg natDegree h
    rw [show (X - C X * X : ℤ[X][X]) = C (1 - X) * X by rw [C_sub, C_1]; ring,
      leadingCoeff_sub_of_degree_lt, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, mul_one]
    rw [degree_C_mul_X hne]
    exact lt_of_le_of_lt degree_C_le zero_lt_one

theorem rootMultiplicity_slopeTop (v : ℤ × ℤ) :
    ((slopeTop v).map (Int.castRingHom ℚ)).rootMultiplicity 0 = v.1.natAbs - slopeDistance v ∧
      ((slopeTop v).map (Int.castRingHom ℚ)).rootMultiplicity 1 = slopeDistance v := by
  set i := v.1.natAbs - slopeDistance v
  set j := slopeDistance v
  have e : (slopeTop v).map (Int.castRingHom ℚ) =
      C ((-1) ^ (i + 1)) * ((X - C 0) ^ i * (X - C 1) ^ j) := by
    simp only [slopeTop, Polynomial.map_neg, Polynomial.map_mul, Polynomial.map_pow, map_X,
      Polynomial.map_sub, Polynomial.map_one, map_pow, map_neg, map_one, map_zero, sub_zero, i, j]
    rw [neg_pow (X : ℚ[X]), pow_succ (-1 : ℚ[X])]
    ring
  have hne : ((X - C (0 : ℚ)) ^ i * (X - C 1) ^ j) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _))
  rw [e]
  constructor <;>
    rw [rootMultiplicity_mul (mul_ne_zero (C_ne_zero.2 (pow_ne_zero _ (by norm_num))) hne),
      rootMultiplicity_C, zero_add, rootMultiplicity_mul hne, rootMultiplicity_X_sub_C_pow]
  · rw [rootMultiplicity_eq_zero (p := (X - C (1 : ℚ)) ^ j) (by simp), add_zero]
  · rw [rootMultiplicity_eq_zero (p := (X - C (0 : ℚ)) ^ i) (by simp), zero_add]

/-- Two less than the trace at a slope with odd first entry is the abelian form times a square. -/
theorem exists_squareRoot {v : ℤ × ℤ} {f : ℤ[X][X]} (h : IsSlopeTrace v f) (hodd : Odd v.1) :
    ∃ Φ, IsSquareRoot v f Φ := by
  have hv : v.1 ≠ 0 := fun h0 => by simp [h0] at hodd
  have hn1 : 1 ≤ v.1.natAbs := Int.natAbs_pos.2 hv
  obtain ⟨g, hg⟩ := h.square hodd
  obtain ⟨hdeg, hcoeff⟩ := IsSlopeTrace.coeff_natAbs h hv
  have hdeg2 : (f - 2).natDegree = v.1.natAbs := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_ofNat, hdeg]; exact hn1), hdeg]
  have hlead : (f - 2).leadingCoeff = C (((v.1 + v.2 + 1).negOnePow : ℤˣ) : ℤ) := by
    rw [leadingCoeff, hdeg2, coeff_sub, hcoeff, ← map_ofNat C 2, coeff_C, if_neg (by omega),
      sub_zero]
  obtain ⟨hK1, hK2⟩ := natDegree_abelianForm v.2
  have hK0 : abelianForm v.2 ≠ 0 := (prime_abelianForm _).ne_zero
  have hg0 : g ≠ 0 := fun h0 => by
    rw [hg, h0, zero_pow two_ne_zero, mul_zero, natDegree_zero] at hdeg2
    omega
  rw [hg, natDegree_mul hK0 (pow_ne_zero 2 hg0), natDegree_pow, hK1] at hdeg2
  rw [hg, leadingCoeff_mul, leadingCoeff_pow, hK2] at hlead
  have hunit : IsUnit g.leadingCoeff := by
    refine (isUnit_pow_iff two_ne_zero).1 (isUnit_of_mul_isUnit_right
      (x := if Even v.2 then (1 : ℤ[X]) else -1) (hlead ▸ ?_))
    exact isUnit_C.2 (Units.isUnit _)
  obtain ⟨u, hu, hug⟩ := isUnit_iff.1 hunit
  obtain ⟨w, rfl⟩ := hu
  have hw : (w : ℤ) * w = 1 := by rw [← Units.val_mul, Int.units_mul_self]; rfl
  set Φ := C (C (w : ℤ)) * g
  have hΦm : Φ.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, ← hug, ← C_mul, hw, C_1]
  have hsq : f - 2 = C (C ((1 : ℤˣ) : ℤ)) * abelianForm v.2 * Φ ^ 2 := by
    rw [Units.val_one, C_1, C_1, one_mul, hg]
    have : (C (C (w : ℤ)) : ℤ[X][X]) ^ 2 = 1 := by rw [sq, ← C_mul, ← C_mul, hw, C_1, C_1]
    linear_combination -(abelianForm v.2 * g ^ 2) * this
  have hΦdeg : Φ.natDegree = g.natDegree :=
    natDegree_C_mul (C_ne_zero.2 (Units.ne_zero w))
  -- the part of highest degree
  have hdegf : (topHom ℤ (f - 2)).natDegree = v.1.natAbs := by
    rw [map_sub, map_ofNat, natDegree_sub_eq_left_of_natDegree_lt (by
      rw [natDegree_ofNat, h.natDegree_top hv]; exact hn1), h.natDegree_top hv]
  have htop : (topHom ℤ (f - 2)).leadingCoeff = slopeTop v := by
    rw [map_sub, map_ofNat, leadingCoeff_sub_of_degree_lt
      (degree_lt_degree (by rw [natDegree_ofNat, h.natDegree_top hv]; exact hn1)),
      h.leadingCoeff_top hv]
  rw [hsq, Units.val_one, C_1, C_1, one_mul, map_mul, leadingCoeff_mul,
    leadingCoeff_topHom_abelianForm, map_pow, leadingCoeff_pow] at htop
  have hι : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  set P := (topHom ℚ (Φ.map (mapRingHom (Int.castRingHom ℚ)))).leadingCoeff
  have hP : P = (topHom ℤ Φ).leadingCoeff.map (Int.castRingHom ℚ) := by
    simp only [P]
    rw [topHom_map, leadingCoeff_map_of_injective (map_injective _ hι), coe_mapRingHom]
  have hPne : P ≠ 0 := by
    rw [hP, Polynomial.map_ne_zero_iff hι, leadingCoeff_ne_zero]
    exact (map_ne_zero_iff _ topHom_injective).2 hΦm.ne_zero
  have hmap := congrArg (Polynomial.map (Int.castRingHom ℚ)) htop
  rw [Polynomial.map_mul, Polynomial.map_pow, ← hP] at hmap
  obtain ⟨h0, h1⟩ := rootMultiplicity_slopeTop v
  have hLne : (if Even v.2 then X else (1 - X : ℤ[X])).map (Int.castRingHom ℚ) ≠ 0 := fun h' => by
    rw [h', zero_mul, eq_comm, Polynomial.map_eq_zero_iff hι] at hmap
    exact slopeTop_ne_zero v hmap
  have key : ∀ t : ℚ, 2 * P.rootMultiplicity t = ((slopeTop v).map
      (Int.castRingHom ℚ)).rootMultiplicity t -
        ((if Even v.2 then X else (1 - X : ℤ[X])).map (Int.castRingHom ℚ)).rootMultiplicity t := by
    intro t
    rw [← hmap, rootMultiplicity_mul (mul_ne_zero hLne (pow_ne_zero 2 hPne)), sq,
      rootMultiplicity_mul (mul_ne_zero hPne hPne)]
    omega
  have hL : ∀ t : ℚ, ((if Even v.2 then X else (1 - X : ℤ[X])).map
      (Int.castRingHom ℚ)).rootMultiplicity t =
        if t = (if Even v.2 then 0 else 1) then 1 else 0 := by
    intro t
    split_ifs with hb ht ht
    · subst ht
      rw [map_X, ← sub_zero X, ← C_0, rootMultiplicity_X_sub_C_self]
    · rw [map_X]
      exact rootMultiplicity_eq_zero (by simpa using ht)
    · subst ht
      rw [Polynomial.map_sub, Polynomial.map_one, map_X, show (1 - X : ℚ[X]) = C (-1) * (X - C 1) by
          rw [C_neg, C_1]; ring,
        rootMultiplicity_mul (mul_ne_zero (C_ne_zero.2 (by norm_num)) (X_sub_C_ne_zero _)),
        rootMultiplicity_C, rootMultiplicity_X_sub_C_self]
    · rw [Polynomial.map_sub, Polynomial.map_one, map_X]
      exact rootMultiplicity_eq_zero (by simpa [sub_eq_zero] using Ne.symm ht)
  refine ⟨Φ, hΦm, by omega, ⟨1, hsq⟩, ?_, ?_⟩
  · rw [key, h0, hL]
    by_cases hb : Even v.2 <;> simp [hb]
  · rw [key, h1, hL]
    by_cases hb : Even v.2 <;> simp [hb]

/-- The slopes of the first trace of a rational tangle in either pair of generators: the pair of
the fraction for the pair at the other side, and its inverse modulo the denominator for the free
pair. Any property that half twists hand on holds at them. -/
theorem exists_slopes_endTraces (l : List ℤ) :
    ∃ m : ℤ, ((continuedFractionPair l).2 ∣ m * (continuedFractionPair l).1 - 1 ∨
        (continuedFractionPair l).2 ∣ m * (continuedFractionPair l).1 + 1) ∧
      ∀ G : ℤ × ℤ → ℤ[X][X] → Prop, IsTwistStable (C X) G →
        HasSlopes (C X) G (2, X, C X - X) (0, 1) (1, 0) →
        G ((continuedFractionPair l).2, m) (endTraces (C X : ℤ[X][X]) X true l).1 ∧
        G ((continuedFractionPair l).2, (continuedFractionPair l).1)
          (undoTraces (C X : ℤ[X][X]) true l (2, X, C X - X)).1 := by
  obtain ⟨A, B, C', D, hdet, hBD, hG⟩ :=
    exists_slopes_moveTraces (R := ℤ[X][X]) (c := C X) true l
  simp only [if_true] at hBD
  refine ⟨A, ?_, fun G hstable hbase => ?_⟩
  · obtain ⟨hB, hD⟩ := hBD
    rcases Int.natAbs_eq_iff.1 hdet with hd | hd <;> rw [hD, hB] at hd <;> push_cast at hd
    · exact .inr ⟨-C', by linear_combination -hd⟩
    · exact .inl ⟨-C', by linear_combination -hd⟩
  obtain ⟨h1, h2⟩ := hG G hstable _ _ _ hbase
  rw [← endTraces_eq_moveTraces] at h1
  refine ⟨?_, ?_⟩
  · convert h1.fst using 1
    ext <;> simp [hBD.1]
  · have := hstable.neg _ _ h2.fst
    convert this using 1
    ext <;> simp [hBD.1, hBD.2]

end Canon.CharacterVariety

end
