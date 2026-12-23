/-
The lowest power of the Jones polynomial of an A-adequate diagram and the top of its bracket.
-/
import Canon.ColoredJones.Tail.Normalisation
import Canon.Lemmas.Diagram.CableCircles
import Canon.Lemmas.Diagram.UnitCircleStateSum
import Canon.Lemmas.LinkPoly.JonesParity
import Canon.Lemmas.SkeinStructure.StateSurface.JonesCoefficient

/-!
# The top of the bracket of an A-adequate diagram

For a connected `A`-adequate diagram with `c` crossings, writhe `w` and `v` circles in its all-`A`
state, the Jones polynomial in `T = t ^ (1 / 2) = A ^ (-2)` starts at the power `k` with
`2 k = 3 w - (c + 2 v - 2)` and only has powers of the parity of `k`; the coefficient of the
bracket four steps below its top is read off from the coefficient of `T ^ (k + 2)`.

* `SkeinStructure.StateGraph.two_mul_eq_of_isLeast_jones`: the lowest power.
* `SkeinStructure.StateGraph.even_sub_of_coeff_jones_ne_zero`: the parity of the powers.
* `SkeinStructure.StateGraph.unitCircleBracket_top`: the bracket with the value `1` on a circle.
* `SkeinStructure.StateGraph.abs_coeff_topNormalised_kauffmanBracket`: four steps below the top.
-/

noncomputable section

open Diagram LinkPoly LaurentPolynomial

namespace SkeinStructure.StateGraph

variable {D : PD}

/-- The coefficients of the bracket in terms of those of the Jones polynomial, near the top. -/
theorem coeff_kauffmanBracket_eq (o : D.Orientation) (hc : D.IsConnected) (j : ℤ) :
    (kauffmanBracket D).coeff (-2 * j + 2 + 3 * D.writhe o) =
      (-1) ^ (D.writhe o).natAbs * (-(jones D o).coeff j - (jones D o).coeff (j - 2)) := by
  have h := delta_mul_eval₂_jonesSum D o hc.crossing_or_loop
  change (-T 2 - T (-2)) *
      eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-2)).unit (jones D o) =
    (-1) ^ (D.writhe o).natAbs * T (-3 * D.writhe o) * kauffmanBracket D at h
  rw [sub_mul, neg_mul] at h
  have h' := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff (-2 * j + 2)) h
  simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_neg,
    Finsupp.sub_apply, Finsupp.neg_apply, StateSum.coeff_T_mul] at h'
  rw [show (-2 * j + 2 - 2 : ℤ) = -2 * j by ring,
    show (-2 * j + 2 - -2 : ℤ) = -2 * (j - 2) by ring, (coeff_eval₂_T_neg_two _ _).1,
    (coeff_eval₂_T_neg_two _ _).1, show ((-1) ^ (D.writhe o).natAbs : ℤ[T;T⁻¹]) =
      C ((-1) ^ (D.writhe o).natAbs : ℤ) by simp, mul_assoc, ← LaurentPolynomial.smul_eq_C_mul,
    AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, StateSum.coeff_T_mul] at h'
  rw [show -2 * j + 2 + 3 * D.writhe o = -2 * j + 2 - (-3 * D.writhe o) by ring, h', ← mul_assoc,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- **The lowest power**: `2 k = 3 w - (c + 2 v - 2)`. -/
theorem two_mul_eq_of_isLeast_jones (o : D.Orientation) (hc : D.IsConnected) (hA : D.IsAAdequate)
    {k : ℤ} (hk : IsLeast {j | (jones D o).coeff j ≠ 0} k) :
    2 * k = 3 * D.writhe o -
      ((D.numCrossings : ℤ) + 2 * (D.numCircles fun _ => false : ℕ) - 2) := by
  set M : ℤ := (D.numCrossings : ℤ) + 2 * (D.numCircles fun _ => false : ℕ) with hM
  have htop := D.coeff_kauffmanBracket_top_ne_zero (D.isAAdequate_iff_dartCircle_ne.1 hA)
  have habove : ∀ j : ℤ, (kauffmanBracket D).coeff j ≠ 0 → j ≤ M := by
    intro j hj
    rw [kauffmanBracket_eq_stateSum] at hj
    have h := (StateSum.stateSum_supportedIn D.lipschitz_numCircles j hj).2
    rw [stateOf_empty, Fintype.card_fin] at h
    exact h
  have hlow : ∀ j < k, (jones D o).coeff j = 0 := fun j hj => by
    by_contra h
    exact absurd (hk.2 h) (not_le.2 hj)
  have hk0 : (jones D o).coeff k ≠ 0 := hk.1
  have hle : -2 * k + 2 + 3 * D.writhe o ≤ M := by
    refine habove _ ?_
    rw [coeff_kauffmanBracket_eq o hc, hlow (k - 2) (by omega), sub_zero]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (neg_ne_zero.2 hk0)
  rcases hle.lt_or_eq with hlt | heq
  · exfalso
    rcases Int.even_or_odd (M - 3 * D.writhe o) with ⟨i, hi⟩ | ⟨i, hi⟩
    · apply htop
      rw [show (D.numCrossings : ℤ) + 2 * (D.numCircles fun _ => false : ℕ) =
          -2 * (1 - i) + 2 + 3 * D.writhe o by omega, coeff_kauffmanBracket_eq o hc,
        hlow _ (by omega), hlow _ (by omega)]
      simp
    · rw [LinkPoly.writhe_eq_sub] at hi
      have hn := LinkPoly.card_pos_add_card_neg D o
      omega
  · omega

/-- **The powers of the Jones polynomial have one parity.** -/
theorem even_sub_of_coeff_jones_ne_zero (o : D.Orientation) (hc : D.IsConnected) {k j : ℤ}
    (hk : (jones D o).coeff k ≠ 0) (hj : (jones D o).coeff j ≠ 0) : Even (j - k) := by
  have hn : 0 < D.numComponentsB := Nat.pos_of_ne_zero fun h => by
    have := D.numComponents_eq_zero_iff.1 h
    have := hc.crossing_or_loop
    omega
  have hpar : ∀ i : ℤ, (jones D o).coeff i ≠ 0 → Odd (i + D.numComponentsB) := fun i hi =>
    Int.not_even_iff_odd.1 fun he => hi (jonesSum_coeff_eq_zero D.isPlanar hn o i he)
  obtain ⟨a, ha⟩ := hpar j hj
  obtain ⟨b, hb⟩ := hpar k hk
  exact ⟨a - b, by omega⟩

/-- The bracket is `δ` times the one with the value `1` on a circle. -/
theorem kauffmanBracket_eq_delta_mul (h : 0 < D.numCrossings ∨ 0 < D.loops) :
    kauffmanBracket D = (-T 2 - T (-2)) * unitCircleBracket D := by
  rw [kauffmanBracket, bracketAt, unitCircleBracket, Finset.mul_sum, inv_unit_T,
    IsUnit.unit_spec]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [T_pow, T_pow, ← T_add, mul_left_comm, ← pow_succ',
    Nat.sub_add_cancel (numCircles_pos h s), T_pow, T_pow]
  push_cast
  ring_nf

/-- **The top of the bracket with the value `1` on a circle**: it is `± A ^ M` with
`M = c + 2 v - 2`, the exponents are congruent to `M` modulo `4`, and at `M - 4` stands `± β'`. -/
theorem unitCircleBracket_top (o : D.Orientation) (hc : D.IsConnected) (hA : D.IsAAdequate)
    (M : ℤ) (hM' : M = (D.numCrossings : ℤ) + 2 * (D.numCircles fun _ => false : ℕ) - 2) :
    |(unitCircleBracket D).coeff M| = 1 ∧
      (∀ j, (unitCircleBracket D).coeff j ≠ 0 → j ≤ M ∧ 4 ∣ M - j) ∧
      ∀ k : ℤ, IsLeast {j | (jones D o).coeff j ≠ 0} k →
        |(unitCircleBracket D).coeff (M - 4)| = |(jones D o).coeff (k + 2)| := by
  set g := eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-2)).unit (jones D o) with hg
  set u : ℤ := (-1) ^ (D.writhe o).natAbs with hu
  have hu2 : u * u = 1 := by rw [hu, ← mul_pow]; simp
  have habs : |u| = 1 := by rw [hu, abs_pow, abs_neg, abs_one, one_pow]
  have h := delta_mul_eval₂_jonesSum D o hc.crossing_or_loop
  change (-T 2 - T (-2)) * g =
    (-1) ^ (D.writhe o).natAbs * T (-3 * D.writhe o) * kauffmanBracket D at h
  obtain ⟨ε, k, hε, hk, hεk, -⟩ := exists_jones_coefficients o hc hA
  have hM := two_mul_eq_of_isLeast_jones o hc hA hk
  set b : ℤ[T;T⁻¹] := C u * T (3 * D.writhe o) * g with hb
  have hcoeff : ∀ i : ℤ, b.coeff i = u * g.coeff (i - 3 * D.writhe o) := fun i => by
    rw [hb, mul_assoc, ← LaurentPolynomial.smul_eq_C_mul, AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, smul_eq_mul, StateSum.coeff_T_mul]
  have hb' : kauffmanBracket D = (-T 2 - T (-2)) * b := by
    have hC : ((-1) ^ (D.writhe o).natAbs : ℤ[T;T⁻¹]) = C u := by simp [hu]
    have hCu : (C u : ℤ[T;T⁻¹]) * C u = 1 := by rw [← map_mul, hu2, map_one]
    have hT : T (3 * D.writhe o) * T (-3 * D.writhe o) = (1 : ℤ[T;T⁻¹]) := by
      rw [← T_add, show 3 * D.writhe o + -3 * D.writhe o = 0 by ring, T_zero]
    calc kauffmanBracket D
        = (C u * C u) * (T (3 * D.writhe o) * T (-3 * D.writhe o)) * kauffmanBracket D := by
          rw [hCu, hT, one_mul, one_mul]
      _ = C u * T (3 * D.writhe o) * ((-T 2 - T (-2)) * g) := by rw [h, hC]; ring
      _ = (-T 2 - T (-2)) * b := by rw [hb]; ring
  have hδ : (-T 2 - T (-2) : ℤ[T;T⁻¹]) ≠ 0 := fun h0 =>
    algebraMap_loopValue_ne_zero (by rw [h0, map_zero])
  rw [← mul_left_cancel₀ hδ
    (hb'.symm.trans (kauffmanBracket_eq_delta_mul hc.crossing_or_loop))]
  subst hM'
  refine ⟨?_, fun j hj => ?_, fun k' hk' => ?_⟩
  · rw [hcoeff, show (D.numCrossings : ℤ) + 2 * (D.numCircles fun _ => false : ℕ) - 2 -
      3 * D.writhe o = -2 * k by omega, hg, (coeff_eval₂_T_neg_two _ k).1, hεk, abs_mul, habs]
    rcases hε with rfl | rfl <;> simp
  · rw [hcoeff] at hj
    have hj' : g.coeff (j - 3 * D.writhe o) ≠ 0 := fun h0 => hj (by rw [h0, mul_zero])
    by_cases hd : (2 : ℤ) ∣ j - 3 * D.writhe o
    · obtain ⟨i, hi⟩ := hd
      rw [hi, show 2 * i = -2 * -i by ring, hg, (coeff_eval₂_T_neg_two _ _).1] at hj'
      have h1 := hk.2 hj'
      obtain ⟨a, ha⟩ := even_sub_of_coeff_jones_ne_zero o hc hk.1 hj'
      exact ⟨by omega, a, by omega⟩
    · exact absurd ((coeff_eval₂_T_neg_two _ _).2 hd) hj'
  · obtain rfl := hk.unique hk'
    rw [hcoeff, show (D.numCrossings : ℤ) + 2 * (D.numCircles fun _ => false : ℕ) - 2 - 4 -
      3 * D.writhe o = -2 * (k + 2) by omega, hg, (coeff_eval₂_T_neg_two _ _).1, abs_mul, habs,
      one_mul]

/-- **Four steps below the top of the bracket**: after dividing by the top term the coefficient
exceeds `1`, the one of the unknot, by `± β'`. -/
theorem abs_coeff_topNormalised_kauffmanBracket (o : D.Orientation) (hc : D.IsConnected)
    (hA : D.IsAAdequate) {k : ℤ} (hk : IsLeast {j | (jones D o).coeff j ≠ 0} k) :
    |PowerSeries.coeff 4 (topNormalised (kauffmanBracket D)) - 1| =
      |(jones D o).coeff (k + 2)| := by
  have hM := two_mul_eq_of_isLeast_jones o hc hA hk
  have htop := D.coeff_kauffmanBracket_top_ne_zero (D.isAAdequate_iff_dartCircle_ne.1 hA)
  have hE : topExponent (kauffmanBracket D) =
      (D.numCrossings : ℤ) + 2 * (D.numCircles fun _ => false : ℕ) := by
    have hle : ∀ j ∈ (kauffmanBracket D).coeff.support,
        j ≤ (D.numCrossings : ℤ) + 2 * (D.numCircles fun _ => false : ℕ) := by
      intro j hj
      rw [Finsupp.mem_support_iff, kauffmanBracket_eq_stateSum] at hj
      have h := (StateSum.stateSum_supportedIn D.lipschitz_numCircles j hj).2
      rwa [stateOf_empty, Fintype.card_fin] at h
    have hmax : (kauffmanBracket D).coeff.support.max =
        (((D.numCrossings : ℤ) + 2 * (D.numCircles fun _ => false : ℕ) : ℤ) : WithBot ℤ) :=
      le_antisymm (Finset.max_le fun j hj => WithBot.coe_le_coe.2 (hle j hj))
        (Finset.le_max (Finsupp.mem_support_iff.2 htop))
    rw [topExponent, hmax]
    rfl
  obtain ⟨ε, k', hε, hk', hεk, -⟩ := exists_jones_coefficients o hc hA
  obtain rfl := hk.unique hk'
  have hlow : (jones D o).coeff (k - 2) = 0 := by
    by_contra h
    have := hk.2 h
    omega
  have h2 := coeff_kauffmanBracket_eq o hc (k + 2)
  have h0 := coeff_kauffmanBracket_eq o hc k
  rw [hlow, sub_zero, hεk] at h0
  rw [add_sub_cancel_right, hεk] at h2
  rw [topNormalised, PowerSeries.coeff_mk, hE,
    show (D.numCrossings : ℤ) + 2 * (D.numCircles fun _ => false : ℕ) =
      -2 * k + 2 + 3 * D.writhe o by omega, h0,
    show -2 * k + 2 + 3 * D.writhe o - ((4 : ℕ) : ℤ) = -2 * (k + 2) + 2 + 3 * D.writhe o by
      push_cast; ring, h2]
  rcases hε with rfl | rfl <;> rcases neg_one_pow_eq_or ℤ (D.writhe o).natAbs with h | h <;>
    rw [h] <;> norm_num

end SkeinStructure.StateGraph
