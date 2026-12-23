/-
The contractions at a crossing and at an edge of a closed braid diagram.
-/
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.CrossingFactor
import Canon.Lemmas.SpineCalculus.Dilogarithm.Orthogonality

/-!
# The contractions at a crossing and at an edge

The four tetrahedra at a crossing have one triple of roots. Summing over the states of their
shared faces leaves `N` times a character times a function of the ratio `u` alone, which is
continuous at `1`, with value there the entry of Kashaev's R-matrix or of its inverse. The two
tetrahedra of an edge force the two sides of each of its ends to have one state, and then leave
such a function too; `h` and the powers of the other ratio cancel exactly.

## Main definitions

* `SpineCalculus.Dilogarithm.crossingEntry`: what is left of a crossing, up to `N` and brackets.
* `SpineCalculus.Dilogarithm.pairFactor`: what is left of an edge off the cut.

## Main results

* `SpineCalculus.Dilogarithm.sum_posCrossing`, `sum_negCrossing`: the crossings.
* `SpineCalculus.Dilogarithm.sum_pair`, `sum_cutPair`: the edges.
-/

noncomputable section

open Finset QuantumHyperbolic Matrix

namespace SpineCalculus.Dilogarithm

variable {N : ℕ} [NeZero N]

/-- What is left of a crossing of either sign at the states `a, b` of the ends coming in and
`c, d` of those going out, as a function of the ratio `u`. -/
def crossingEntry (u : ℂ) (pos : Bool) (a b c d : ZMod N) : ℂ :=
  bif pos then chi N (1 + (d - a) + (b - c) * (d - a)) *
      crossingFactor u (c - d - 1) (b - a) (c - a) (b - d)
    else chi N ((a - d) * (b - c) - b + c - 1) *
      crossingFactor u (d - b) (a - c) (d - c + 1) (a - b)

/-- The entry of a crossing is continuous at `1`. -/
theorem continuousAt_crossingEntry (pos : Bool) (a b c d : ZMod N) :
    ContinuousAt (fun u => crossingEntry u pos a b c d) 1 := by
  cases pos <;> exact continuousAt_const.mul (continuousAt_crossingFactor _ _ _ _)

/-- What is left of an edge off the cut at the difference `m` of the states of its ends. -/
def pairFactor (u : ℂ) (m : ZMod N) : ℂ :=
  geomMean N u * if m = 0 then 1 else (1 - u) / (1 - u * chi N m)

/-- The factor of an edge is continuous at `1`. -/
theorem continuousAt_pairFactor (m : ZMod N) : ContinuousAt (fun u => pairFactor u m) 1 := by
  unfold pairFactor
  refine continuous_geomMean.continuousAt.mul ?_
  split_ifs with h
  · exact continuousAt_const
  · exact ContinuousAt.div (by fun_prop) (by fun_prop) (one_sub_chi_ne_zero h)

/-- The factor of an edge at `1` is the Kronecker symbol. -/
theorem pairFactor_one (m : ZMod N) : pairFactor 1 m = if m = 0 then 1 else 0 := by
  simp [pairFactor, geomMean_one]

/-- A tetrahedron against one of the other sign: `h` cancels. -/
theorem two_entries_eq {H : ℂ} (hH : H ≠ 0) (r r' G x x' A C : ℂ) :
    r * H * x * A * (r' * (G / H) * x' / C) = r * r' * G * (x * x') * (A / C) := by
  linear_combination (r * r' * G * (x * x') * (A / C)) * mul_inv_cancel₀ hH

/-- The same two in the other order. -/
theorem two_entries_eq' {H : ℂ} (hH : H ≠ 0) (r r' G x x' A C : ℂ) :
    r' * (G / H) * x' / C * (r * H * x * A) = r * r' * G * (x * x') * (A / C) := by
  rw [mul_comm, two_entries_eq hH]

omit [NeZero N] in
/-- The ratio with the sign of the other. -/
theorem neg_div_inv_eq (q₀ q₂ : ℂ) : -q₂ / q₀ = (-q₀ / q₂)⁻¹ := by
  rw [inv_div, div_neg, neg_div]

variable {q : Fin 3 → ℂ} {P P' : Prop} [Decidable P] [Decidable P']
  (hN : Odd N) (hq : q 0 ^ N + q 1 ^ N + q 2 ^ N = 0) (hne : ∀ i, q i ≠ 0) (hP : P) (hP' : ¬ P')

include hN hq hne hP hP'

/-- The four tetrahedra of a positive crossing, summed over the states of the faces of the poles
and the two points of the crossing. -/
theorem sum_posCrossing (a b c d : ZMod N) :
    ∑ i, ∑ j, ∑ k, ∑ l,
        dilogEntry N P q 0 1 a i b j * dilogEntry N P q 2 (-1) d l c k *
          (dilogEntry N P' q 0 0 a i c k * dilogEntry N P' q 0 0 d l b j) =
      (N : ℂ) * chi N (half N * (a + b - c - d) - 1) * geomMean N (-(q 1) / q 2) ^ 2 *
        crossingEntry (-(q 1) / q 2) true a b c d := by
  simp only [dilogEntry_pos_eq hP, dilogEntry_neg_eq hP']
  set u := -(q 1) / q 2 with hu
  set v := -(q 0) / q 2 with hv
  have hu0 : u ≠ 0 := div_ne_zero (neg_ne_zero.2 (hne 1)) (hne 2)
  have hv0 : v ≠ 0 := div_ne_zero (neg_ne_zero.2 (hne 0)) (hne 2)
  have hc : u ^ N + v ^ N = 1 := curve_of_roots hN hq (hne 2)
  have hH : dilogH N u⁻¹ ≠ 0 := dilogH_ne_zero (inv_ne_zero hu0) (by
    rw [inv_pow, ne_eq, inv_eq_one]; exact pow_ne_one hc hv0)
  set H := dilogH N u⁻¹
  set f := chargeScalar N q 0 1 * chargeScalar N q 2 (-1) *
    (chargeScalar N q 0 0 * chargeScalar N q 0 0) with hf
  have hfv : f * v ^ (N - 1) = 1 := by
    rw [hf, show N - 1 = 2 * (N / 2) by obtain ⟨p, hp⟩ := hN; omega, pow_mul]
    simp only [chargeScalar, neg_div_inv_eq (q 0) (q 2), ← hu, ← hv, ← mul_pow]
    refine (congrArg (· ^ (N / 2)) ?_).trans (one_pow _)
    simp only [neg_zero, neg_neg, zpow_neg, zpow_ofNat]
    field_simp
  have key : ∀ j, chi N (half N * ((1 : ℤ) : ZMod N) * (b - a) + a * j + half N * a ^ 2) *
      chi N (half N * ((-1 : ℤ) : ZMod N) * (c - d) + d * (b + j - c) + half N * d ^ 2) *
      (chi N (half N * ((0 : ℤ) : ZMod N) * (c - a) - a * (b + j - c) - half N * a ^ 2) *
        chi N (half N * ((0 : ℤ) : ZMod N) * (b - d) - d * j - half N * d ^ 2)) =
      chi N (half N * (a + b - c - d) - 1) * chi N (1 + (d - a) + (b - c) * (d - a)) := fun j => by
    simp only [← AddChar.map_add_eq_mul]
    congr 1
    push_cast
    linear_combination (d - a) * half_mul_two hN
  have homega := omega_mul_omega_div_eq hc hv0
    (n₁ := c - d - 1) (n₂ := b - a) (n₃ := c - a) (n₄ := b - d) (by ring)
  set A := omega N u v 1 (c - d - 1)
  set B := omega N u v 1 (b - a)
  set C := omega N (u * chi N (-1)) v 1 (c - a)
  set D := omega N (u * chi N (-1)) v 1 (b - d)
  rw [sum_comm]
  calc _ = ∑ _j : ZMod N, chi N (half N * (a + b - c - d) - 1) *
        chi N (1 + (d - a) + (b - c) * (d - a)) * f * geomMean N u ^ 2 * (A * B / (C * D)) := by
        refine sum_congr rfl fun j _ => ?_
        rw [sum_eq_single (b + j) (fun i _ h => sum_eq_zero fun k _ => sum_eq_zero fun l _ => by
            rw [if_neg (Ne.symm h)]; simp) (by simp),
          sum_eq_single (b + j - c) (fun k _ h => sum_eq_zero fun l _ => by
            rw [if_neg (fun e : c + k = b + j => h (by linear_combination e))]; simp) (by simp),
          sum_eq_single (b + j) (fun l _ h => by
            rw [if_neg (fun e : b + j = l => h e.symm)]; simp) (by simp),
          if_pos rfl, if_pos (by ring), if_pos (by ring), if_pos rfl, ← key j]
        have e2 : c - half N * ((2 : ℤ) : ZMod N) - d = c - d - 1 := by
          push_cast; linear_combination -half_mul_two hN
        rw [e2]
        simp only [Int.cast_zero, mul_zero, sub_zero, add_zero]
        rw [mul_mul_mul_comm, two_entries_eq hH, two_entries_eq hH, hf]
        ring
    _ = _ := by
        rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, homega, crossingEntry, cond_true]
        linear_combination ((N : ℂ) * chi N (half N * (a + b - c - d) - 1) * geomMean N u ^ 2 *
          chi N (1 + (d - a) + (b - c) * (d - a)) *
          crossingFactor u (c - d - 1) (b - a) (c - a) (b - d)) * hfv

/-- The four tetrahedra of a negative crossing, summed over the states of the faces of the poles
and the two points of the crossing. -/
theorem sum_negCrossing (a b c d : ZMod N) :
    ∑ i, ∑ j, ∑ k, ∑ l,
        dilogEntry N P' q 0 1 b j a i * dilogEntry N P' q 2 (-1) c k d l *
          (dilogEntry N P q 0 0 c k a i * dilogEntry N P q 0 0 b j d l) =
      (N : ℂ) * chi N (half N * (a + b - c - d) + 1) * geomMean N (-(q 1) / q 2) ^ 2 *
        crossingEntry (-(q 1) / q 2) false a b c d := by
  simp only [dilogEntry_pos_eq hP, dilogEntry_neg_eq hP']
  set u := -(q 1) / q 2 with hu
  set v := -(q 0) / q 2 with hv
  have hu0 : u ≠ 0 := div_ne_zero (neg_ne_zero.2 (hne 1)) (hne 2)
  have hv0 : v ≠ 0 := div_ne_zero (neg_ne_zero.2 (hne 0)) (hne 2)
  have hc : u ^ N + v ^ N = 1 := curve_of_roots hN hq (hne 2)
  have hH : dilogH N u⁻¹ ≠ 0 := dilogH_ne_zero (inv_ne_zero hu0) (by
    rw [inv_pow, ne_eq, inv_eq_one]; exact pow_ne_one hc hv0)
  set H := dilogH N u⁻¹
  set f := chargeScalar N q 0 1 * chargeScalar N q 2 (-1) *
    (chargeScalar N q 0 0 * chargeScalar N q 0 0) with hf
  have hfv : f * v ^ (N - 1) = 1 := by
    rw [hf, show N - 1 = 2 * (N / 2) by obtain ⟨p, hp⟩ := hN; omega, pow_mul]
    simp only [chargeScalar, neg_div_inv_eq (q 0) (q 2), ← hu, ← hv, ← mul_pow]
    refine (congrArg (· ^ (N / 2)) ?_).trans (one_pow _)
    simp only [neg_zero, neg_neg, zpow_neg, zpow_ofNat]
    field_simp
  have key : ∀ i, chi N (half N * ((1 : ℤ) : ZMod N) * (a - b) - b * i - half N * b ^ 2) *
      chi N (half N * ((-1 : ℤ) : ZMod N) * (d - c) - c * (a + i - d) - half N * c ^ 2) *
      (chi N (half N * ((0 : ℤ) : ZMod N) * (a - c) + c * i + half N * c ^ 2) *
        chi N (half N * ((0 : ℤ) : ZMod N) * (d - b) + b * (a + i - d) + half N * b ^ 2)) =
      chi N (half N * (a + b - c - d) + 1) * chi N ((a - d) * (b - c) - b + c - 1) := fun i => by
    simp only [← AddChar.map_add_eq_mul]
    congr 1
    push_cast
    linear_combination (c - b) * half_mul_two hN
  have homega := omega_mul_omega_div_eq hc hv0
    (n₁ := d - b) (n₂ := a - c) (n₃ := d - c + 1) (n₄ := a - b) (by ring)
  set A := omega N u v 1 (d - b)
  set B := omega N u v 1 (a - c)
  set C := omega N (u * chi N (-1)) v 1 (d - c + 1)
  set D := omega N (u * chi N (-1)) v 1 (a - b)
  calc _ = ∑ _i : ZMod N, chi N (half N * (a + b - c - d) + 1) *
        chi N ((a - d) * (b - c) - b + c - 1) * f * geomMean N u ^ 2 * (A * B / (C * D)) := by
        refine sum_congr rfl fun i _ => ?_
        rw [sum_eq_single (a + i) (fun j _ h => sum_eq_zero fun k _ => sum_eq_zero fun l _ => by
            rw [if_neg (Ne.symm h)]; simp) (by simp),
          sum_eq_single (a + i) (fun k _ h => sum_eq_zero fun l _ => by
            rw [if_neg (fun e : a + i = k => h e.symm)]; simp) (by simp),
          sum_eq_single (a + i - d) (fun l _ h => by
            rw [if_neg (fun e : d + l = a + i => h (by linear_combination e))]; simp) (by simp),
          if_pos rfl, if_pos (by ring), if_pos rfl, if_pos (by ring), ← key i]
        have e2 : d + half N * ((2 : ℤ) : ZMod N) - c = d - c + 1 := by
          push_cast; linear_combination half_mul_two hN
        rw [e2]
        simp only [Int.cast_zero, mul_zero, sub_zero, add_zero]
        rw [mul_mul_mul_comm, two_entries_eq' hH, two_entries_eq' hH, hf]
        ring
    _ = _ := by
        rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, homega, crossingEntry, cond_false]
        linear_combination ((N : ℂ) * chi N (half N * (a + b - c - d) + 1) * geomMean N u ^ 2 *
          chi N ((a - d) * (b - c) - b + c - 1) *
          crossingFactor u (d - b) (a - c) (d - c + 1) (a - b)) * hfv

/-- The two tetrahedra of an edge with the charges `c₀, c₁` and `c₀', c₁'`, summed over the states
of the faces of the poles and the edge: the sides agree at both ends. -/
theorem sum_pair_eq (c₀ c₁ c₀' c₁' : ℤ) (α α' γ γ' : ZMod N) :
    ∑ β, ∑ δ, dilogEntry N P q c₀ c₁ α β γ δ * dilogEntry N P' q c₀' c₁' α' β γ' δ =
      if α = α' ∧ γ = γ' then
        (N : ℂ) * (chargeScalar N q c₀ c₁ * chargeScalar N q c₀' c₁') *
          chi N (half N * ((c₁ : ZMod N) + c₁') * (γ - α)) * geomMean N (-(q 1) / q 2) *
          (omega N (-(q 1) / q 2) (-(q 0) / q 2) 1 (γ - half N * c₀ - α) /
            omega N (-(q 1) / q 2 * chi N (-1)) (-(q 0) / q 2) 1 (γ + half N * c₀' - α))
      else 0 := by
  simp only [dilogEntry_pos_eq hP, dilogEntry_neg_eq hP']
  set u := -(q 1) / q 2 with hu
  set v := -(q 0) / q 2 with hv
  have hH : dilogH N u⁻¹ ≠ 0 := by
    have hu0 : u ≠ 0 := div_ne_zero (neg_ne_zero.2 (hne 1)) (hne 2)
    exact dilogH_ne_zero (inv_ne_zero hu0) (by
      rw [inv_pow, ne_eq, inv_eq_one]
      exact pow_ne_one (curve_of_roots hN hq (hne 2)) (div_ne_zero (neg_ne_zero.2 (hne 0)) (hne 2)))
  rw [sum_comm]
  by_cases hγ : γ = γ'
  swap
  · rw [if_neg fun h => hγ h.2]
    refine sum_eq_zero fun δ _ => sum_eq_zero fun β _ => ?_
    split_ifs with e e'
    · exact absurd (add_right_cancel (e.trans e'.symm)) hγ
    all_goals simp
  subst hγ
  set K := chargeScalar N q c₀ c₁ * chargeScalar N q c₀' c₁' * geomMean N u *
    chi N (half N * (c₁ : ZMod N) * (γ - α) + half N * α ^ 2) *
    chi N (half N * (c₁' : ZMod N) * (γ - α') - half N * α' ^ 2) *
    (omega N u v 1 (γ - half N * c₀ - α) /
      omega N (u * chi N (-1)) v 1 (γ + half N * c₀' - α')) with hK
  calc _ = ∑ δ, K * chi N (δ * (α - α')) := by
        refine sum_congr rfl fun δ _ => ?_
        rw [sum_eq_single (γ + δ) (fun β _ h => by rw [if_neg (Ne.symm h)]; simp) (by simp),
          if_pos rfl, if_pos rfl, hK]
        have e : chi N (half N * (c₁ : ZMod N) * (γ - α) + α * δ + half N * α ^ 2) *
            chi N (half N * (c₁' : ZMod N) * (γ - α') - α' * δ - half N * α' ^ 2) =
            chi N (half N * (c₁ : ZMod N) * (γ - α) + half N * α ^ 2) *
              chi N (half N * (c₁' : ZMod N) * (γ - α') - half N * α' ^ 2) *
              chi N (δ * (α - α')) := by
          simp only [← AddChar.map_add_eq_mul]
          congr 1
          ring
        rw [two_entries_eq hH, e]
        ring
    _ = _ := by
        rw [← mul_sum, sum_chi_mul]
        simp only [sub_eq_zero, and_true, mul_ite, mul_zero]
        split_ifs with h
        · subst h
          rw [hK]
          have e : chi N (half N * (c₁ : ZMod N) * (γ - α) + half N * α ^ 2) *
              chi N (half N * (c₁' : ZMod N) * (γ - α) - half N * α ^ 2) =
              chi N (half N * ((c₁ : ZMod N) + c₁') * (γ - α)) := by
            rw [← AddChar.map_add_eq_mul]; ring_nf
          linear_combination ((N : ℂ) * (chargeScalar N q c₀ c₁ * chargeScalar N q c₀' c₁') *
            geomMean N u * (omega N u v 1 (γ - half N * c₀ - α) /
              omega N (u * chi N (-1)) v 1 (γ + half N * c₀' - α))) * e
        · rfl

/-- An edge off the cut: charges with sums `0` and `1` leave the factor of the difference of the
states at its ends. -/
theorem sum_pair (c₀ c₁ : ℤ) (α α' γ γ' : ZMod N) :
    ∑ β, ∑ δ, dilogEntry N P q c₀ c₁ α β γ δ * dilogEntry N P' q (-c₀) (1 - c₁) α' β γ' δ =
      if α = α' ∧ γ = γ' then
        (N : ℂ) * (-(q 1) / q 2)⁻¹ ^ (N / 2) * chi N (half N * (γ - α)) *
          pairFactor (-(q 1) / q 2) (γ - half N * (c₀ : ZMod N) - α)
      else 0 := by
  rw [sum_pair_eq hN hq hne hP hP']
  refine if_congr Iff.rfl ?_ rfl
  set u := -(q 1) / q 2 with hu
  set v := -(q 0) / q 2 with hv
  have hv0 : v ≠ 0 := div_ne_zero (neg_ne_zero.2 (hne 0)) (hne 2)
  have hu0 : u ≠ 0 := div_ne_zero (neg_ne_zero.2 (hne 1)) (hne 2)
  have hc : u ^ N + v ^ N = 1 := curve_of_roots hN hq (hne 2)
  have hf : chargeScalar N q c₀ c₁ * chargeScalar N q (-c₀) (1 - c₁) = u⁻¹ ^ (N / 2) := by
    simp only [chargeScalar, neg_div_inv_eq (q 0) (q 2), ← hu, ← hv, ← mul_pow]
    congr 1
    rw [mul_mul_mul_comm, ← zpow_add₀ hu0, ← zpow_add₀ (inv_ne_zero hv0), add_neg_cancel,
      zpow_zero, mul_one, show -c₁ + -(1 - c₁) = -1 by ring, zpow_neg_one]
  rw [show half N * ((c₁ : ZMod N) + ((1 - c₁ : ℤ) : ZMod N)) = half N by push_cast; ring,
    show γ + half N * ((-c₀ : ℤ) : ZMod N) - α = γ - half N * c₀ - α by push_cast; ring, hf]
  set m := γ - half N * (c₀ : ZMod N) - α
  have hω := omega_ne_zero (curve_shift hc) hv0 m
  have hr : omega N u v 1 m / omega N (u * chi N (-1)) v 1 m =
      if m = 0 then 1 else (1 - u) / (1 - u * chi N m) := by
    split_ifs with h
    · rw [h, omega_zero, omega_zero, div_one]
    · rw [div_eq_div_iff hω (one_sub_ne_zero (pow_ne_one hc hv0) m)]
      linear_combination -omega_shift_mul hc hv0 m
  rw [hr, pairFactor]
  ring

/-- An edge on the cut: the sum of the charges at the poles is `2` and `h`, `ω` and the bracket
cancel, leaving a character of the difference of the states at its ends. -/
theorem sum_cutPair (c₀ c₁ c₀' c₁' : ℤ) (h0 : c₀ + c₀' = 2) (α α' γ γ' : ZMod N) :
    ∑ β, ∑ δ, dilogEntry N P q c₀ c₁ α β γ δ * dilogEntry N P' q c₀' c₁' α' β γ' δ =
      if α = α' ∧ γ = γ' then
        (-(q 1) / q 2) ^ (-(c₁ + c₁') * ((N / 2 : ℕ) : ℤ)) *
          chi N (half N * ((c₁ : ZMod N) + c₁') * (γ - α))
      else 0 := by
  rw [sum_pair_eq hN hq hne hP hP']
  refine if_congr Iff.rfl ?_ rfl
  set u := -(q 1) / q 2 with hu
  set v := -(q 0) / q 2 with hv
  have hv0 : v ≠ 0 := div_ne_zero (neg_ne_zero.2 (hne 0)) (hne 2)
  have hu0 : u ≠ 0 := div_ne_zero (neg_ne_zero.2 (hne 1)) (hne 2)
  have hc : u ^ N + v ^ N = 1 := curve_of_roots hN hq (hne 2)
  have hN1 : v ^ (N / 2 * 2) * v = v ^ N := by
    rw [← pow_succ]; congr 1; obtain ⟨p, hp⟩ := hN; omega
  have hf : chargeScalar N q c₀ c₁ * chargeScalar N q c₀' c₁' =
      u ^ (-(c₁ + c₁') * ((N / 2 : ℕ) : ℤ)) * (v ^ (N / 2 * 2))⁻¹ := by
    simp only [chargeScalar, neg_div_inv_eq (q 0) (q 2), ← hu, ← hv, ← mul_pow]
    rw [mul_mul_mul_comm, ← zpow_add₀ hu0, ← zpow_add₀ (inv_ne_zero hv0), h0, mul_pow,
      show -(c₁ + c₁') = -c₁ + -c₁' by ring, zpow_mul, zpow_natCast, pow_mul', zpow_ofNat,
      inv_pow, inv_pow]
  have hn : γ + half N * (c₀' : ZMod N) - α = γ - half N * c₀ - α + 1 := by
    have : ((c₀' : ZMod N)) = 2 - c₀ := by
      rw [eq_sub_iff_add_eq', ← Int.cast_add, h0]; norm_num
    rw [this]
    linear_combination half_mul_two hN
  rw [hn, hf]
  set m := γ - half N * (c₀ : ZMod N) - α
  have hω := omega_ne_zero (curve_shift hc) hv0 (m + 1)
  have hr : omega N u v 1 m / omega N (u * chi N (-1)) v 1 (m + 1) = (1 - u) / v := by
    rw [div_eq_div_iff hω hv0]
    have h1 := omega_rec hc hv0 (m + 1)
    rw [add_sub_cancel_right] at h1
    linear_combination -omega_shift_mul hc hv0 (m + 1) - h1
  have hg : (N : ℂ) * geomMean N u * (1 - u) = v ^ N := by
    rw [geomMean, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne N)), mul_comm, mul_neg_geom_sum]
    linear_combination -hc
  rw [hr]
  set U := u ^ (-(c₁ + c₁') * ((N / 2 : ℕ) : ℤ))
  set X := chi N (half N * ((c₁ : ZMod N) + c₁') * (γ - α))
  calc _ = U * X * ((N : ℂ) * geomMean N u * (1 - u) / (v ^ (N / 2 * 2) * v)) := by ring
    _ = U * X := by rw [hg, hN1, div_self (pow_ne_zero _ hv0), mul_one]

end SpineCalculus.Dilogarithm

end
