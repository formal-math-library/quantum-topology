import Canon.Other.Proofs.Knot.Families.Montesinos
import Canon.Other.Proofs.Lemmas.Algebra.Chebyshev.Monic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.LinearCombination

/-!
# The trace polynomials of a rational tangle

Four matrices of determinant one with one trace, `c` its square, that multiply to one have three
traces of products `(s, t, r)` at the ends `03`, `01` and `02`. Half twists and quarter turns act
on them by polynomial maps. For the rational tangle with the value `n / d` the first is a
polynomial in `c` and the trace `y` of the free pair of total degree at most `|d|`, and at `c = 0`
it is the Chebyshev polynomial of index `d` up to sign.

## Main results

* `Canon.UnorientedVirtualTangleDiagram.exists_closurePolynomial`
-/

noncomputable section

namespace Canon.UnorientedVirtualTangleDiagram

open Polynomial (Chebyshev.C)

variable {R : Type*} [CommRing R]

/-- A half twist on the traces at `01` and `02`, the one at `03` being `s`. -/
def twistTraces (c s : R) : Equiv.Perm (R × R) where
  toFun x := (x.2, 2 * c - s * x.2 - x.1)
  invFun x := (2 * c - s * x.1 - x.2, x.1)
  left_inv x := Prod.ext (by ring) rfl
  right_inv x := Prod.ext rfl (by ring)

/-- The traces after a band of `a` crossings on the right. -/
def addBandTraces (c : R) (a : ℤ) (x : R × R × R) : R × R × R :=
  (x.1, (twistTraces c x.1 ^ (-a)) x.2)

/-- The traces after a quarter turn. -/
def turnTraces (c : R) (x : R × R × R) : R × R × R :=
  (x.2.1, x.1, 2 * c - x.1 * x.2.1 - x.2.2)

/-- The three traces at the ends of a rational tangle, from the square `c` of the trace of a
meridian and the trace `y` of the product of the free pair. -/
def endTraces (c y : R) : Bool → List ℤ → R × R × R
  | true, [] => (2, y, c - y)
  | false, [] => (c - y, 2, y)
  | true, a :: l => addBandTraces c a (endTraces c y false l)
  | false, a :: l => turnTraces c (addBandTraces c (-a) (turnTraces c (endTraces c y true l)))

section Map

variable {S : Type*} [CommRing S] (φ : R →+* S)

theorem map_twistTraces_zpow (c s : R) (k : ℤ) (x : R × R) :
    Prod.map φ φ ((twistTraces c s ^ k) x) = (twistTraces (φ c) (φ s) ^ k) (Prod.map φ φ x) := by
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ i ih =>
    simp only [zpow_add_one, Equiv.Perm.mul_apply, ih]
    simp [twistTraces, map_ofNat]
  | pred i ih =>
    simp only [zpow_sub_one, Equiv.Perm.mul_apply, ih, Equiv.Perm.inv_def]
    simp [twistTraces, map_ofNat]

theorem map_endTraces (c y : R) : ∀ (h : Bool) (l : List ℤ),
    Prod.map φ (Prod.map φ φ) (endTraces c y h l) = endTraces (φ c) (φ y) h l
  | true, [] => by simp [endTraces, map_ofNat]
  | false, [] => by simp [endTraces, map_ofNat]
  | true, a :: l => by
    simp only [endTraces, addBandTraces, ← map_endTraces c y false l]
    exact congrArg (Prod.mk _) (map_twistTraces_zpow φ c _ (-a) _)
  | false, a :: l => by
    simp only [endTraces, turnTraces, addBandTraces, Prod.map_apply', ← map_endTraces c y true l,
      map_sub, map_mul, map_ofNat]
    have h := map_twistTraces_zpow φ c (endTraces c y true l).2.1 (-(-a))
      ((endTraces c y true l).1, 2 * c -
        (endTraces c y true l).1 * (endTraces c y true l).2.1 - (endTraces c y true l).2.2)
    simp only [Prod.map_apply', map_sub, map_mul, map_ofNat] at h
    rw [← h]

end Map

/-- The value at `c = 0`. -/
def atZero : MvPolynomial (Fin 2) ℤ →+* Polynomial ℤ := (MvPolynomial.aeval ![0,
    Polynomial.X]).toRingHom

theorem atZero_C_zero : atZero (MvPolynomial.X 0) = 0 := by simp [atZero]

theorem atZero_X_one : atZero (MvPolynomial.X 1) = Polynomial.X := by simp [atZero]

theorem natDegree_C_int (k : ℤ) :
    (Polynomial.Chebyshev.C ℤ k).natDegree = k.natAbs ∧ Polynomial.Chebyshev.C ℤ k ≠ 0 := by
  rw [← Polynomial.Chebyshev.C_natAbs]
  refine ⟨?_, fun h => two_ne_zero (α := ℤ) ?_⟩
  · rcases k.natAbs.eq_zero_or_pos with h | h
    · rw [h]
      simp
    · exact (monic_natDegree_chebyshevC ℤ h).2
  · rw [← Polynomial.Chebyshev.C_eval_two ℤ (k.natAbs : ℤ), h, Polynomial.eval_zero]

theorem atZero_eq_sum (f : MvPolynomial (Fin 2) ℤ) : atZero f = ∑ σ ∈ f.support,
    Polynomial.C (f.coeff σ * (0 : ℤ) ^ σ 0) * Polynomial.X ^ σ 1 := by
  conv_lhs => rw [f.as_sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [atZero, MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, mul_assoc]

theorem le_totalDegree_fin_two {f : MvPolynomial (Fin 2) ℤ} {σ : Fin 2 →₀ ℕ} (hσ : σ ∈ f.support) :
    σ 0 + σ 1 ≤ f.totalDegree := by
  simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using MvPolynomial.le_totalDegree hσ

theorem natDegree_atZero_le (f : MvPolynomial (Fin 2) ℤ) : (atZero f).natDegree
    ≤ f.totalDegree := by
  rw [atZero_eq_sum]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ hσ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      (le_trans (Nat.le_add_left _ _) (le_totalDegree_fin_two hσ))

/-- At `c = 0` the polynomial is `C m` up to sign, with the total degree as small as it can be. -/
def IsTracePolynomial (f : MvPolynomial (Fin 2) ℤ) (ε : ℤˣ) (m : ℤ) : Prop :=
  f.totalDegree ≤ m.natAbs ∧ atZero f = (ε : ℤ) • Polynomial.Chebyshev.C ℤ m

namespace IsTracePolynomial

variable {f : MvPolynomial (Fin 2) ℤ} {ε : ℤˣ} {m : ℤ}

theorem totalDegree_eq (h : IsTracePolynomial f ε m) : f.totalDegree = m.natAbs := by
  refine le_antisymm h.1 ?_
  refine le_trans ?_ (natDegree_atZero_le f)
  rw [h.2, Polynomial.natDegree_smul _ (Units.ne_zero ε), (natDegree_C_int m).1]

theorem ne_zero (h : IsTracePolynomial f ε m) : f ≠ 0 := fun h0 => by
  have := h.2
  rw [h0, map_zero, eq_comm, smul_eq_zero] at this
  exact this.elim (Units.ne_zero ε) (natDegree_C_int m).2

theorem neg_index (h : IsTracePolynomial f ε m) : IsTracePolynomial f ε (-m) := by
  rwa [IsTracePolynomial, Int.natAbs_neg, Polynomial.Chebyshev.C_neg]

end IsTracePolynomial

/-- The traces of a tangle whose four pairs of ends have the degrees `|p|`, `|q|`, `|p + q|` and
`|p - q|`; the last pair of traces are the roots of one quadratic equation. -/
structure HasSlope (x : MvPolynomial (Fin 2) ℤ × MvPolynomial (Fin 2) ℤ × MvPolynomial (Fin 2) ℤ)
    (p q : ℤ) : Prop where
  ne_zero : p ≠ 0 ∨ q ≠ 0
  exists_sign : ∃ ε δ : ℤˣ, IsTracePolynomial x.1 ε p ∧ IsTracePolynomial x.2.1 δ q ∧
    IsTracePolynomial x.2.2 (-(ε * δ)) (p + q) ∧
    IsTracePolynomial (2 * MvPolynomial.X 0 - x.1 * x.2.1 - x.2.2) (-(ε * δ)) (p - q)
  quadratic : x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 + x.1 * x.2.1 * x.2.2
    - 2 * MvPolynomial.X 0 * (x.1 + x.2.1 + x.2.2) + MvPolynomial.X 0 ^ 2
    + 4 * MvPolynomial.X 0 - 4 = 0

theorem totalDegree_two_X_zero_le : (2 * MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ).totalDegree
    ≤ 1 := by
  rw [two_mul]
  exact (MvPolynomial.totalDegree_add _ _).trans (by simp)

/-- The trace found by one half twist. -/
theorem isTracePolynomial_step {s t r : MvPolynomial (Fin 2) ℤ} {ε δ : ℤˣ} {p q : ℤ}
    (hne : p ≠ 0 ∨ q ≠ 0)
    (hs : IsTracePolynomial s ε p) (ht : IsTracePolynomial t δ q)
    (hr : IsTracePolynomial r (-(ε * δ)) (p + q))
    (hquad : s ^ 2 + t ^ 2 + r ^ 2 + s * t * r - 2 * MvPolynomial.X 0 * (s + t + r)
      + MvPolynomial.X 0 ^ 2 + 4 * MvPolynomial.X 0 - 4 = 0) :
    IsTracePolynomial (2 * MvPolynomial.X 0 - s * r - t) δ (2 * p + q) := by
  set z := 2 * MvPolynomial.X 0 - s * r - t with hz
  have hzero : atZero z = (δ : ℤ) • Polynomial.Chebyshev.C ℤ (2 * p + q) := by
    have h := Polynomial.Chebyshev.C_mul_C ℤ p (p + q)
    rw [show p - (p + q) = -q by ring, Polynomial.Chebyshev.C_neg,
      show p + (p + q) = 2 * p + q by ring] at h
    rw [hz, map_sub, map_sub, map_mul, map_mul, atZero_C_zero, hs.2, ht.2, hr.2]
    simp only [Units.val_neg, Units.val_mul, zsmul_eq_mul, Int.cast_neg, Int.cast_mul]
    have he : ((ε : ℤ) : Polynomial ℤ) * (ε : ℤ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
    linear_combination ((δ : ℤ) : Polynomial ℤ) * h +
      ((δ : ℤ) : Polynomial ℤ) * Polynomial.Chebyshev.C ℤ p * Polynomial.Chebyshev.C ℤ (p + q) * he
  refine ⟨?_, hzero⟩
  have hdeg : ∀ {a b : MvPolynomial (Fin 2) ℤ} {n : ℕ}, a.totalDegree ≤ n → b.totalDegree ≤ n →
      (a - b).totalDegree ≤ n := fun ha hb =>
    (MvPolynomial.totalDegree_sub _ _).trans (max_le ha hb)
  have hadd : ∀ {a b : MvPolynomial (Fin 2) ℤ} {n : ℕ}, a.totalDegree ≤ n → b.totalDegree ≤ n →
      (a + b).totalDegree ≤ n := fun ha hb =>
    (MvPolynomial.totalDegree_add _ _).trans (max_le ha hb)
  by_cases hsame : p.natAbs + (p + q).natAbs ≤ (2 * p + q).natAbs
  · exact hdeg (hdeg (totalDegree_two_X_zero_le.trans (by omega))
      (((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hs.1 hr.1)).trans hsame))
      (ht.1.trans (by omega))
  · have hprod : z * t = s ^ 2 + r ^ 2 - 2 * MvPolynomial.X 0 * (s + r) +
        MvPolynomial.X 0 ^ 2 + 4 * MvPolynomial.X 0 - 4 := by
      rw [hz]; linear_combination -hquad
    set M := 2 * max p.natAbs (p + q).natAbs
    have hM : 2 ≤ M := by omega
    have hC : (z * t).totalDegree ≤ M := by
      rw [hprod]
      refine hdeg (hadd (hadd (hdeg (hadd ?_ ?_) ?_) ?_) ?_) ?_
      · exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hs.1.trans
            (by omega)))
      · exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hr.1.trans
            (by omega)))
      · exact ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add totalDegree_two_X_zero_le
          ((MvPolynomial.totalDegree_add _ _).trans (max_le_max hs.1 hr.1)))).trans (by omega)
      · exact ((MvPolynomial.totalDegree_pow _ _).trans (by simp)).trans hM
      · exact ((MvPolynomial.totalDegree_mul _ _).trans (by
          rw [show (4 : MvPolynomial (Fin 2) ℤ) = MvPolynomial.C 4 by simp,
              MvPolynomial.totalDegree_C]
          simp)).trans (le_trans one_le_two hM)
      · rw [show (4 : MvPolynomial (Fin 2) ℤ) = MvPolynomial.C 4 by simp,
            MvPolynomial.totalDegree_C]
        exact Nat.zero_le _
    have hzne : z ≠ 0 := fun h0 => by
      rw [h0, map_zero, eq_comm, smul_eq_zero] at hzero
      exact hzero.elim (Units.ne_zero δ) (natDegree_C_int _).2
    rw [MvPolynomial.totalDegree_mul_of_isDomain hzne ht.ne_zero, ht.totalDegree_eq] at hC
    omega

namespace HasSlope

variable {x : MvPolynomial (Fin 2) ℤ × MvPolynomial (Fin 2) ℤ × MvPolynomial (Fin 2) ℤ} {p q : ℤ}

theorem turn (h : HasSlope x p q) : HasSlope (turnTraces (MvPolynomial.X 0) x) q (-p) := by
  obtain ⟨ε, δ, h₁, h₂, h₃, h₄⟩ := h.exists_sign
  refine ⟨h.ne_zero.symm.imp id neg_ne_zero.2, ⟨δ, ε, h₂, h₁.neg_index, ?_, ?_⟩, ?_⟩
  · rw [mul_comm δ ε, show q + -p = -(p - q) by ring]
    exact h₄.neg_index
  · rw [mul_comm δ ε, sub_neg_eq_add, add_comm q p]
    convert h₃ using 1
    simp only [turnTraces]
    ring
  · simp only [turnTraces]
    linear_combination h.quadratic

theorem twist (h : HasSlope x p q) :
    HasSlope (x.1, twistTraces (MvPolynomial.X 0) x.1 x.2) p (p + q) := by
  obtain ⟨ε, δ, h₁, h₂, h₃, -⟩ := h.exists_sign
  have hsgn : -(ε * -(ε * δ)) = δ := by
    rw [mul_neg, neg_neg, ← mul_assoc, Int.units_mul_self, one_mul]
  refine ⟨?_, ⟨ε, -(ε * δ), h₁, h₃, ?_, ?_⟩, ?_⟩
  · rcases h.ne_zero with hp | hq
    · exact .inl hp
    · by_cases hp : p = 0
      · exact .inr (by omega)
      · exact .inl hp
  · rw [hsgn, ← add_assoc, ← two_mul]
    exact isTracePolynomial_step h.ne_zero h₁ h₂ h₃ h.quadratic
  · rw [hsgn, show p - (p + q) = -q by ring]
    convert h₂.neg_index using 1
    show 2 * MvPolynomial.X 0 - x.1 * x.2.2 - (2 * MvPolynomial.X 0 - x.1 * x.2.2 - x.2.1) = x.2.1
    ring
  · show x.1 ^ 2 + x.2.2 ^ 2 + (2 * MvPolynomial.X 0 - x.1 * x.2.2 - x.2.1) ^ 2 + _ - _ + _ + _ - 4
        = 0
    simp only [twistTraces, Equiv.coe_fn_mk]
    linear_combination h.quadratic

theorem untwist (h : HasSlope x p q) :
    HasSlope (x.1, (twistTraces (MvPolynomial.X 0) x.1).symm x.2) p (q - p) := by
  obtain ⟨ε, δ, h₁, h₂, h₃, h₄⟩ := h.exists_sign
  refine ⟨?_, ⟨ε, -(ε * δ), h₁, ?_, ?_, ?_⟩, ?_⟩
  · rcases h.ne_zero with hp | hq
    · exact .inl hp
    · by_cases hp : p = 0
      · exact .inr (by omega)
      · exact .inl hp
  · rw [show q - p = -(p - q) by ring]
    exact h₄.neg_index
  · rw [mul_neg, neg_neg, ← mul_assoc, Int.units_mul_self, one_mul, add_sub_cancel]
    exact h₂
  · rw [mul_neg, neg_neg, ← mul_assoc, Int.units_mul_self, one_mul,
      show p - (q - p) = 2 * p + -q by ring]
    have h₄' : IsTracePolynomial (2 * MvPolynomial.X 0 - x.1 * x.2.1 - x.2.2) (-(ε * δ)) (p + -q) :=
      by rwa [← sub_eq_add_neg]
    show IsTracePolynomial (2 * MvPolynomial.X 0
      - x.1 * (2 * MvPolynomial.X 0 - x.1 * x.2.1 - x.2.2) - x.2.1) _ _
    refine isTracePolynomial_step (h.ne_zero.imp id neg_ne_zero.2) h₁ h₂.neg_index h₄' ?_
    linear_combination h.quadratic
  · rw [show (twistTraces (MvPolynomial.X 0) x.1).symm x.2 =
      (2 * MvPolynomial.X 0 - x.1 * x.2.1 - x.2.2, x.2.1) from rfl]
    linear_combination h.quadratic

theorem neg (h : HasSlope x p q) : HasSlope x (-p) (-q) := by
  obtain ⟨ε, δ, h₁, h₂, h₃, h₄⟩ := h.exists_sign
  refine ⟨h.ne_zero.imp neg_ne_zero.2 neg_ne_zero.2, ⟨ε, δ, h₁.neg_index, h₂.neg_index, ?_, ?_⟩,
    h.quadratic⟩
  · rw [← neg_add]; exact h₃.neg_index
  · rw [← neg_sub']; exact h₄.neg_index

theorem addBand (h : HasSlope x p q) (a : ℤ) :
    HasSlope (addBandTraces (MvPolynomial.X 0) a x) p (q - a * p) := by
  have key : ∀ k : ℤ, HasSlope (x.1, (twistTraces (MvPolynomial.X 0) x.1 ^ k) x.2) p
      (q + k * p) := by
    intro k
    induction k using Int.induction_on with
    | zero => simpa using h
    | succ i ih =>
      rw [add_comm (i : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply,
        show q + (1 + (i : ℤ)) * p = p + (q + i * p) by ring]
      exact ih.twist
    | pred i ih =>
      rw [sub_eq_neg_add (-(i : ℤ)), zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
        show q + (-1 + -(i : ℤ)) * p = q + -(i : ℤ) * p - p by ring]
      exact ih.untwist
  rw [sub_eq_add_neg, ← neg_mul]
  exact key (-a)

end HasSlope

theorem hasSlope_endTraces : ∀ (h : Bool) (l : List ℤ),
    HasSlope (endTraces (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1) h l)
      (if h then (continuedFractionPair l).2 else (continuedFractionPair l).1)
      (if h then -(continuedFractionPair l).1 else -(continuedFractionPair l).2)
  | true, [] => by
    have hX : ∀ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) ℤ).totalDegree = 1 := fun i
        => by simp
    refine ⟨.inr (by simp [continuedFractionPair]), ⟨1, 1, ?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals simp only [endTraces, continuedFractionPair, if_true, IsTracePolynomial]
    · exact ⟨by rw [show (2 : MvPolynomial (Fin 2) ℤ) = MvPolynomial.C 2 by simp,
          MvPolynomial.totalDegree_C]; simp,
        by simp [map_ofNat]⟩
    · exact ⟨by simp, by simp [atZero_X_one]⟩
    · exact ⟨(MvPolynomial.totalDegree_sub _ _).trans (by simp),
        by simp [atZero_X_one, atZero_C_zero]⟩
    · rw [show 2 * MvPolynomial.X 0 - 2 * MvPolynomial.X 1 - (MvPolynomial.X 0 - MvPolynomial.X 1)
        = (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) by ring]
      exact ⟨(MvPolynomial.totalDegree_sub _ _).trans (by simp),
        by simp [atZero_X_one, atZero_C_zero]⟩
    · ring
  | false, [] => by
    refine ⟨.inl (by simp [continuedFractionPair]), ⟨-1, 1, ?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals simp only [endTraces, continuedFractionPair, Bool.false_eq_true, if_false,
      IsTracePolynomial]
    · exact ⟨(MvPolynomial.totalDegree_sub _ _).trans (by simp),
        by simp [atZero_X_one, atZero_C_zero]⟩
    · exact ⟨by rw [show (2 : MvPolynomial (Fin 2) ℤ) = MvPolynomial.C 2 by simp,
          MvPolynomial.totalDegree_C]; simp,
        by simp [map_ofNat]⟩
    · exact ⟨by simp, by simp [atZero_X_one]⟩
    · rw [show 2 * MvPolynomial.X 0 - (MvPolynomial.X 0 - MvPolynomial.X 1) * 2 - MvPolynomial.X 1
        = (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) by ring]
      exact ⟨by simp, by simp [atZero_X_one]⟩
    · ring
  | true, a :: l => by
    have := (hasSlope_endTraces false l).addBand a
    simp only [Bool.false_eq_true, if_false, if_true, continuedFractionPair, endTraces] at this ⊢
    convert this using 1
    ring
  | false, a :: l => by
    have := (((hasSlope_endTraces true l).turn).addBand (-a)).turn
    simp only [Bool.false_eq_true, if_false, if_true, continuedFractionPair, endTraces] at this ⊢
    convert this.neg using 1 <;> ring

/-- The first trace of a rational tangle: it is monic up to sign in `y` of degree `|d|` over every
value of `c`, and the Chebyshev polynomial of index `d` at `c = 0`. -/
theorem exists_closurePolynomial (l : List ℤ) {K : Type*} [CommRing K] (c : K) :
    ∃ ε : ℤˣ,
      (endTraces (Polynomial.C c) Polynomial.X true l).1.natDegree ≤
        (continuedFractionPair l).2.natAbs ∧
      (0 < (continuedFractionPair l).2.natAbs →
        (endTraces (Polynomial.C c) Polynomial.X true l).1.coeff
          (continuedFractionPair l).2.natAbs = ((ε : ℤ) : K)) ∧
      (c = 0 → (endTraces (Polynomial.C c) Polynomial.X true l).1 =
        (ε : ℤ) • Polynomial.Chebyshev.C K (continuedFractionPair l).2) := by
  obtain ⟨ε, -, h, -, -, -⟩ := (hasSlope_endTraces true l).exists_sign
  simp only [if_true] at h
  set d := (continuedFractionPair l).2
  set f : MvPolynomial (Fin 2) ℤ := (endTraces (MvPolynomial.X 0) (MvPolynomial.X 1) true l).1
  set φ : MvPolynomial (Fin 2) ℤ →+* Polynomial K :=
    MvPolynomial.eval₂Hom (Int.castRingHom _) ![Polynomial.C c, Polynomial.X] with hφ
  have hf : (endTraces (Polynomial.C c) Polynomial.X true l).1 = φ f := by
    have := map_endTraces φ (MvPolynomial.X 0) (MvPolynomial.X 1) true l
    simp only [hφ, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [← this]
    rfl
  have hmon : ∀ σ : Fin 2 →₀ ℕ, φ (MvPolynomial.monomial σ (f.coeff σ)) =
      Polynomial.C (((f.coeff σ : ℤ) : K) * c ^ σ 0) * Polynomial.X ^ σ 1 := fun σ => by
    simp [hφ, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, mul_assoc]
  have htd : ∀ σ ∈ f.support, σ 0 + σ 1 ≤ d.natAbs := fun σ hσ =>
    (le_totalDegree_fin_two hσ).trans h.1
  have hsum : φ f = ∑ σ ∈ f.support,
      Polynomial.C (((f.coeff σ : ℤ) : K) * c ^ σ 0) * Polynomial.X ^ σ 1 := by
    conv_lhs => rw [f.as_sum, map_sum]
    exact Finset.sum_congr rfl fun σ _ => hmon σ
  have hzero : c = 0 → φ f = (atZero f).map (Int.castRingHom K) := fun hc => by
    refine RingHom.congr_fun (f := φ)
      (g := (Polynomial.mapRingHom (Int.castRingHom K)).comp atZero) ?_ f
    refine MvPolynomial.ringHom_ext (fun r => by simp [hφ, atZero]) fun i => ?_
    fin_cases i <;> simp [hφ, atZero, hc]
  refine ⟨ε, ?_, fun hd => ?_, fun hc => ?_⟩
  · rw [hf, hsum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ hσ => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (le_trans (Nat.le_add_left _ _)
        (htd σ hσ))
  · have h1 : (φ f).coeff d.natAbs = ((atZero f).coeff d.natAbs : K) := by
      rw [hsum, atZero_eq_sum, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff, Int.cast_sum]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X_pow]
      split_ifs with he
      · have : σ 0 = 0 := by have := htd σ hσ; omega
        simp [this]
      · simp
    rw [hf, h1, h.2, Polynomial.coeff_smul, ← Polynomial.Chebyshev.C_natAbs]
    obtain ⟨hm, hn⟩ := monic_natDegree_chebyshevC ℤ hd
    rw [show (Polynomial.Chebyshev.C ℤ (d.natAbs : ℤ)).coeff d.natAbs = 1 by
      conv_lhs => arg 2; rw [← hn]
      exact hm]
    simp
  · rw [hf, hzero hc, h.2, zsmul_eq_mul, zsmul_eq_mul, Polynomial.map_mul,
      Polynomial.map_intCast, Polynomial.Chebyshev.map_C]

end Canon.UnorientedVirtualTangleDiagram

end
