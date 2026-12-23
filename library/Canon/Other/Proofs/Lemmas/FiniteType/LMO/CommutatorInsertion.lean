import Canon.Other.Proofs.Lemmas.FiniteType.LMO.BracketCentre
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.BraidInsertion
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# The series of a commutator of two full twists

The abelian image of a full twist is the exponential of its chord, and commutators of chords are
central up to two brackets. So the series of the commutator of two full twists is one plus the
commutator of their chords up to two brackets, exactly in every degree, and likewise for its
conjugates.

## Main results

* `Canon.FiniteType.StrandBlocks.braidSeries_twist_commutator_sub_mem`.
* `Canon.FiniteType.StrandBlocks.braidSeries_conj_sub_mem`.
* `Canon.FiniteType.StrandBlocks.placeValue_eq_relabel_braidSeries`.
-/

noncomputable section

namespace Canon

open HorizontalChordAlgebra GradedCompletion

/-- If the commutator of `x` and `y` commutes with both and has square zero, the commutator of
their powers is a multiple of it. -/
theorem pow_mul_pow_sub_of_commute {A : Type*} [Ring A] {x y : A}
    (hx : Commute (x * y - y * x) x) (hy : Commute (x * y - y * x) y)
    (h2 : (x * y - y * x) * (x * y - y * x) = 0) : ∀ a b : ℕ,
    x ^ a * y ^ b - y ^ b * x ^ a =
      (a * b) • ((x * y - y * x) * x ^ (a - 1) * y ^ (b - 1)) := by
  set T := x * y - y * x
  have hb : ∀ b, x * y ^ b - y ^ b * x = b • (T * y ^ (b - 1)) := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      calc x * y ^ (b + 1) - y ^ (b + 1) * x
          = T * y ^ b + y * (x * y ^ b - y ^ b * x) := by
            simp only [T, pow_succ', mul_sub, sub_mul, mul_assoc]; abel
        _ = _ := by
            rw [ih, mul_smul_comm, ← mul_assoc, ← hy.eq, mul_assoc, succ_nsmul',
              Nat.add_sub_cancel]
            rcases b with _ | b
            · simp
            · rw [← pow_succ', Nat.add_sub_cancel]
  intro a
  induction a with
  | zero => simp
  | succ a ih =>
    intro b
    calc x ^ (a + 1) * y ^ b - y ^ b * x ^ (a + 1)
        = x * (x ^ a * y ^ b - y ^ b * x ^ a) + (x * y ^ b - y ^ b * x) * x ^ a := by
          simp only [pow_succ', mul_sub, sub_mul, mul_assoc]; abel
      _ = _ := by
          have hTy : T * y ^ (b - 1) * x ^ a = T * x ^ a * y ^ (b - 1) := by
            have h := congrArg (T * ·) (ih (b - 1))
            simp only [mul_sub, mul_smul_comm, ← mul_assoc] at h
            rw [h2, zero_mul, zero_mul, smul_zero, sub_eq_zero] at h
            exact h.symm
          rw [ih b, hb b, smul_mul_assoc, hTy, mul_smul_comm, ← mul_assoc, ← mul_assoc, ← hx.eq,
            Nat.add_sub_cancel]
          rcases a with _ | a
          · simp
          · rw [mul_assoc T x, ← pow_succ', Nat.add_sub_cancel, ← add_nsmul]
            congr 1
            ring

/-- A commutator of units less one is the commutator times the inverses. -/
theorem mul_sub_one_eq_commutator_mul {A : Type*} [Ring A] {u w u' w' : A} (hu : u * u' = 1)
    (hw : w * w' = 1) : u * w * (u' * w') - 1 = (u * w - w * u) * (u' * w') := by
  rw [sub_mul, mul_assoc w u, ← mul_assoc u u', hu, one_mul, hw]

/-- A difference with a part split off. -/
theorem mul_sub_eq_add {A : Type*} [Ring A] (D T P Q : A) :
    D * Q - T = (D - T * P) * Q + T * (P * Q - 1) := by
  simp only [sub_mul, mul_sub, mul_one, mul_assoc]; abel

/-- A conjugate less one and less a renamed first part, split into a conjugated remainder and a
commutator. -/
theorem mul_mul_sub_sub_eq {A : Type*} [Ring A] {G G' : A} (hG : G * G' = 1) (C T : A) :
    G * C * G' - 1 - T = G * (C - 1 - T) * G' - (T * G - G * T) * G' := by
  simp only [sub_mul, mul_sub, mul_one, mul_assoc, hG]; abel

namespace FiniteType

variable {R : Type*} [CommRing R] {m : ℕ}

/-- Horizontal sums with two brackets. -/
def twoBracketIdeal (R : Type*) [CommRing R] (m : ℕ) : TwoSidedIdeal (HorizontalChordAlgebra R m) :=
  .mk' {a | toChordAlgebra a ∈ bracketPart R m 2} (by simp)
    (fun ha hb => by simpa using add_mem ha hb) (fun ha => by simpa using ha)
    (fun {x _} h => by simpa using mul_mem_bracketPart_left (toChordAlgebra x) h)
    (fun {_ y} h => by simpa using mul_mem_bracketPart_right (toChordAlgebra y) h)

/-- The commutator of powers of two chords up to two brackets. -/
theorem pow_commutator_sub_mem (x y : HorizontalChordAlgebra R m) (a b : ℕ) :
    toChordAlgebra (x ^ a * y ^ b - y ^ b * x ^ a -
      (a * b) • ((x * y - y * x) * x ^ (a - 1) * y ^ (b - 1))) ∈ bracketPart R m 2 := by
  let q := (twoBracketIdeal R m).ringCon.mk'
  have hker : ∀ z, q z = 0 ↔ toChordAlgebra z ∈ bracketPart R m 2 := fun z => by
    rw [← map_zero q]
    refine (RingCon.eq _).trans ?_
    rw [← TwoSidedIdeal.mem_iff, twoBracketIdeal, TwoSidedIdeal.mem_mk']
    rfl
  have hT : abelianHom (x * y - y * x) = 0 := by rw [map_sub, map_mul, map_mul, mul_comm, sub_self]
  have hcomm : ∀ z, Commute (q (x * y - y * x)) (q z) := fun z => by
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
    exact (hker _).2 (commutator_mem_bracketPart_two hT z)
  rw [← hker, map_sub, map_nsmul, map_mul, map_mul, map_pow, map_pow, map_sub, map_mul, map_mul,
    map_pow, map_pow, map_sub, map_mul, map_mul]
  have e : q (x * y - y * x) = q x * q y - q y * q x := by rw [map_sub, map_mul, map_mul]
  refine sub_eq_zero.2 (pow_mul_pow_sub_of_commute (e ▸ hcomm x) (e ▸ hcomm y) ?_ a b)
  · rw [← e]
    refine (map_mul q _ _).symm.trans ((hker _).2 ?_)
    rw [map_mul]
    exact mul_mem_bracketPart (v := 1) (v' := 1) (toChordAlgebra_mem_bracketPart_one hT)
      (toChordAlgebra_mem_bracketPart_one hT)

/-- The part of a difference of horizontal series. -/
theorem component_sub' (x y : gradedCompletion (degree R m)) (d : ℕ) :
    component d (x - y) = component d x - component d y :=
  (component d).map_sub x y

/-- The chord series of a difference of horizontal series. -/
theorem toChordSeries_sub' (x y : gradedCompletion (degree R m)) :
    toChordSeries (x - y) = toChordSeries x - toChordSeries y :=
  map_sub toChordSeries x y

/-- A horizontal series with abelian image zero has a bracket. -/
theorem toChordSeries_mem_bracketSeries_one {x : gradedCompletion (degree R m)}
    (hx : abelianSeries x = 0) : toChordSeries x ∈ bracketSeries R m 1 := by
  simpa using toChordSeries_sub_mem_bracketSeries (hx.trans (map_zero _).symm)

/-- A horizontal series with abelian image zero commutes with all others up to two brackets. -/
theorem commutator_mem_bracketSeries_two {x : gradedCompletion (degree R m)}
    (hx : abelianSeries x = 0) (y : gradedCompletion (degree R m)) :
    toChordSeries (x * y - y * x) ∈ bracketSeries R m 2 :=
  mem_bracketSeries.2 fun d => by
    rw [toChordSeries, component_map, component_sub', component_mul, component_mul,
      ← Finset.Nat.sum_antidiagonal_swap (f := fun p => component p.1 y * component p.2 x),
      ← Finset.sum_sub_distrib, map_sum]
    refine sum_mem fun p _ => commutator_mem_bracketPart_two ?_ _
    rw [← coeff_abelianSeries, hx, map_zero]

namespace StrandBlocks

open BraidGroup

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : FreeSeries R (Fin 2)} {n : ℕ}

/-- The abelian image of a half twist is the exponential of half its signed variable. -/
theorem abelianHom_component_halfBraid {l r : Fin n} (h : l ≠ r) (c : ℤ) (d : ℕ) :
    abelianHom (component d (halfBraid (R := R) {l} {r} c)) =
      algebraMap ℚ R ((c / 2) ^ d / d.factorial) • MvPolynomial.X s(l, r) ^ d := by
  have ht : abelianSeries (algebraMap ℚ R (1 / 2) • ((c : R) • pairChord (R := R) {l} {r})) =
      PowerSeries.C (algebraMap ℚ R (c / 2) • MvPolynomial.X s(l, r)) * PowerSeries.X := by
    refine PowerSeries.ext fun k => ?_
    rw [coeff_abelianSeries, smul_smul, ← map_intCast (algebraMap ℚ R) c, ← map_mul,
      one_div_mul_eq_div, pairChord, Finset.sum_singleton, Finset.sum_singleton, chordSeries,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    rcases eq_or_ne k 1 with rfl | hk
    · simp [abelianHom, pairVariable, h, AlgHom.map_smul_of_tower]
    · simp [hk, component_of]
  have hd : algebraMap ℚ R (1 / d.factorial) •
      (algebraMap ℚ R (c / 2) • MvPolynomial.X s(l, r) : MvPolynomial (Sym2 (Fin n)) R) ^ d =
        algebraMap ℚ R ((c / 2) ^ d / d.factorial) • MvPolynomial.X s(l, r) ^ d := by
    rw [smul_pow, smul_smul, ← map_pow, ← map_mul, one_div_mul_eq_div]
  rw [halfBraid, expHalf, GradedCompletion.exp, component_evalSeries, map_sum,
    Finset.sum_eq_single d]
  · rw [map_smul, ← coeff_abelianSeries, map_pow, ht, mul_pow, ← map_pow, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow, if_pos rfl, mul_one, PowerSeries.coeff_exp, hd]
  · intro k _ hk
    rw [map_smul, ← coeff_abelianSeries, map_pow, ht, mul_pow, ← map_pow, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow, if_neg hk.symm, mul_zero, smul_zero]
  · simp

variable (hΦ : IsDrinfeldSeries Φ)
include hΦ

/-- The abelian image of the series of a full twist. -/
theorem abelianHom_component_braidSeries_twist (i : Fin (n - 1)) (d : ℕ) :
    abelianHom (component d (braidSeries hΦ (σ i * σ i))) =
      algebraMap ℚ R (1 / d.factorial) • MvPolynomial.X s(BraidGroup.left i,
          BraidGroup.right i) ^ d := by
  have h : abelianSeries (braidSeries hΦ (σ i * σ i)) =
      abelianSeries (halfBraid (R := R) {BraidGroup.left i} {BraidGroup.right i} 2) := by
    rw [braidSeries_mul, braidSeries_σ, toPerm_σ, relabel_swap_crossing, crossing]
    simp only [map_mul, abelianSeries_assoc hΦ, one_mul, mul_one]
    rw [← map_mul, halfBraid_mul]
    rfl
  rw [← coeff_abelianSeries, h, coeff_abelianSeries,
    abelianHom_component_halfBraid (by simp [Fin.ext_iff, BraidGroup.left, BraidGroup.right])]
  norm_num

omit hΦ [Algebra ℚ R] in
/-- The parts of the commutator of two chords as series. -/
theorem component_chordSeries_commutator (a b c e : Fin n) (d : ℕ) :
    component d (chordSeries (R := R) a b * chordSeries c e - chordSeries c e * chordSeries a b) =
      if d = 2 then chord a b * chord c e - chord c e * chord a b else 0 := by
  rw [component_sub', component_mul, component_mul]
  rcases eq_or_ne d 2 with rfl | hd
  · simp [Finset.Nat.sum_antidiagonal_succ, chordSeries, component_of]
  · rw [if_neg hd, Finset.sum_eq_zero, Finset.sum_eq_zero, sub_zero] <;>
    · intro p hp
      rw [Finset.mem_antidiagonal] at hp
      simp only [chordSeries, component_of]
      split_ifs <;> first | omega | simp

omit hΦ in
/-- Series that are exponentials of two chords up to a bracket have their chords' commutator as
commutator, times their product, up to two brackets. -/
theorem commutator_exponentials_sub_mem {U W : gradedCompletion (degree R n)} (a b c e : Fin n)
    (hU : ∀ k, abelianHom (component k U -
      algebraMap ℚ R (1 / k.factorial) • (chord a b : HorizontalChordAlgebra R n) ^ k) = 0)
    (hW : ∀ k, abelianHom (component k W -
      algebraMap ℚ R (1 / k.factorial) • (chord c e : HorizontalChordAlgebra R n) ^ k) = 0) :
    toChordSeries (U * W - W * U -
      (chordSeries a b * chordSeries c e - chordSeries c e * chordSeries a b) * (U * W)) ∈
        bracketSeries R n 2 := by
  set T := chordSeries (R := R) a b * chordSeries c e - chordSeries c e * chordSeries a b
  set x : HorizontalChordAlgebra R n := chord a b
  set y : HorizontalChordAlgebra R n := chord c e
  let f : ℕ → R := fun a => algebraMap ℚ R (1 / a.factorial)
  have hxy : abelianHom (x * y - y * x) = 0 := by
    rw [map_sub, map_mul, map_mul, mul_comm, sub_self]
  have hTc : ∀ d, component d T = if d = 2 then x * y - y * x else 0 :=
    component_chordSeries_commutator a b c e
  refine mem_bracketSeries.2 fun d => ?_
  let g : ℕ × ℕ → HorizontalChordAlgebra R n := fun p =>
    (f p.1 * f p.2 * (p.1 * p.2 : ℕ)) • ((x * y - y * x) * x ^ (p.1 - 1) * y ^ (p.2 - 1))
  have h1 : ∀ p ∈ Finset.antidiagonal d, toChordAlgebra
      (component p.1 U * component p.2 W - component p.2 W * component p.1 U - g p) ∈
        bracketPart R n 2 := fun p _ => by
    have e1 := commutator_mem_bracketPart_two (hU p.1) (component p.2 W)
    have e2 := commutator_mem_bracketPart_two (hW p.2) (f p.1 • x ^ p.1)
    have e3 := Submodule.smul_mem (bracketPart R n 2) (f p.1 * f p.2)
      (pow_commutator_sub_mem x y p.1 p.2)
    rw [← map_smul] at e3
    have h := add_mem (sub_mem e1 e2) e3
    rw [← map_sub, ← map_add] at h
    convert h using 2
    simp only [g, f, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, ← mul_smul,
      ← Nat.cast_smul_eq_nsmul R, mul_comm (algebraMap ℚ R (1 / (p.2.factorial : ℚ)))]
    abel
  have hTUW : component d (T * (U * W)) =
      if 2 ≤ d then (x * y - y * x) * component (d - 2) (U * W) else 0 := by
    rw [component_mul]
    split_ifs with hd
    · rw [Finset.sum_eq_single (2, d - 2)]
      · simp [hTc]
      · intro p hp hne
        rw [Finset.mem_antidiagonal] at hp
        rw [hTc, if_neg fun h => hne (Prod.ext h (by omega)), zero_mul]
      · simp; omega
    · refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      rw [hTc, if_neg (by omega), zero_mul]
  rw [toChordSeries, component_map, component_sub', component_sub', component_mul d U W,
    component_mul d W U,
    ← Finset.Nat.sum_antidiagonal_swap (f := fun p => component p.1 W * component p.2 U),
    ← Finset.sum_sub_distrib, hTUW]
  suffices h2 : toChordAlgebra ((∑ p ∈ Finset.antidiagonal d, g p) -
      if 2 ≤ d then (x * y - y * x) * component (d - 2) (U * W) else 0) ∈ bracketPart R n 2 by
    have h3 := add_mem (sum_mem h1) h2
    rw [← map_sum, ← map_add, Finset.sum_sub_distrib] at h3
    rwa [sub_add_sub_cancel] at h3
  split_ifs with hd
  swap
  · rw [sub_zero, map_sum]
    refine sum_mem fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    have h0 : p.1 * p.2 = 0 := Nat.mul_eq_zero.2 (by omega)
    simp only [g, h0, Nat.cast_zero, mul_zero, zero_smul, map_zero, Submodule.zero_mem]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [Nat.add_sub_cancel, component_mul, Finset.mul_sum,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
  have hg0 : g (0, k + 1 + 1) = 0 ∧ ∀ a, g (a, 0) = 0 := by simp [g]
  rw [hg0.1, hg0.2, zero_add, zero_add, ← Finset.sum_sub_distrib, map_sum]
  refine sum_mem fun p _ => ?_
  have hf : ∀ a : ℕ, f (a + 1) * ((a + 1 : ℕ) : R) = f a := fun a => by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul]
    refine congrArg _ ?_
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  have hg : g (p.1 + 1, p.2 + 1) = (x * y - y * x) * (f p.1 • x ^ p.1 * f p.2 • y ^ p.2) := by
    simp only [g, Nat.add_sub_cancel]
    rw [smul_mul_assoc (f p.1), mul_smul_comm (f p.1) _, mul_smul_comm (f p.2), mul_smul_comm,
      smul_smul, ← mul_assoc]
    congr 1
    rw [← hf p.1, ← hf p.2]
    push_cast
    ring
  rw [hg, ← mul_sub, map_mul]
  refine mul_mem_bracketPart (v := 1) (v' := 1) (toChordAlgebra_mem_bracketPart_one hxy)
    (toChordAlgebra_mem_bracketPart_one ?_)
  have e1 : abelianHom (component p.1 U) = abelianHom (f p.1 • x ^ p.1) :=
    sub_eq_zero.1 ((map_sub _ _ _).symm.trans (hU p.1))
  have e2 : abelianHom (component p.2 W) = abelianHom (f p.2 • y ^ p.2) :=
    sub_eq_zero.1 ((map_sub _ _ _).symm.trans (hW p.2))
  rw [map_sub, map_mul, map_mul, e1, e2, sub_self]

/-- The chord series of a pure braid times that of its inverse is one. -/
theorem toChordSeries_braidSeries_mul_inv {β : BraidGroup n} (hβ : toPerm β = 1) :
    toChordSeries (braidSeries hΦ β) * toChordSeries (braidSeries hΦ β⁻¹) = 1 := by
  have h := braidSeries_mul_relabel_inv hΦ β
  rw [hβ, relabel_one] at h
  rw [← map_mul, h, map_one]

/-- The chord series of a commutator of pure braids, factor by factor. -/
theorem toChordSeries_braidSeries_commutator {β γ : BraidGroup n} (hβ : toPerm β = 1)
    (hγ : toPerm γ = 1) : toChordSeries (braidSeries hΦ (β * γ * β⁻¹ * γ⁻¹)) =
      toChordSeries (braidSeries hΦ β) * toChordSeries (braidSeries hΦ γ) *
        (toChordSeries (braidSeries hΦ β⁻¹) * toChordSeries (braidSeries hΦ γ⁻¹)) := by
  have h : ∀ p q : BraidGroup n, toPerm p = 1 →
      braidSeries hΦ (p * q) = braidSeries hΦ p * braidSeries hΦ q := fun p q hp => by
    rw [braidSeries_mul, hp, relabel_one]
  rw [mul_assoc (β * γ), mul_assoc β, h _ _ hβ, h _ _ hγ, h _ _ (by rw [map_inv, hβ, inv_one]),
    map_mul, map_mul, map_mul, mul_assoc]

/-- The series of the commutator of two full twists is one plus the commutator of their chords,
up to two brackets. -/
theorem braidSeries_twist_commutator_sub_mem (i j : Fin (n - 1)) :
    toChordSeries (braidSeries hΦ (σ i * σ i * (σ j * σ j) * (σ i * σ i)⁻¹ * (σ j * σ j)⁻¹) - 1 -
      (chordSeries (BraidGroup.left i) (BraidGroup.right i) *
          chordSeries (BraidGroup.left j) (BraidGroup.right j) -
        chordSeries (BraidGroup.left j) (BraidGroup.right j) *
          chordSeries (BraidGroup.left i) (BraidGroup.right i))) ∈
      bracketSeries R n 2 := by
  have habel : ∀ (i : Fin (n - 1)) k, abelianHom (component k (braidSeries hΦ (σ i * σ i)) -
      algebraMap ℚ R (1 / k.factorial) •
        (chord (BraidGroup.left i) (BraidGroup.right i) : HorizontalChordAlgebra R n) ^ k) = 0 :=
    fun i k => by
      rw [map_sub, map_smul, map_pow, abelianHom_component_braidSeries_twist hΦ]
      simp [abelianHom, pairVariable, Fin.ext_iff, BraidGroup.left, BraidGroup.right]
  have hperm : ∀ i : Fin (n - 1), toPerm (σ i * σ i) = 1 := fun i => by simp
  set β := σ i * σ i
  set γ := σ j * σ j
  set X : gradedCompletion (degree R n) := chordSeries (BraidGroup.left i) (BraidGroup.right i)
  set Y : gradedCompletion (degree R n) := chordSeries (BraidGroup.left j) (BraidGroup.right j)
  set U := braidSeries hΦ β
  set W := braidSeries hΦ γ
  have hmain : toChordSeries (U * W - W * U - (X * Y - Y * X) * (U * W)) ∈ bracketSeries R n 2 :=
    commutator_exponentials_sub_mem _ _ _ _ (habel i) (habel j)
  have hT : toChordSeries (X * Y - Y * X) ∈ bracketSeries R n 1 :=
    toChordSeries_mem_bracketSeries_one
      ((map_sub abelianSeries (X * Y) (Y * X)).trans (by rw [map_mul, map_mul, mul_comm, sub_self]))
  have hone : toChordSeries (braidSeries hΦ (β * γ * β⁻¹ * γ⁻¹) - 1) ∈ bracketSeries R n 1 :=
    toChordSeries_mem_bracketSeries_one ((map_sub abelianSeries _ 1).trans
      (by rw [(commutator_mem_abelianKernel hΦ (hperm i) (hperm j)).2, map_one, sub_self]))
  rw [toChordSeries_sub', toChordSeries_braidSeries_commutator hΦ (hperm i) (hperm j),
    map_one] at hone
  rw [toChordSeries_sub', toChordSeries_sub', map_mul, map_mul, map_mul, map_mul] at hmain
  simp only [U, W, β, γ] at hmain hone ⊢
  rw [toChordSeries_sub', toChordSeries_sub',
    toChordSeries_braidSeries_commutator hΦ (hperm i) (hperm j), map_one,
    mul_sub_one_eq_commutator_mul (toChordSeries_braidSeries_mul_inv hΦ (hperm i))
      (toChordSeries_braidSeries_mul_inv hΦ (hperm j)),
    mul_sub_eq_add _ _ (toChordSeries (braidSeries hΦ (σ i * σ i)) *
      toChordSeries (braidSeries hΦ (σ j * σ j)))]
  have h := mul_mem_bracketSeries hT hone
  exact add_mem (mul_mem_bracketSeries_right _ hmain) h

/-- Conjugation renames a central first part. -/
theorem braidSeries_conj_sub_mem (g : BraidGroup n) {C : BraidGroup n} (hC : toPerm C = 1)
    {T : gradedCompletion (degree R n)} (hT : abelianSeries T = 0)
    (h : toChordSeries (braidSeries hΦ C - 1 - T) ∈ bracketSeries R n 2) :
    toChordSeries (braidSeries hΦ (g * C * g⁻¹) - 1 - relabel (toPerm g) T) ∈
      bracketSeries R n 2 := by
  set G := braidSeries hΦ g
  set π := toPerm g
  set G' := relabel π (braidSeries hΦ g⁻¹)
  have hG : G * G' = 1 := braidSeries_mul_relabel_inv hΦ g
  have hB : braidSeries hΦ (g * C * g⁻¹) = G * relabel π (braidSeries hΦ C) * G' := by
    simp only [braidSeries_mul, map_mul, hC, mul_one, G, G', π]
  have hTπ : abelianSeries (relabel π T) = 0 := by
    refine PowerSeries.ext fun d => ?_
    have hd : abelianHom (component d T) = 0 := by rw [← coeff_abelianSeries, hT, map_zero]
    rw [coeff_abelianSeries, relabel, component_strandMapSeries', abelianHom_strandMap_perm, hd,
      map_zero, map_zero]
  have h' : toChordSeries (relabel π (braidSeries hΦ C - 1 - T)) ∈ bracketSeries R n 2 := by
    rw [← permuteStrands_toChordSeries]
    exact extendStrands_mem_bracketSeries _ h
  have hsub : relabel π (braidSeries hΦ C - 1 - T) =
      relabel π (braidSeries hΦ C) - 1 - relabel π T :=
    ((map_sub (relabel π) _ T).trans (congrArg₂ (· - ·) (map_sub (relabel π) _ 1) rfl)).trans
      (by rw [map_one])
  have hG' : toChordSeries G * toChordSeries G' = 1 := by rw [← map_mul, hG, map_one]
  have hc := commutator_mem_bracketSeries_two hTπ G
  rw [toChordSeries_sub', map_mul, map_mul] at hc
  rw [hsub, toChordSeries_sub', toChordSeries_sub', map_one] at h'
  rw [hB, toChordSeries_sub', toChordSeries_sub', map_mul, map_mul, map_one,
    mul_mul_sub_sub_eq hG']
  exact sub_mem (mul_mem_bracketSeries_right _ (mul_mem_bracketSeries_left _ h'))
    (mul_mem_bracketSeries_right _ hc)

/-- The series in the comb is the renamed series of the reversed word. -/
theorem placeValue_eq_relabel_braidSeries : ∀ w : BraidWord n,
    placeValue Φ w = relabel (toPerm (ofWord w)) (braidSeries hΦ (ofWord w.reverse))
  | [] => by simp [placeValue, braidSeries_one]
  | (i, b) :: w => by
    have hrev : ∀ l : BraidWord n, toPerm (ofWord l.reverse) = (toPerm (ofWord l))⁻¹ := fun l => by
      induction l with
      | nil => simp
      | cons a l ih =>
        obtain ⟨i, b⟩ := a
        cases b <;> simp [ofWord_append, ofWord_cons, ih, mul_inv_rev, Equiv.swap_inv]
    rw [placeValue, placeValue_eq_relabel_braidSeries w, List.reverse_cons, ofWord_append,
      braidSeries_mul, hrev, map_mul, relabel_relabel, relabel_relabel,
      ← relabel_swap_crossing_eq_placeCrossing]
    cases b <;> simp [ofWord_cons, Equiv.swap_inv, braidSeries_σ, braidSeries_inv_σ,
      mul_assoc]

end StrandBlocks

/-- A product of series with a bracket that commute with one series up to two brackets commutes
with it up to one bracket more than its length. -/
theorem prod_commutator_mem_bracketSeries {R : Type*} [CommRing R] {m : ℕ} {X : ChordSeries R m} :
    ∀ {l : List (ChordSeries R m)},
      (∀ t ∈ l, t ∈ bracketSeries R m 1 ∧ t * X - X * t ∈ bracketSeries R m 2) →
      l.prod * X - X * l.prod ∈ bracketSeries R m (l.length + 1) ∧
        l.prod ∈ bracketSeries R m l.length
  | [], _ => by simp [mem_bracketSeries_zero]
  | t :: l, h => by
    obtain ⟨ih, ih'⟩ :=
        prod_commutator_mem_bracketSeries fun s hs => h s (List.mem_cons_of_mem t hs)
    obtain ⟨h1, h2⟩ := h t List.mem_cons_self
    simp only [List.prod_cons, List.length_cons]
    have e0 := mul_mem_bracketSeries h1 ih'
    rw [show 1 + l.length = l.length + 1 by omega] at e0
    refine ⟨?_, e0⟩
    rw [show t * l.prod * X - X * (t * l.prod) =
      t * (l.prod * X - X * l.prod) + (t * X - X * t) * l.prod by noncomm_ring]
    have e1 := mul_mem_bracketSeries h1 ih
    have e2 := mul_mem_bracketSeries h2 ih'
    rw [show 1 + (l.length + 1) = l.length + 1 + 1 by omega] at e1
    rw [show 2 + l.length = l.length + 1 + 1 by omega] at e2
    exact add_mem e1 e2

/-- One insertion more. -/
theorem insert_step_mem {R : Type*} [CommRing R] {m d : ℕ} {S C X X' P t : ChordSeries R m}
    (ih : S - X' * P ∈ bracketSeries R m (d + 1)) (hP : P ∈ bracketSeries R m d)
    (hC : C - 1 ∈ bracketSeries R m 1) (hCt : C - 1 - t ∈ bracketSeries R m 2)
    (ht : t ∈ bracketSeries R m 1) (htX : t * X - X * t ∈ bracketSeries R m 2)
    (hPX : P * X - X * P ∈ bracketSeries R m (d + 1)) :
    S * (C - 1) * X - X' * X * (P * t) ∈ bracketSeries R m (d + 1 + 1) := by
  rw [show S * (C - 1) * X - X' * X * (P * t) = (S - X' * P) * (C - 1) * X +
      X' * P * (C - 1 - t) * X + X' * (P * (t * X - X * t) + (P * X - X * P) * t) by noncomm_ring]
  have e1 := mul_mem_bracketSeries ih hC
  have e2 := mul_mem_bracketSeries (mul_mem_bracketSeries_left X' hP) hCt
  have e3 := mul_mem_bracketSeries hP htX
  have e4 := mul_mem_bracketSeries hPX ht
  exact add_mem (add_mem (mul_mem_bracketSeries_right _ e1) (mul_mem_bracketSeries_right _ e2))
    (mul_mem_bracketSeries_left _ (add_mem e3 e4))

namespace CupTree

open StrandBlocks BraidGroup

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : FreeSeries R (Fin 2)} {n : ℕ}
  (hΦ : IsDrinfeldSeries Φ)
include hΦ

/-- With pure insertions whose series are one plus a central part, the alternating sum in the comb
is the word without insertions times these parts, up to one more bracket. -/
theorem sum_placeValue_insertWord_sub_mem : ∀ {d : ℕ} (x : Fin (d + 1) → BraidWord n)
    (c : Fin d → BraidWord n) (T : Fin d → gradedCompletion (degree R n)),
    (∀ i, toPerm (ofWord (x i)) = 1) → (∀ i, ofWord (c i) ∈ abelianKernel hΦ) →
    (∀ i, abelianSeries (T i) = 0) →
    (∀ i, toChordSeries (placeValue Φ (c i)) - 1 - toChordSeries (T i) ∈ bracketSeries R n 2) →
    (toChordSeries (∑ s, BracketWord.sign s • placeValue Φ (insertWord x c s)) -
        toChordSeries (placeValue Φ (insertWord x c fun _ => true)) *
          (List.ofFn fun i => toChordSeries (T i)).reverse.prod ∈ bracketSeries R n (d + 1)) ∧
      (List.ofFn fun i => toChordSeries (T i)).reverse.prod ∈ bracketSeries R n d
  | 0, x, c, T, _, _, _, _ => by
    refine ⟨?_, mem_bracketSeries_zero _⟩
    rw [map_sum, Fintype.sum_unique, map_zsmul toChordSeries]
    simp [insertWord, BracketWord.sign]
  | d + 1, x, c, T, hx, hc, hT, hcT => by
    obtain ⟨ih, ihP⟩ := sum_placeValue_insertWord_sub_mem (fun i => x i.succ) (fun i => c i.succ)
      (fun i => T i.succ) (fun i => hx i.succ) (fun i => hc i.succ) (fun i => hT i.succ)
      fun i => hcT i.succ
    set P := (List.ofFn fun i : Fin d => toChordSeries (T i.succ)).reverse.prod
    set A : (Fin d → Bool) → ChordSeries R n := fun s =>
      toChordSeries (placeValue Φ (insertWord (fun i => x i.succ) (fun i => c i.succ) s))
    have hprod : (List.ofFn fun i => toChordSeries (T i)).reverse.prod =
        P * toChordSeries (T 0) := by
      rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton]
    have hT0 := toChordSeries_mem_bracketSeries_one (hT 0)
    rw [hprod]
    refine ⟨?_, mul_mem_bracketSeries ihP hT0⟩
    have hsum : toChordSeries (∑ s, BracketWord.sign s • placeValue Φ (insertWord x c s)) =
        (∑ s, BracketWord.sign s • A s) * (toChordSeries (placeValue Φ (c 0)) - 1) *
          toChordSeries (placeValue Φ (x 0)) := by
      rw [map_sum, ← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type,
        Fintype.sum_bool, mul_sub, mul_one, Finset.sum_mul, ← Finset.sum_sub_distrib,
        Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hs : ∀ b, BracketWord.sign ((Fin.consEquiv fun _ : Fin (d + 1) => Bool) (b, s)) =
          (if b then -1 else 1) * BracketWord.sign s := fun b => by
        simp [BracketWord.sign, Fin.prod_univ_succ, Fin.consEquiv]
      rw [hs, hs, map_zsmul toChordSeries, map_zsmul toChordSeries]
      simp only [Fin.consEquiv_apply, insertWord, Fin.cons_zero, Fin.cons_succ, if_true, if_false,
        Bool.false_eq_true, List.nil_append, placeValue_append, (hc 0).1, hx, relabel_one, map_mul,
        one_mul, A, sub_mul, smul_mul_assoc, neg_mul, neg_zsmul]
      abel
    have hX : toChordSeries (placeValue Φ (insertWord x c fun _ => true)) =
        toChordSeries (placeValue Φ (insertWord (fun i => x i.succ) (fun i => c i.succ)
          fun _ => true)) * toChordSeries (placeValue Φ (x 0)) := by
      simp [insertWord, placeValue_append, hx]
    have hA : toChordSeries (∑ s, BracketWord.sign s •
        placeValue Φ (insertWord (fun i => x i.succ) (fun i => c i.succ) s)) =
          ∑ s, BracketWord.sign s • A s := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun s _ => map_zsmul toChordSeries _ _
    rw [hA] at ih
    rw [hsum, hX]
    have hC := toChordSeries_sub_mem_bracketSeries
      (((abelianSeries_placeValue hΦ (c 0)).trans (hc 0).2).trans (map_one _).symm)
    rw [map_one] at hC
    have hTX := commutator_mem_bracketSeries_two (hT 0) (placeValue Φ (x 0))
    rw [toChordSeries_sub', map_mul, map_mul] at hTX
    have hl : ∀ t ∈ (List.ofFn fun i : Fin d => toChordSeries (T i.succ)).reverse,
        t ∈ bracketSeries R n 1 ∧ t * toChordSeries (placeValue Φ (x 0)) -
          toChordSeries (placeValue Φ (x 0)) * t ∈ bracketSeries R n 2 := fun t ht => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 ht)
      have h := commutator_mem_bracketSeries_two (hT i.succ) (placeValue Φ (x 0))
      rw [toChordSeries_sub', map_mul, map_mul] at h
      exact ⟨toChordSeries_mem_bracketSeries_one (hT i.succ), h⟩
    have hP := (prod_commutator_mem_bracketSeries hl).1
    rw [List.length_reverse, List.length_ofFn] at hP
    exact insert_step_mem ih ihP hC (hcT 0) hT0 hTX hP

/-- The alternating sum of braid values is that in the comb on the braided strands, up to one
more bracket than insertions. -/
theorem sum_braidValue_insertWord_sub_mem {d : ℕ} (x : Fin (d + 1) → BraidWord n)
    (c : Fin d → BraidWord n) (hx : ∀ i, toPerm (ofWord (x i)) = 1)
    (hc : ∀ i, ofWord (c i) ∈ abelianKernel hΦ) :
    ∑ s, BracketWord.sign s • braidValue (toChordSeries (onThreeStrands Φ)) (insertWord x c s) -
        ChordSeries.extendStrands (Fin.natAddEmb n)
          (toChordSeries (∑ s, BracketWord.sign s • placeValue Φ (insertWord x c s))) ∈
      bracketSeries R (n + n) (d + 1) := by
  have hπ : toPerm (ofWord (insertWord x c fun _ => true)) = 1 := by
    induction d with
    | zero => exact hx 0
    | succ d ih =>
      simp only [insertWord, ofWord_append, map_mul, if_true, hx, one_mul, ofWord_nil]
      exact ih _ _ (fun i => hx i.succ) fun i => hc i.succ
  have hcomb : abelianSeries (combSeries Φ n) = 1 := by
    rw [combSeries, map_list_prod, List.prod_eq_one]
    intro a ha
    simp only [List.map_map, List.mem_map, Function.comp_apply] at ha
    obtain ⟨k, -, rfl⟩ := ha
    rw [combFactor, map_mul, abelianSeries_assoc hΦ, abelianSeries_assoc hΦ, one_mul]
  have hg : toChordSeries (combSeries Φ n) - 1 ∈ bracketSeries R (n + n) 1 := by
    have h := toChordSeries_sub_mem_bracketSeries (hcomb.trans (map_one _).symm)
    rwa [map_one] at h
  have key : toChordSeries (combSeries Φ n) *
      ∑ s, BracketWord.sign s • braidValue (toChordSeries (onThreeStrands Φ)) (insertWord x c s) =
      ChordSeries.extendStrands (Fin.natAddEmb n)
          (toChordSeries (∑ s, BracketWord.sign s • placeValue Φ (insertWord x c s))) *
        toChordSeries (combSeries Φ n) := by
    rw [extendStrands_toChordSeries _ rightPlaces rightPlaces_eq_some, map_sum, map_sum,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_smul_comm, map_zsmul (strandMapSeries rightPlaces), map_zsmul toChordSeries,
      smul_mul_assoc, ← map_mul toChordSeries]
    refine congrArg _ ?_
    have h := permuteStrands_combSeries_mul_braidValue hΦ (insertWord x c s)
    rwa [(toPerm_insertWord hΦ x c hc s).trans hπ, rightPerm_one, permuteStrands_toChordSeries,
      relabel_one] at h
  set g := toChordSeries (combSeries Φ n)
  set B := ∑ s, BracketWord.sign s • braidValue (toChordSeries (onThreeStrands Φ))
      (insertWord x c s)
  set E := ChordSeries.extendStrands (Fin.natAddEmb n)
    (toChordSeries (∑ s, BracketWord.sign s • placeValue Φ (insertWord x c s)))
  have hB : B ∈ bracketSeries R (n + n) d := sum_braidValue_insertWord_mem_bracketSeries hΦ x c hc
  have hE : E ∈ bracketSeries R (n + n) d :=
    extendStrands_mem_bracketSeries _ (sum_placeValue_insertWord_mem hΦ x c hc)
  rw [show B - E = E * (g - 1) - (g - 1) * B by rw [sub_mul, one_mul, mul_sub, mul_one, key]; abel]
  refine sub_mem (mul_mem_bracketSeries hE hg) ?_
  rw [add_comm d 1]
  exact mul_mem_bracketSeries hg hB

end CupTree

end FiniteType

end Canon
