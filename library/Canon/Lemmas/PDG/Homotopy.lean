import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.NoncommRing

/-!
# The homotopy operator of `p`-complexes

For maps `dM`, `dN` with `dM ^ p = 0`, `dN ^ p = 0` the null-homotopic maps from `M` to `N` are
the `∑ i, dN ^ (p - 1 - i) ∘ h ∘ dM ^ i`. In characteristic `p` this sum is the `(p - 1)`-st
iterated commutator of `h` with the differentials (`PComplex.sum_homotopy_eq_iterate`). It follows
that it is linear over any algebra with a compatible derivation over which `h` is linear
(`PComplex.sum_homotopy_smul`) and that an operator `L` with `d L - L d = 1` gives a contraction
(`PComplex.sum_homotopy_of_commutator_eq_one`).
-/

open Finset

namespace PComplex

/-- In a ring where the prime `p` is zero, `(p - 1).choose i = (-1) ^ i` for `i < p`. -/
theorem choose_pred_eq_neg_one_pow {A : Type*} [Ring A] {p : ℕ} (hp : p.Prime) (hpA : (p : A) = 0)
    {i : ℕ} (hi : i < p) : (((p - 1).choose i : ℕ) : A) = (-1) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨c, hc⟩ := hp.dvd_choose_self (k := i + 1) (by omega) hi
    have h : (((p - 1).choose i : ℕ) : A) + (((p - 1).choose (i + 1) : ℕ) : A) = 0 := by
      rw [← Nat.cast_add, ← Nat.choose_succ_succ', show p - 1 + 1 = p by omega, hc, Nat.cast_mul,
        hpA, zero_mul]
    rw [eq_neg_of_add_eq_zero_right h, ih (by omega), pow_succ, mul_neg, mul_one]

/-- For commuting `x`, `y` in a ring where the prime `p` is zero,
`(x - y) ^ (p - 1) = ∑ i, x ^ (p - 1 - i) * y ^ i`. -/
theorem sub_pow_pred_of_commute {A : Type*} [Ring A] {p : ℕ} (hp : p.Prime) (hpA : (p : A) = 0)
    {x y : A} (h : Commute x y) :
    (x - y) ^ (p - 1) = ∑ i ∈ range p, x ^ (p - 1 - i) * y ^ i := by
  rw [show x - y = -y + x by abel, (h.symm.neg_left).add_pow,
    show p - 1 + 1 = p from Nat.succ_pred_eq_of_pos hp.pos]
  refine sum_congr rfl fun i hi => ?_
  rw [choose_pred_eq_neg_one_pow hp hpA (mem_range.mp hi), neg_pow, (h.pow_pow _ _).eq]
  rcases Nat.even_or_odd i with he | ho
  · simp [he.neg_one_pow]
  · simp [ho.neg_one_pow]

variable {k M N : Type*} [CommRing k] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  {p : ℕ} (dM : M →ₗ[k] M) (dN : N →ₗ[k] N)

/-- The homotopy sum is the iterated commutator with the differentials in characteristic `p`. -/
theorem sum_homotopy_eq_iterate (hp : p.Prime) (hpk : (p : k) = 0) (h : M →ₗ[k] N) :
    ∑ i ∈ range p, (dN ^ (p - 1 - i)).comp (h.comp (dM ^ i)) =
      (fun g => dN.comp g - g.comp dM)^[p - 1] h := by
  let X : Module.End k (M →ₗ[k] N) := LinearMap.llcomp k M N N dN
  let Y : Module.End k (M →ₗ[k] N) := LinearMap.lcomp k N dM
  have hcomm : Commute X Y := LinearMap.ext fun g => LinearMap.ext fun m => rfl
  have hcast : (p : Module.End k (M →ₗ[k] N)) = 0 := by
    rw [← map_natCast (algebraMap k (Module.End k (M →ₗ[k] N))), hpk, map_zero]
  have hX : ∀ (j : ℕ) (g : M →ₗ[k] N), (X ^ j) g = (dN ^ j).comp g := by
    intro j
    induction j with
    | zero => intro g; rfl
    | succ j ih => intro g; rw [pow_succ', Module.End.mul_apply, ih, pow_succ']; rfl
  have hY : ∀ (j : ℕ) (g : M →ₗ[k] N), (Y ^ j) g = g.comp (dM ^ j) := by
    intro j
    induction j with
    | zero => intro g; rfl
    | succ j ih => intro g; rw [pow_succ', Module.End.mul_apply, ih, pow_succ]; rfl
  have hiter := Module.End.pow_apply (X - Y) (p - 1) h
  rw [sub_pow_pred_of_commute hp hcast hcomm, LinearMap.sum_apply] at hiter
  refine Eq.trans (sum_congr rfl fun i _ => ?_) hiter
  rw [Module.End.mul_apply, hX, hY]

/-- A linear map between spaces of maps that commutes with the commutators with the differentials
sends homotopy sums to homotopy sums. -/
theorem map_sum_homotopy {M' N' : Type*} [AddCommGroup M'] [Module k M'] [AddCommGroup N']
    [Module k N'] (hp : p.Prime) (hpk : (p : k) = 0) (dM' : M' →ₗ[k] M') (dN' : N' →ₗ[k] N')
    (Φ : (M →ₗ[k] N) →ₗ[k] (M' →ₗ[k] N'))
    (hΦ : ∀ g, Φ (dN.comp g - g.comp dM) = dN'.comp (Φ g) - (Φ g).comp dM') (h : M →ₗ[k] N) :
    Φ (∑ i ∈ range p, (dN ^ (p - 1 - i)).comp (h.comp (dM ^ i))) =
      ∑ i ∈ range p, (dN' ^ (p - 1 - i)).comp ((Φ h).comp (dM' ^ i)) := by
  rw [sum_homotopy_eq_iterate dM dN hp hpk, sum_homotopy_eq_iterate dM' dN' hp hpk]
  exact Function.Semiconj.iterate_right (f := ⇑Φ) (ga := fun g => dN.comp g - g.comp dM)
    (gb := fun g => dN'.comp g - g.comp dM') hΦ (p - 1) h

section Linear

variable {A : Type*} [Semiring A] [Module A M] [Module A N] {dA : A → A}

variable {dM dN} in
/-- If `h` is linear over an algebra with a derivation for which both differentials obey the
Leibniz rule, then so is its homotopy sum, in characteristic `p`. -/
theorem sum_homotopy_smul (hp : p.Prime) (hpk : (p : k) = 0)
    (hM : ∀ (a : A) (m : M), dM (a • m) = dA a • m + a • dM m)
    (hN : ∀ (a : A) (x : N), dN (a • x) = dA a • x + a • dN x) {h : M →ₗ[k] N}
    (hh : ∀ (a : A) (m : M), h (a • m) = a • h m) (a : A) (m : M) :
    (∑ i ∈ range p, (dN ^ (p - 1 - i)).comp (h.comp (dM ^ i))) (a • m) =
      a • (∑ i ∈ range p, (dN ^ (p - 1 - i)).comp (h.comp (dM ^ i))) m := by
  rw [sum_homotopy_eq_iterate dM dN hp hpk]
  revert a m
  generalize p - 1 = j
  induction j with
  | zero => simpa using hh
  | succ j ih =>
    intro a m
    simp only [Function.iterate_succ', Function.comp_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, ih, hM, hN, map_add, smul_sub]
    abel

end Linear

/-- If `e` is an idempotent commuting with `d` and `d L - L d = e`, then `e` is the homotopy sum
of `-(e L e) ^ (p - 1) e`. -/
theorem sum_homotopy_of_commutator_eq_proj (hp : p.Prime) (hpk : (p : k) = 0) (d : M →ₗ[k] M)
    {e L : M →ₗ[k] M} (he : e * e = e) (hde : d * e = e * d) (hL : d * L - L * d = e) :
    ∑ i ∈ range p,
        (d ^ (p - 1 - i)).comp ((-((e * L * e) ^ (p - 1) * e)).comp (d ^ i)) = e := by
  set K := e * L * e with hK
  have heK : e * K = K := by rw [hK, ← mul_assoc, ← mul_assoc, he]
  have hKe : K * e = K := by rw [hK, mul_assoc, he]
  have hdK : d * K - K * d = e := by
    calc d * K - K * d = d * e * (L * e) - e * L * (e * d) := by rw [hK]; noncomm_ring
      _ = e * d * (L * e) - e * L * (d * e) := by rw [hde]
      _ = e * (d * L - L * d) * e := by noncomm_ring
      _ = e := by rw [hL, he, he]
  have hpow : ∀ m, d * (K ^ m * e) - K ^ m * e * d = m • (K ^ (m - 1) * e) := by
    intro m
    induction m with
    | zero => simp [hde]
    | succ m ih =>
      rw [show d * (K ^ (m + 1) * e) - K ^ (m + 1) * e * d =
        (d * K - K * d) * (K ^ m * e) + K * (d * (K ^ m * e) - K ^ m * e * d) by
          rw [pow_succ']; noncomm_ring, ih, hdK, mul_smul_comm, succ_nsmul', Nat.add_sub_cancel]
      rcases m with _ | m
      · simp [he]
      · rw [Nat.add_sub_cancel, ← mul_assoc K (K ^ m) e, ← pow_succ', ← mul_assoc,
          pow_succ', ← mul_assoc e K, heK, ← pow_succ']
  have hit : ∀ j ≤ p - 1, (fun g => d.comp g - g.comp d)^[j] (-(K ^ (p - 1) * e)) =
      (p - 1).descFactorial j • -(K ^ (p - 1 - j) * e) := by
    intro j
    induction j with
    | zero => intro; simp
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ', Function.comp_apply, ih (by omega), Nat.descFactorial_succ,
        Nat.sub_add_eq]
      change d * _ - _ * d = _
      rw [smul_neg, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, neg_sub_neg, ← smul_sub,
        show K ^ (p - 1 - j) * e * d - d * (K ^ (p - 1 - j) * e) =
          -(d * (K ^ (p - 1 - j) * e) - K ^ (p - 1 - j) * e * d) by abel, hpow, smul_neg, smul_smul,
        smul_neg, mul_comm]
  rw [sum_homotopy_eq_iterate d d hp hpk, hit _ le_rfl, Nat.descFactorial_self, Nat.sub_self,
    pow_zero, one_mul, smul_neg, ← Nat.cast_smul_eq_nsmul k]
  have := Fact.mk hp
  have hw : (((p - 1).factorial : ℕ) : k) = -1 := by
    obtain ⟨c, hc⟩ : p ∣ (p - 1).factorial + 1 :=
      (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; simp [ZMod.wilsons_lemma])
    refine eq_neg_of_add_eq_zero_left ?_
    have h := congrArg (Nat.cast (R := k)) hc
    push_cast at h
    rw [h, hpk, zero_mul]
  rw [hw, neg_one_smul, neg_neg]

/-- An operator with `d L - L d = 1` gives a contracting homotopy `-L ^ (p - 1)`. -/
theorem sum_homotopy_of_commutator_eq_one (hp : p.Prime) (hpk : (p : k) = 0) (d : M →ₗ[k] M)
    {L : M →ₗ[k] M} (hL : d * L - L * d = 1) :
    ∑ i ∈ range p, (d ^ (p - 1 - i)).comp ((-L ^ (p - 1)).comp (d ^ i)) = 1 := by
  simpa using sum_homotopy_of_commutator_eq_proj hp hpk d (mul_one 1)
    ((mul_one d).trans (one_mul d).symm) hL

end PComplex
