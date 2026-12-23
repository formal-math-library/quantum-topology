import Canon.Lemmas.QuantumGroup.TwistedAd
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Commutators of iterated twisted commutators with lowering elements

Let `S m = twAd x (serreTwists r p m) z` be the iterated twisted commutator of `x` on `z` with
twists `r, r p, …, r p^(m-1)` (so `S (m + 1) = x * S m - (r * p ^ m) • (S m * x)`).  The quantum
Serre element is the case `p = v ^ 2`, `r = v ^ (1 - n)`, `m = n`.

Main results:

* `twAd_serreTwists_mul_same`: the commutator of `S (m + 1)` with an element `f` such that
  `x * f = f * x + c • (K - Kinv)` and `z * f = f * z`;
* `twAd_serreTwists_mul_other`: the commutator of `S m` with an element `f` such that
  `x * f = f * x` and `z * f = f * z + c • (K - Kinv)`;
* `twAd_serreTwists_mul_same_comm`, `twAd_serreTwists_mul_other_comm`: criteria for `S n` to
  commute with `f`.  They give that quantum Serre elements in the raising generators commute
  with all lowering generators in any algebra satisfying the other relations.
-/

namespace QuantumGroup

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]

/-- There are `m` twists in `serreTwists c p m`. -/
theorem length_serreTwists (c p : k) (m : ℕ) : (serreTwists c p m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [ih]

/-- Rescaling the two arguments rescales the iterated twisted commutator. -/
theorem twAd_smul_smul (a b : k) (x z : A) (ts : List k) :
    twAd (a • x) ts (b • z) = (a ^ ts.length * b) • twAd x ts z := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [twAd_cons, twAd_cons, ih]
    simp only [smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, List.length_cons]
    congr 1
    · congr 1; ring
    · congr 1; ring

/-- An element commuting with `x` and `z` commutes with their iterated twisted commutators. -/
theorem twAd_mul_comm {x z f : A} (hx : x * f = f * x) (hz : z * f = f * z) (ts : List k) :
    twAd x ts z * f = f * twAd x ts z := by
  induction ts with
  | nil => simpa using hz
  | cons t ts ih =>
    have h1 : x * twAd x ts z * f = f * (x * twAd x ts z) := by
      rw [mul_assoc, ih, ← mul_assoc, hx, mul_assoc]
    have h2 : twAd x ts z * x * f = f * (twAd x ts z * x) := by
      rw [mul_assoc, hx, ← mul_assoc, ih, mul_assoc]
    rw [twAd_cons, sub_mul, smul_mul_assoc, h1, h2, mul_sub, mul_smul_comm]

/-- An element that commutes with `x` and `z` up to scalars commutes with their iterated
twisted commutators up to a scalar. -/
theorem twAd_semiconj {x z g : A} {a b : k} (hx : g * x = a • (x * g))
    (hz : g * z = b • (z * g)) (ts : List k) :
    g * twAd x ts z = (b * a ^ ts.length) • (twAd x ts z * g) := by
  induction ts with
  | nil => simpa using hz
  | cons t ts ih =>
    have h1 : g * (x * twAd x ts z) = (b * a ^ (ts.length + 1)) • (x * twAd x ts z * g) := by
      calc g * (x * twAd x ts z) = (g * x) * twAd x ts z := (mul_assoc _ _ _).symm
        _ = a • (x * (g * twAd x ts z)) := by rw [hx, smul_mul_assoc, mul_assoc]
        _ = (b * a ^ (ts.length + 1)) • (x * twAd x ts z * g) := by
            rw [ih, mul_smul_comm, smul_smul, ← mul_assoc x]; congr 1; ring
    have h2 : g * (twAd x ts z * x) = (b * a ^ (ts.length + 1)) • (twAd x ts z * x * g) := by
      calc g * (twAd x ts z * x) = (g * twAd x ts z) * x := (mul_assoc _ _ _).symm
        _ = (b * a ^ ts.length) • (twAd x ts z * (g * x)) := by
            rw [ih, smul_mul_assoc, mul_assoc]
        _ = (b * a ^ (ts.length + 1)) • (twAd x ts z * x * g) := by
            rw [hx, mul_smul_comm, smul_smul, ← mul_assoc (twAd x ts z)]; congr 1; ring
    rw [twAd_cons, List.length_cons, mul_sub, mul_smul_comm, h1, h2, sub_mul, smul_sub,
      smul_mul_assoc, smul_comm]

/-- The commutator of `S (m + 1)` with a lowering element `f` such that
`x * f = f * x + c • (K - Kinv)` and `z * f = f * z`, where `K`, `Kinv` commute with `x` and
`z` up to the scalars `p`, `p'`, `r`, `r'` and `p * p' = 1`. -/
theorem twAd_serreTwists_mul_same {x z f K Kinv : A} {p p' r r' c : k} (hpp : p * p' = 1)
    (hKx : K * x = p • (x * K)) (hKx' : Kinv * x = p' • (x * Kinv))
    (hKz : K * z = r • (z * K)) (hKz' : Kinv * z = r' • (z * Kinv))
    (hxf : x * f = f * x + c • (K - Kinv)) (hzf : z * f = f * z) (m : ℕ) :
    twAd x (serreTwists r p (m + 1)) z * f = f * twAd x (serreTwists r p (m + 1)) z +
      (c * ∑ s ∈ Finset.range (m + 1), (r * p ^ s - r' * p' ^ s)) •
        (twAd x (serreTwists r p m) z * Kinv) := by
  have hKS : ∀ m, K * twAd x (serreTwists r p m) z
      = (r * p ^ m) • (twAd x (serreTwists r p m) z * K) := fun m => by
    have h := twAd_semiconj hKx hKz (serreTwists r p m)
    rwa [length_serreTwists] at h
  have hKS' : ∀ m, Kinv * twAd x (serreTwists r p m) z
      = (r' * p' ^ m) • (twAd x (serreTwists r p m) z * Kinv) := fun m => by
    have h := twAd_semiconj hKx' hKz' (serreTwists r p m)
    rwa [length_serreTwists] at h
  -- the general step: from the commutator of `T` with `f` to that of `x * T - t • (T * x)`
  have step : ∀ (T T' : A) (t t' d : k), K * T = t • (T * K) → Kinv * T = t' • (T * Kinv) →
      T * f = f * T + d • (T' * Kinv) →
      (x * T - t • (T * x)) * f = f * (x * T - t • (T * x))
        + d • (x * T' * Kinv) - (t * d * p') • (T' * x * Kinv) + (c * (t - t')) • (T * Kinv) := by
    intro T T' t t' d hKT hKT' hTf
    have a1 : x * T * f = f * (x * T) + c • (K * T) - c • (Kinv * T) + d • (x * T' * Kinv) := by
      calc x * T * f = x * (T * f) := mul_assoc _ _ _
        _ = (x * f) * T + d • (x * T' * Kinv) := by
            rw [hTf]; simp only [mul_add, mul_smul_comm, mul_assoc]
        _ = f * (x * T) + c • (K * T) - c • (Kinv * T) + d • (x * T' * Kinv) := by
            rw [hxf]; simp only [add_mul, smul_mul_assoc, sub_mul, smul_sub, mul_assoc]; abel
    have a2 : T * x * f = f * (T * x) + c • (T * K) - c • (T * Kinv)
        + (d * p') • (T' * x * Kinv) := by
      calc T * x * f = T * (x * f) := mul_assoc _ _ _
        _ = (T * f) * x + c • (T * K) - c • (T * Kinv) := by
            rw [hxf]; simp only [mul_add, mul_smul_comm, mul_sub, smul_sub, mul_assoc]; abel
        _ = f * (T * x) + d • (T' * (Kinv * x)) + c • (T * K) - c • (T * Kinv) := by
            rw [hTf]; simp only [add_mul, smul_mul_assoc, mul_assoc]
        _ = f * (T * x) + c • (T * K) - c • (T * Kinv) + (d * p') • (T' * x * Kinv) := by
            rw [hKx']; simp only [mul_smul_comm, smul_smul, mul_assoc]; abel
    rw [sub_mul, smul_mul_assoc, a1, a2, hKT, hKT']
    simp only [mul_sub, mul_smul_comm, smul_smul, smul_add, smul_sub]
    module
  induction m with
  | zero =>
    have h := step z 0 r r' 0 hKz hKz' (by simpa using hzf)
    simp only [zero_smul, add_zero, mul_zero, sub_zero, zero_mul] at h
    simpa using h
  | succ m ih =>
    have hp : r * p ^ (m + 1) * p' = r * p ^ m := by
      rw [pow_succ, mul_assoc, mul_assoc, hpp, mul_one]
    have h := step _ _ _ _ _ (hKS (m + 1)) (hKS' (m + 1)) ih
    rw [serreTwists_succ r p (m + 1), twAd_cons, h, Finset.sum_range_succ _ (m + 1)]
    have e0 : twAd x (serreTwists r p (m + 1)) z * Kinv
        = x * twAd x (serreTwists r p m) z * Kinv
          - (r * p ^ m) • (twAd x (serreTwists r p m) z * x * Kinv) := by
      rw [serreTwists_succ, twAd_cons, sub_mul, smul_mul_assoc]
    rw [e0]
    have e1 : r * p ^ (m + 1) * (c * ∑ s ∈ Finset.range (m + 1), (r * p ^ s - r' * p' ^ s)) * p'
        = (c * ∑ s ∈ Finset.range (m + 1), (r * p ^ s - r' * p' ^ s)) * (r * p ^ m) := by
      rw [← hp]; ring
    rw [e1]
    module

/-- If the scalars `r * p ^ s - r' * p' ^ s`, `s < n`, sum to zero, the iterated twisted
commutator `S n` commutes with the lowering element `f` paired with `x`. -/
theorem twAd_serreTwists_mul_same_comm {x z f K Kinv : A} {p p' r r' c : k} (hpp : p * p' = 1)
    (hKx : K * x = p • (x * K)) (hKx' : Kinv * x = p' • (x * Kinv))
    (hKz : K * z = r • (z * K)) (hKz' : Kinv * z = r' • (z * Kinv))
    (hxf : x * f = f * x + c • (K - Kinv)) (hzf : z * f = f * z) (n : ℕ)
    (hn : ∑ s ∈ Finset.range n, (r * p ^ s - r' * p' ^ s) = 0) :
    twAd x (serreTwists r p n) z * f = f * twAd x (serreTwists r p n) z := by
  cases n with
  | zero => simpa using hzf
  | succ m =>
    rw [twAd_serreTwists_mul_same hpp hKx hKx' hKz hKz' hxf hzf m, hn, mul_zero, zero_smul,
      add_zero]

/-- The commutator of `S m` with a lowering element `f` such that `x * f = f * x` and
`z * f = f * z + c • (K - Kinv)`, where `K * x = s • (x * K)` and `Kinv * x = s' • (x * Kinv)`. -/
theorem twAd_serreTwists_mul_other {x z f K Kinv : A} {p r s s' c : k}
    (hKx : K * x = s • (x * K)) (hKx' : Kinv * x = s' • (x * Kinv))
    (hxf : x * f = f * x) (hzf : z * f = f * z + c • (K - Kinv)) (m : ℕ) :
    twAd x (serreTwists r p m) z * f = f * twAd x (serreTwists r p m) z +
      c • ((∏ i ∈ Finset.range m, (1 - r * p ^ i * s)) • (x ^ m * K)
        - (∏ i ∈ Finset.range m, (1 - r * p ^ i * s')) • (x ^ m * Kinv)) := by
  induction m with
  | zero => simpa [smul_sub] using hzf
  | succ m ih =>
    rw [serreTwists_succ, twAd_cons, Finset.prod_range_succ, Finset.prod_range_succ]
    generalize twAd x (serreTwists r p m) z = T at ih ⊢
    generalize ∏ i ∈ Finset.range m, (1 - r * p ^ i * s) = a at ih ⊢
    generalize ∏ i ∈ Finset.range m, (1 - r * p ^ i * s') = a' at ih ⊢
    have a1 : x * T * f = f * (x * T) + (c * a) • (x ^ (m + 1) * K)
        - (c * a') • (x ^ (m + 1) * Kinv) := by
      calc x * T * f = x * (T * f) := mul_assoc _ _ _
        _ = (x * f) * T + (c * a) • (x ^ (m + 1) * K) - (c * a') • (x ^ (m + 1) * Kinv) := by
            rw [ih]
            simp only [mul_add, mul_smul_comm, mul_sub, smul_sub, smul_smul, pow_succ',
              mul_assoc]
            abel
        _ = f * (x * T) + (c * a) • (x ^ (m + 1) * K) - (c * a') • (x ^ (m + 1) * Kinv) := by
            rw [hxf, mul_assoc]
    have a2 : T * x * f = f * (T * x) + (c * a * s) • (x ^ (m + 1) * K)
        - (c * a' * s') • (x ^ (m + 1) * Kinv) := by
      calc T * x * f = T * (x * f) := mul_assoc _ _ _
        _ = (T * f) * x := by rw [hxf, mul_assoc]
        _ = f * (T * x) + (c * a) • (x ^ m * (K * x)) - (c * a') • (x ^ m * (Kinv * x)) := by
            rw [ih]
            simp only [add_mul, smul_mul_assoc, sub_mul, smul_sub, smul_smul, mul_assoc]
            abel
        _ = f * (T * x) + (c * a * s) • (x ^ (m + 1) * K)
              - (c * a' * s') • (x ^ (m + 1) * Kinv) := by
            rw [hKx, hKx']
            simp only [mul_smul_comm, smul_smul, ← mul_assoc, ← pow_succ]
    rw [sub_mul, smul_mul_assoc, a1, a2]
    simp only [mul_sub, mul_smul_comm, smul_smul, smul_add, smul_sub]
    module

/-- If both products of the scalars `1 - r * p ^ i * s` and `1 - r * p ^ i * s'`, `i < n`,
vanish, the iterated twisted commutator `S n` commutes with the lowering element paired
with `z`. -/
theorem twAd_serreTwists_mul_other_comm {x z f K Kinv : A} {p r s s' c : k}
    (hKx : K * x = s • (x * K)) (hKx' : Kinv * x = s' • (x * Kinv))
    (hxf : x * f = f * x) (hzf : z * f = f * z + c • (K - Kinv)) (n : ℕ)
    (hn : ∏ i ∈ Finset.range n, (1 - r * p ^ i * s) = 0)
    (hn' : ∏ i ∈ Finset.range n, (1 - r * p ^ i * s') = 0) :
    twAd x (serreTwists r p n) z * f = f * twAd x (serreTwists r p n) z := by
  rw [twAd_serreTwists_mul_other hKx hKx' hxf hzf n, hn, hn', zero_smul, zero_smul, sub_zero,
    smul_zero, add_zero]

end QuantumGroup
