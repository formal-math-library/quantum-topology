/-
The quasi-R-matrix of quantum `sl₂` and the divided powers: the intertwining identity term by
term.
-/
import Canon.Lemmas.QuantumGroup.Sl2RMatrix.Algebra
import Canon.Lemmas.QuantumGroup.DividedPower

/-!
# The quasi-R-matrix of quantum `sl₂` and the divided powers

Let `E`, `F`, `K`, `K⁻¹` satisfy the relations of quantum `sl₂` at `v`, and let
`Θ = ∑ₜ κₜ Eᵗ ⊗ Fᵗ`, `κₜ = v ^ (t (t + 1) / 2) (1 - v⁻²) ^ t`, be the quasi-R-matrix.  The relation
`Θ Δ(x) = Δ'(x) Θ` for the `n`-th power `x = E ^ n`, read off at the term `E ^ m ⊗ -` of the
first factor, is the identity

`∑ₐ c(m, n, a) F ^ (m - a) K ^ a E ^ (n - a) = ∑ₐ c(m, n, a) E ^ (n - a) K ^ (-a) F ^ (m - a)`

in the algebra, with `c(m, n, a) = κ_(m - a) v ^ (-a (n - a)) [m choose a] [n choose a] [a]!`
(`QuantumGroup.Sl2RMatrix.sum_closedCoeff_smul_eq`).  Both sides are obtained from the sequence
`κₘ F ^ m` by `n` steps, on the right with `K` and `E` for the left side and on the left with
`K⁻¹` and `E` for the right side; the two kinds of steps commute, and one step of either kind
gives the same sequence, which is the commutator of `E` with a power of `F`.

Divided by `[n]!`, when it does not vanish, this is the identity for the divided power
`E^(n)` (`QuantumGroup.Sl2RMatrix.sum_quasiCoeff_smul_dividedPower_eq`), which has coefficients
in `ℤ[v, v⁻¹]` and so holds in the restricted quantum group at every parameter.
-/

namespace QuantumGroup

namespace Sl2RMatrix

open Finset

section Closed

variable {k : Type*} [CommRing k] (v : kˣ) {U : Type*} [AddCommGroup U] [Module k U]

/-- The coefficient `κₜ = v ^ (t (t + 1) / 2) (1 - v⁻²) ^ t` of `Eᵗ ⊗ Fᵗ` in the quasi-R-matrix
of quantum `sl₂`, by the recursion `κ_(t + 1) = κₜ v ^ (t + 1) (1 - v⁻²)`. -/
def quasiCoeff : ℕ → k
  | 0 => 1
  | t + 1 => quasiCoeff t * ((v : k) ^ (t + 1) * (1 - ((v⁻¹ : kˣ) : k) ^ 2))

/-- The closed form `κₜ = v ^ (t (t + 1) / 2) (1 - v⁻²) ^ t`, as in the product formula for the
R-matrix. -/
theorem quasiCoeff_eq (t : ℕ) :
    quasiCoeff v t =
      ((v ^ (t * (t + 1) / 2) : kˣ) : k) * (1 - ((v ^ (-2 : ℤ) : kˣ) : k)) ^ t := by
  have h2 : ((v ^ (-2 : ℤ) : kˣ) : k) = ((v⁻¹ : kˣ) : k) ^ 2 := by
    rw [← Units.val_pow_eq_pow_val, inv_pow, zpow_neg]
    rfl
  induction t with
  | zero => simp [quasiCoeff]
  | succ t ih =>
    have e : (t + 1) * (t + 1 + 1) / 2 = t * (t + 1) / 2 + (t + 1) := by
      rw [show (t + 1) * (t + 1 + 1) = t * (t + 1) + (t + 1) * 2 by ring,
        Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]
    rw [quasiCoeff, ih, e, pow_add v, Units.val_mul, Units.val_pow_eq_pow_val v (t + 1), h2]
    ring

/-- Homomorphisms of rings preserve the coefficients `κₜ`. -/
theorem map_quasiCoeff {S : Type*} [CommRing S] (f : k →+* S) (t : ℕ) :
    f (quasiCoeff v t) = quasiCoeff (Units.map (f : k →* S) v) t := by
  induction t with
  | zero => simp [quasiCoeff]
  | succ t ih =>
    rw [quasiCoeff, quasiCoeff, map_mul, ih, map_mul, map_pow, map_sub, map_one, map_pow,
      ← map_inv]
    rfl

/-- The coefficient `κ_(m - a) v ^ (-a (n - a)) [m choose a] [n choose a] [a]!`. -/
def closedCoeff (m n a : ℕ) : k :=
  quasiCoeff v (m - a) * ((v⁻¹ : kˣ) : k) ^ (a * (n - a)) *
    (qBinomial v m a * qBinomial v n a * qFactorial v a)

/-- One step on sequences: `S ↦ (m ↦ [m] φ_K (S (m - 1)) + φ_E (S m))`. -/
def step (φK φE : U →ₗ[k] U) (S : ℕ → U) (m : ℕ) : U :=
  qInt v (m : ℤ) • φK (S (m - 1)) + φE (S m)

variable (φK φE : U →ₗ[k] U) (M : ℕ → ℕ → ℕ → U)

/-- Absorption: `[m] [m - 1 choose a] = [a + 1] [m choose a + 1]`. -/
theorem qInt_mul_qBinomial_pred (m a : ℕ) :
    qInt v (m : ℤ) * qBinomial v (m - 1) a = qInt v ((a : ℤ) + 1) * qBinomial v m (a + 1) := by
  rcases m with _ | m
  · simp [qInt_zero]
  · have h3 := qInt_mul_qBinomial_succ v m a
    have h4 := qInt_add' v ((m : ℤ) - (a : ℤ)) ((a : ℤ) + 1)
    have e : (m : ℤ) - (a : ℤ) + ((a : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e] at h4
    rw [Nat.add_sub_cancel, qBinomial_succ_succ]
    linear_combination (qBinomial v m a) * h4 - ((v ^ (-((a : ℤ) + 1)) : kˣ) : k) * h3

/-- Pascal's rule with powers of the values of `v` and of `v⁻¹`:
`[n + 1 choose a + 1] = v ^ (a + 1) [n choose a + 1] + v ^ (-(n - a)) [n choose a]` for
`a ≤ n`. -/
theorem qBinomial_succ_succ_pow (n a : ℕ) (ha : a ≤ n) :
    qBinomial v (n + 1) (a + 1) =
      (v : k) ^ (a + 1) * qBinomial v n (a + 1) +
        ((v⁻¹ : kˣ) : k) ^ (n - a) * qBinomial v n a := by
  have e1 : ((v ^ ((a : ℤ) + 1) : kˣ) : k) = (v : k) ^ (a + 1) := by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast]
    push_cast
    rfl
  have e2 : ((v ^ (-((n : ℤ) - (a : ℤ))) : kˣ) : k) = ((v⁻¹ : kˣ) : k) ^ (n - a) := by
    rw [← Units.val_pow_eq_pow_val, inv_pow, ← zpow_natCast, ← zpow_neg, Nat.cast_sub ha]
  rw [qBinomial_succ_succ', e1, e2]

/-- The recursion of the coefficients `c(m, n, a)`: Pascal's rule. -/
theorem closedCoeff_succ_succ (m n a : ℕ) (ha : a < n + 1) :
    closedCoeff v m (n + 1) (a + 1) =
      qInt v (m : ℤ) * (closedCoeff v (m - 1) n a * ((v⁻¹ : kˣ) : k) ^ (2 * (n - a))) +
        closedCoeff v m n (a + 1) := by
  have hp : ((v⁻¹ : kˣ) : k) * (v : k) = 1 := v.inv_mul
  have hm := qInt_mul_qBinomial_pred v m a
  have hs : m - 1 - a = m - (a + 1) := by omega
  unfold closedCoeff
  rw [hs, qFactorial_succ, Nat.add_sub_add_right]
  rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h | rfl
  · obtain ⟨j, rfl⟩ : ∃ j, n = a + 1 + j := ⟨n - (a + 1), by omega⟩
    have e0 : a + 1 + j - a = j + 1 := by omega
    have e0' : a + 1 + j - (a + 1) = j := by omega
    rw [e0, e0', qBinomial_succ_succ_pow v (a + 1 + j) a (by omega), e0]
    have e1 : ((v⁻¹ : kˣ) : k) ^ ((a + 1) * (j + 1)) * (v : k) ^ (a + 1) =
        ((v⁻¹ : kˣ) : k) ^ ((a + 1) * j) := by
      rw [show (a + 1) * (j + 1) = (a + 1) * j + (a + 1) by ring, pow_add, mul_assoc, ← mul_pow,
        hp, one_pow, mul_one]
    have e2 : ((v⁻¹ : kˣ) : k) ^ ((a + 1) * (j + 1)) * ((v⁻¹ : kˣ) : k) ^ (j + 1) =
        ((v⁻¹ : kˣ) : k) ^ (a * (j + 1)) * ((v⁻¹ : kˣ) : k) ^ (2 * (j + 1)) := by
      rw [← pow_add, ← pow_add]
      congr 1
      ring
    linear_combination (quasiCoeff v (m - (a + 1)) * qBinomial v m (a + 1) * qFactorial v a *
        qInt v ((a : ℤ) + 1) * qBinomial v (a + 1 + j) (a + 1)) * e1 +
      (quasiCoeff v (m - (a + 1)) * qFactorial v a * qBinomial v (a + 1 + j) a *
        qBinomial v m (a + 1) * qInt v ((a : ℤ) + 1)) * e2 -
      (quasiCoeff v (m - (a + 1)) * qFactorial v a * qBinomial v (a + 1 + j) a *
        ((v⁻¹ : kˣ) : k) ^ (a * (j + 1)) * ((v⁻¹ : kˣ) : k) ^ (2 * (j + 1))) * hm
  · rw [Nat.sub_self, qBinomial_self, qBinomial_self,
      qBinomial_eq_zero_of_lt v (Nat.lt_succ_self a)]
    simp only [mul_zero, pow_zero, mul_one, zero_mul, add_zero]
    linear_combination -(quasiCoeff v (m - (a + 1)) * qFactorial v a) * hm

/-- The sequence obtained from `m ↦ κₘ M(m, 0, 0)` by `n` steps, when the first map of the step
sends `M(i, a, j)` to `v ^ (-2 j) M(i, a + 1, j)` and the second sends it to `M(i, a, j + 1)`:
its `m`-th term is `∑ₐ c(m, n, a) M(m - a, a, n - a)`. -/
theorem iterate_step_apply
    (hK : ∀ i a j, φK (M i a j) = ((v⁻¹ : kˣ) : k) ^ (2 * j) • M i (a + 1) j)
    (hE : ∀ i a j, φE (M i a j) = M i a (j + 1)) (n m : ℕ) :
    (step v φK φE)^[n] (fun m => quasiCoeff v m • M m 0 0) m =
      ∑ a ∈ range (n + 1), closedCoeff v m n a • M (m - a) a (n - a) := by
  induction n generalizing m with
  | zero => simp [closedCoeff]
  | succ n ih =>
    rw [Function.iterate_succ_apply', step, ih, ih, map_sum, map_sum, smul_sum,
      sum_range_succ' _ (n + 1)]
    have h2 : ∑ a ∈ range (n + 1), φE (closedCoeff v m n a • M (m - a) a (n - a)) =
        ∑ a ∈ range (n + 1), closedCoeff v m n (a + 1) • M (m - (a + 1)) (a + 1) (n - a) +
          closedCoeff v m n 0 • M m 0 (n + 1) := by
      have h3 : ∑ a ∈ range (n + 1), φE (closedCoeff v m n a • M (m - a) a (n - a)) =
          ∑ a ∈ range (n + 1 + 1), closedCoeff v m n a • M (m - a) a (n + 1 - a) := by
        rw [sum_range_succ _ (n + 1)]
        have h0 : closedCoeff v m n (n + 1) = 0 := by
          simp [closedCoeff, qBinomial_eq_zero_of_lt v (Nat.lt_succ_self n)]
        rw [h0, zero_smul, add_zero]
        refine sum_congr rfl fun a ha => ?_
        rw [map_smul, hE, Nat.sub_add_comm (Nat.lt_succ_iff.1 (mem_range.1 ha))]
      rw [h3, sum_range_succ' _ (n + 1)]
      simp only [Nat.sub_zero, Nat.add_sub_add_right]
    rw [h2, ← add_assoc, ← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun a ha => ?_
      rw [map_smul, hK, smul_smul, smul_smul, show m - 1 - a = m - (a + 1) by omega, ← add_smul,
        Nat.add_sub_add_right, closedCoeff_succ_succ v m n a (mem_range.1 ha)]
      congr 1
      ring
    · simp [closedCoeff]

end Closed

section Algebra

variable {k : Type*} [CommRing k] {v : kˣ} {d : k} {B : Type*} [Ring B] [Algebra k B]
  {E F K Kinv : B}

/-- One step on the right with `K` and `E` and one step on the left with `K⁻¹` and `E` give the
same sequence from `m ↦ κₘ F ^ m`: this is the commutator of `E` with a power of `F`. -/
theorem step_mulRight_quasiCoeff (h : Rel v d E F K Kinv)
    (hd : d * ((v : k) - ((v⁻¹ : kˣ) : k)) = 1) :
    step v (LinearMap.mulRight k K) (LinearMap.mulRight k E) (fun m => quasiCoeff v m • F ^ m) =
      step v (LinearMap.mulLeft k Kinv) (LinearMap.mulLeft k E)
        (fun m => quasiCoeff v m • F ^ m) := by
  funext m
  rcases m with _ | j
  · simp [step, qInt_zero, quasiCoeff]
  · have hp : (v : k) * ((v⁻¹ : kˣ) : k) = 1 := v.mul_inv
    have hpj : (v : k) ^ j * ((v⁻¹ : kˣ) : k) ^ j = 1 := by rw [← mul_pow, hp, one_pow]
    have key : E * F ^ (j + 1) = F ^ (j + 1) * E + (d * qInt v ((j : ℤ) + 1)) •
        (F ^ j * ((((v⁻¹ : kˣ) : k) ^ j) • K - ((v : k) ^ j) • Kinv)) := by
      rw [← h.E_mul_F_pow_succ j]
      abel
    simp only [step, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, Nat.add_sub_cancel,
      quasiCoeff, smul_mul_assoc, mul_smul_comm, key, h.Kinv_mul_F_pow, mul_sub, smul_sub,
      smul_add, smul_smul]
    push_cast
    match_scalars
    · linear_combination (-(qInt v ((j : ℤ) + 1) * quasiCoeff v j)) * hd +
        (qInt v ((j : ℤ) + 1) * quasiCoeff v j * d * ((v⁻¹ : kˣ) : k)) * hp -
        (qInt v ((j : ℤ) + 1) * quasiCoeff v j * d * (v : k) * (1 - ((v⁻¹ : kˣ) : k) ^ 2)) * hpj
    · ring
    · linear_combination (qInt v ((j : ℤ) + 1) * quasiCoeff v j * (v : k) ^ (2 * j)) * hd -
        (qInt v ((j : ℤ) + 1) * quasiCoeff v j * (v : k) ^ (2 * j) * d * ((v⁻¹ : kˣ) : k)) * hp

/-- Steps on the left commute with steps on the right. -/
theorem step_mulLeft_step_mulRight (S : ℕ → B) :
    step v (LinearMap.mulLeft k Kinv) (LinearMap.mulLeft k E)
        (step v (LinearMap.mulRight k K) (LinearMap.mulRight k E) S) =
      step v (LinearMap.mulRight k K) (LinearMap.mulRight k E)
        (step v (LinearMap.mulLeft k Kinv) (LinearMap.mulLeft k E) S) := by
  funext m
  simp only [step, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_add, add_mul,
    mul_smul_comm, smul_mul_assoc, smul_add, mul_assoc]
  abel

/-- The sequences obtained from `m ↦ κₘ F ^ m` by `n` steps on the right and by `n` steps on
the left agree. -/
theorem iterate_step_mulRight_quasiCoeff (h : Rel v d E F K Kinv)
    (hd : d * ((v : k) - ((v⁻¹ : kˣ) : k)) = 1) (n : ℕ) :
    (step v (LinearMap.mulRight k K) (LinearMap.mulRight k E))^[n]
        (fun m => quasiCoeff v m • F ^ m) =
      (step v (LinearMap.mulLeft k Kinv) (LinearMap.mulLeft k E))^[n]
        (fun m => quasiCoeff v m • F ^ m) := by
  have key : ∀ n : ℕ, step v (LinearMap.mulLeft k Kinv) (LinearMap.mulLeft k E)
      ((step v (LinearMap.mulRight k K) (LinearMap.mulRight k E))^[n]
        (fun m => quasiCoeff v m • F ^ m)) =
      step v (LinearMap.mulRight k K) (LinearMap.mulRight k E)
        ((step v (LinearMap.mulRight k K) (LinearMap.mulRight k E))^[n]
          (fun m => quasiCoeff v m • F ^ m)) := by
    intro n
    induction n with
    | zero => exact (step_mulRight_quasiCoeff h hd).symm
    | succ n ih => rw [Function.iterate_succ_apply', step_mulLeft_step_mulRight, ih]
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, key]

/-- The relation `Θ Δ(E ^ n) = Δ'(E ^ n) Θ` for the quasi-R-matrix `Θ = ∑ₜ κₜ Eᵗ ⊗ Fᵗ` of quantum
`sl₂`, at the term `E ^ m ⊗ -`:
`∑ₐ c(m, n, a) F ^ (m - a) K ^ a E ^ (n - a) = ∑ₐ c(m, n, a) E ^ (n - a) K ^ (-a) F ^ (m - a)`,
with `c(m, n, a) = κ_(m - a) v ^ (-a (n - a)) [m choose a] [n choose a] [a]!`. -/
theorem sum_closedCoeff_smul_eq (h : Rel v d E F K Kinv)
    (hd : d * ((v : k) - ((v⁻¹ : kˣ) : k)) = 1) (m n : ℕ) :
    ∑ a ∈ range (n + 1), closedCoeff v m n a • (F ^ (m - a) * K ^ a * E ^ (n - a)) =
      ∑ a ∈ range (n + 1), closedCoeff v m n a • (E ^ (n - a) * Kinv ^ a * F ^ (m - a)) := by
  have hp : (v : k) * ((v⁻¹ : kˣ) : k) = 1 := v.mul_inv
  have h1 := iterate_step_apply v (LinearMap.mulRight k K) (LinearMap.mulRight k E)
    (fun i a j => F ^ i * K ^ a * E ^ j) (fun i a j => by
      have e : E ^ j * K = (((v⁻¹ : kˣ) : k) ^ (2 * j)) • (K * E ^ j) := by
        rw [h.K_mul_E_pow, smul_smul, ← mul_pow, mul_comm, hp, one_pow, one_smul]
      rw [LinearMap.mulRight_apply, mul_assoc, e, mul_smul_comm, ← mul_assoc, mul_assoc (F ^ i),
        ← pow_succ])
    (fun i a j => by rw [LinearMap.mulRight_apply, mul_assoc, ← pow_succ]) n m
  have h2 := iterate_step_apply v (LinearMap.mulLeft k Kinv) (LinearMap.mulLeft k E)
    (fun i a j => E ^ j * Kinv ^ a * F ^ i) (fun i a j => by
      rw [LinearMap.mulLeft_apply, ← mul_assoc, ← mul_assoc, h.Kinv_mul_E_pow, smul_mul_assoc,
        smul_mul_assoc, mul_assoc (E ^ j), ← pow_succ'])
    (fun i a j => by rw [LinearMap.mulLeft_apply, ← mul_assoc, ← mul_assoc, ← pow_succ']) n m
  simp only [pow_zero, mul_one, one_mul] at h1 h2
  rw [← h1, ← h2, iterate_step_mulRight_quasiCoeff h hd]

end Algebra

section Divided

variable {k : Type*} [Field k] {v : kˣ} {d : k} {B : Type*} [Ring B] [Algebra k B]
  {E F K Kinv : B}

/-- The relation `Θ Δ(E^(n)) = Δ'(E^(n)) Θ` for the divided power `E^(n)` and the
quasi-R-matrix `Θ = ∑ₜ κₜ Eᵗ ⊗ Fᵗ` of quantum `sl₂`, at the term `E ^ m ⊗ -`, when `[n]!` does
not vanish:
`∑ₐ κ_(m - a) v ^ (-a (n - a)) [m choose a] F ^ (m - a) K ^ a E^(n - a) =
∑ₐ κ_(m - a) v ^ (-a (n - a)) [m choose a] E^(n - a) K ^ (-a) F ^ (m - a)`. -/
theorem sum_quasiCoeff_smul_dividedPower_eq (h : Rel v d E F K Kinv)
    (hd : d * ((v : k) - ((v⁻¹ : kˣ) : k)) = 1) (m n : ℕ) (hn : qFactorial v n ≠ 0) :
    ∑ a ∈ range (n + 1), (quasiCoeff v (m - a) * ((v⁻¹ : kˣ) : k) ^ (a * (n - a)) *
        qBinomial v m a) • (F ^ (m - a) * K ^ a * dividedPowerB v E (n - a)) =
      ∑ a ∈ range (n + 1), (quasiCoeff v (m - a) * ((v⁻¹ : kˣ) : k) ^ (a * (n - a)) *
        qBinomial v m a) • (dividedPowerB v E (n - a) * Kinv ^ a * F ^ (m - a)) := by
  have hc : ∀ a ∈ range (n + 1), quasiCoeff v (m - a) * ((v⁻¹ : kˣ) : k) ^ (a * (n - a)) *
      qBinomial v m a * (qFactorial v (n - a))⁻¹ = (qFactorial v n)⁻¹ * closedCoeff v m n a := by
    intro a ha
    have e := qBinomial_mul_qFactorial v (Nat.lt_succ_iff.1 (mem_range.1 ha))
    have h0 : qFactorial v (n - a) ≠ 0 := by
      rintro h0
      rw [h0, mul_zero, mul_zero] at e
      exact hn e.symm
    rw [closedCoeff]
    field_simp
    linear_combination (-(quasiCoeff v (m - a) * qBinomial v m a)) * e
  have h1 := congrArg (fun x => (qFactorial v n)⁻¹ • x) (sum_closedCoeff_smul_eq h hd m n)
  simp only [smul_sum, smul_smul] at h1
  refine (sum_congr rfl fun a ha => ?_).trans (h1.trans (sum_congr rfl fun a ha => ?_))
  · rw [dividedPower_eq_inv_smul, mul_smul_comm, smul_smul, hc a ha]
  · rw [dividedPower_eq_inv_smul, smul_mul_assoc, smul_mul_assoc, smul_smul, hc a ha]

end Divided

end Sl2RMatrix

end QuantumGroup
