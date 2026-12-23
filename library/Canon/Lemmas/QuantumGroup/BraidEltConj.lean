/-
Lusztig's braid element of a module over quantum sl₂ and the elements of a Serre pair.
-/
import Canon.Lemmas.QuantumGroup.BraidEltInverse
import Canon.QuantumGroup.Basic

/-!
# Lusztig's braid element and Serre pairs

Let `V` be a module over quantum `sl₂` with finitely many weights, at a parameter `v` which is
not a root of unity (`QuantumGroup.IsSl2WeightModule`), and let `T` be Lusztig's braid element
`QuantumGroup.braidElt v E^(•) F^(•) P` of `V` (his `T''_{i,1}`).  This file proves the
commutation rules of `T` with the operators that a quantum group of higher rank provides
(Lusztig, Introduction to Quantum Groups, 37.1.2 and 37.2.3, and Chapter 5 for `sl₂`):

* `IsSl2WeightModule.braidElt_mul_E`, `braidElt_mul_F`, `braidElt_mul_K`: `T E = -F K T`,
  `T F = -K⁻¹ E T`, `T K = K⁻¹ T`;
* `IsSl2WeightModule.braidElt_mul_of_commute_F`: if `X` commutes with `F`, has weight `-r` and
  satisfies the Serre relation of degree `r + 1` with `E`, then
  `T X = (∑_{s ≤ r} (-1)^s v^(-s) E^(r-s) X E^(s)) T`;
* `IsSl2WeightModule.braidElt_mul_of_commute_E`: the mirror statement,
  `T X = (∑_{s ≤ r} (-1)^s v^s F^(s) X F^(r-s)) T`;
* `IsSl2WeightModule.braidElt_mul_of_torus`: `T G = G D T` for a torus element `G`, where `D`
  acts on the vectors of weight `n` as the power `K^(-m)` fixed by `G E = v^m E G`.

The proofs reduce, through the decomposition of `V` into strings of primitive vectors, to an
identity of Gaussian binomial coefficients (`sum_qBinomial_mul_qBinomial_sub`); the two braid
elements `T''` and `T'` are compared in `IsSl2WeightModule.braidElt_mul_proj`.
-/

namespace QuantumGroup

section QIdentity

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- The alternating sum `∑_{j ≤ t} (-1)^j v^(-j) [t choose j] [M - j choose t] = v^(t (M - t))`
of Gaussian binomial coefficients, for `t ≤ M`. -/
theorem sum_qBinomial_mul_qBinomial_sub : ∀ t M : ℕ, t ≤ M →
    ∑ j ∈ Finset.range (t + 1), (-1 : R) ^ j * ((v ^ (-(j : ℤ)) : Rˣ) : R) *
        qBinomial v t j * qBinomial v (M - j) t =
      ((v ^ ((t : ℤ) * ((M : ℤ) - t)) : Rˣ) : R)
  | 0, M, _ => by simp
  | t + 1, 0, h => absurd h (by omega)
  | t + 1, M + 1, h => by
    have hM : t ≤ M := by omega
    have ih := sum_qBinomial_mul_qBinomial_sub t M hM
    have key : ∑ j ∈ Finset.range (t + 1 + 1), (-1 : R) ^ j * ((v ^ (-(j : ℤ)) : Rˣ) : R) *
        qBinomial v (t + 1) j * qBinomial v (M + 1 - j) (t + 1) =
        ∑ j ∈ Finset.range (t + 1), ((v ^ ((M : ℤ) - t) : Rˣ) : R) *
          ((-1 : R) ^ j * ((v ^ (-(j : ℤ)) : Rˣ) : R) * qBinomial v t j *
            qBinomial v (M - j) t) := by
      rw [Finset.sum_range_succ']
      have h1 : ∀ j ∈ Finset.range (t + 1),
          (-1 : R) ^ (j + 1) * ((v ^ (-((j + 1 : ℕ) : ℤ)) : Rˣ) : R) *
            qBinomial v (t + 1) (j + 1) * qBinomial v (M + 1 - (j + 1)) (t + 1) =
          (-1 : R) ^ (j + 1) * qBinomial v t (j + 1) * qBinomial v (M + 1 - (j + 1)) (t + 1) +
            (-1 : R) ^ (j + 1) * ((v ^ (-((t : ℤ) + 1)) : Rˣ) : R) * qBinomial v t j *
              qBinomial v (M - j) (t + 1) := by
        intro j _
        have e1 : ((v ^ (-((j + 1 : ℕ) : ℤ)) : Rˣ) : R) * ((v ^ ((j : ℤ) + 1) : Rˣ) : R) = 1 := by
          rw [← Units.val_mul, ← zpow_add]
          simp
        have e2 : ((v ^ (-((j + 1 : ℕ) : ℤ)) : Rˣ) : R) *
            ((v ^ (-((t : ℤ) - (j : ℤ))) : Rˣ) : R) = ((v ^ (-((t : ℤ) + 1)) : Rˣ) : R) := by
          rw [← Units.val_mul, ← zpow_add]
          congr 2
          push_cast
          ring
        rw [qBinomial_succ_succ', Nat.add_sub_add_right]
        linear_combination ((-1 : R) ^ (j + 1) * qBinomial v t (j + 1) *
          qBinomial v (M - j) (t + 1)) * e1 +
          ((-1 : R) ^ (j + 1) * qBinomial v t j * qBinomial v (M - j) (t + 1)) * e2
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
      have h2 : ∑ j ∈ Finset.range (t + 1), (-1 : R) ^ (j + 1) * qBinomial v t (j + 1) *
            qBinomial v (M + 1 - (j + 1)) (t + 1) +
          (-1 : R) ^ 0 * ((v ^ (-((0 : ℕ) : ℤ)) : Rˣ) : R) * qBinomial v (t + 1) 0 *
            qBinomial v (M + 1 - 0) (t + 1) =
          ∑ j ∈ Finset.range (t + 1), (-1 : R) ^ j * qBinomial v t j *
            qBinomial v (M + 1 - j) (t + 1) := by
        have h3 := Finset.sum_range_succ' (fun j => (-1 : R) ^ j * qBinomial v t j *
            qBinomial v (M + 1 - j) (t + 1)) (t + 1)
        have h4 := Finset.sum_range_succ (fun j => (-1 : R) ^ j * qBinomial v t j *
            qBinomial v (M + 1 - j) (t + 1)) (t + 1)
        rw [qBinomial_eq_zero_of_lt v (Nat.lt_succ_self t)] at h4
        simp only [mul_zero, zero_mul, add_zero] at h4
        rw [← h4, h3]
        simp
      rw [add_right_comm, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hjM : M + 1 - j = (M - j) + 1 := by omega
      have e3 : ((v ^ ((M : ℤ) - t) : Rˣ) : R) * ((v ^ (-(j : ℤ)) : Rˣ) : R) =
          ((v ^ (((M - j : ℕ) : ℤ) - t) : Rˣ) : R) := by
        rw [← Units.val_mul, ← zpow_add]
        congr 2
        rw [Nat.cast_sub (by omega)]
        ring
      rw [hjM, qBinomial_succ_succ]
      linear_combination (-(-1 : R) ^ j * qBinomial v t j * qBinomial v (M - j) t) * e3
    rw [key, ← Finset.mul_sum, ih, ← Units.val_mul, ← zpow_add]
    congr 2
    push_cast
    ring

end QIdentity

section Algebra

variable {k : Type*} [Field k] {U : Type*} [Ring U] [Algebra k U] {v : kˣ}

/-- If `a x = y a` then `a x^(n) = y^(n) a` for the divided powers. -/
theorem mul_dividedPower_of_mul_eq_mul {a x y : U} (h : a * x = y * a) (n : ℕ) :
    a * dividedPowerB v x n = dividedPowerB v y n * a := by
  have h1 : SemiconjBy a (x ^ n) (y ^ n) := SemiconjBy.pow_right h n
  rw [dividedPowerB, dividedPowerB, mul_smul_comm, smul_mul_assoc, h1.eq]

/-- **The top of a string is a highest weight vector.**  If the divided-power Serre relation
`∑_{s ≤ r + 1} (-1)^s E^(r+1-s) X E^(s) = 0` holds, then the element
`X' = ∑_{s ≤ r} (-1)^s v^(-s) E^(r-s) X E^(s)` satisfies `E X' = v^r X' E`. -/
theorem mul_sum_dividedPower_mul_dividedPower (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) {E X : U}
    (r : ℕ)
    (hS : ∑ s ∈ Finset.range (r + 2),
      (-1 : k) ^ s • (dividedPowerB v E (r + 1 - s) * X * dividedPowerB v E s) = 0) :
    E * ∑ s ∈ Finset.range (r + 1), ((-1 : k) ^ s * (v : k) ^ (-(s : ℤ))) •
        (dividedPowerB v E (r - s) * X * dividedPowerB v E s) =
      (v : k) ^ (r : ℤ) • ((∑ s ∈ Finset.range (r + 1), ((-1 : k) ^ s * (v : k) ^ (-(s : ℤ))) •
        (dividedPowerB v E (r - s) * X * dividedPowerB v E s)) * E) := by
  have hv0 : (v : k) ≠ 0 := v.ne_zero
  set Y : ℕ → U := fun s => dividedPowerB v E (r + 1 - s) * X * dividedPowerB v E s with hY
  set g : ℕ → k := fun s => (-1 : k) ^ s * (v : k) ^ (-(s : ℤ)) * qInt v ((r : ℤ) + 1 - s)
    with hg
  set d : ℕ → k := fun s => (-1 : k) ^ s * (v : k) ^ ((r : ℤ) + 1 - s) * qInt v (s : ℤ) with hd
  -- the left side
  have hL : E * ∑ s ∈ Finset.range (r + 1), ((-1 : k) ^ s * (v : k) ^ (-(s : ℤ))) •
        (dividedPowerB v E (r - s) * X * dividedPowerB v E s) =
      ∑ s ∈ Finset.range (r + 2), g s • Y s := by
    rw [Finset.sum_range_succ _ (r + 1)]
    have h0 : g (r + 1) = 0 := by
      simp only [hg]
      have : ((r : ℤ) + 1 - ((r + 1 : ℕ) : ℤ)) = 0 := by push_cast; ring
      rw [this, qInt_zero, mul_zero]
    rw [h0, zero_smul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have e1 : r - s + 1 = r + 1 - s := by omega
    have e2 : (((r - s : ℕ) : ℤ) + 1) = (r : ℤ) + 1 - s := by
      rw [Nat.cast_sub hsr]
      ring
    rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, KBinomial.mul_dividedPower hv, e1, e2,
      smul_mul_assoc, smul_mul_assoc, smul_smul]
  -- the right side
  have hR : (v : k) ^ (r : ℤ) • ((∑ s ∈ Finset.range (r + 1),
        ((-1 : k) ^ s * (v : k) ^ (-(s : ℤ))) •
          (dividedPowerB v E (r - s) * X * dividedPowerB v E s)) * E) =
      -∑ s ∈ Finset.range (r + 2), d s • Y s := by
    rw [Finset.sum_range_succ' _ (r + 1)]
    have h0 : d 0 = 0 := by
      simp only [hd]
      rw [Nat.cast_zero, qInt_zero, mul_zero]
    rw [h0, zero_smul, add_zero, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have e1 : r + 1 - (s + 1) = r - s := by omega
    have e3 : (v : k) ^ (r : ℤ) * (v : k) ^ (-(s : ℤ)) =
        (v : k) ^ ((r : ℤ) + 1 - ((s + 1 : ℕ) : ℤ)) := by
      rw [← zpow_add₀ hv0]
      congr 1
      push_cast
      ring
    simp only [hY, hd]
    rw [smul_mul_assoc, mul_assoc, KBinomial.dividedPower_mul hv, mul_smul_comm, smul_smul,
      smul_smul, e1, ← neg_smul, ← mul_assoc]
    congr 1
    rw [pow_succ, ← e3]
    push_cast
    ring
  -- the Serre relation
  have hgd : ∑ s ∈ Finset.range (r + 2), g s • Y s + ∑ s ∈ Finset.range (r + 2), d s • Y s = 0 := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ s ∈ Finset.range (r + 2), g s • Y s + d s • Y s =
        qInt v ((r : ℤ) + 1) • ((-1 : k) ^ s • Y s) := by
      intro s _
      have h2 := qInt_add' v ((r : ℤ) + 1 - s) (s : ℤ)
      rw [sub_add_cancel] at h2
      rw [← add_smul, smul_smul]
      congr 1
      simp only [hg, hd]
      rw [h2, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val]
      ring
    rw [Finset.sum_congr rfl h1, ← Finset.smul_sum, hS, smul_zero]
  rw [hL, hR]
  exact eq_neg_of_add_eq_zero_left hgd

/-- The element `X' = ∑_{s ≤ r} (-1)^s v^(-s) E^(r-s) X E^(s)` has weight `r` when `X` has
weight `-r`: if `K E = v² E K` and `K X = v^(-r) X K` then `K X' = v^r X' K`. -/
theorem mul_sum_dividedPower_mul_dividedPower_of_weight {K E X : U} (r : ℕ)
    (hKE : K * E = (v : k) ^ (2 : ℤ) • (E * K))
    (hKX : K * X = (v : k) ^ (-(r : ℤ)) • (X * K)) :
    K * ∑ s ∈ Finset.range (r + 1), ((-1 : k) ^ s * (v : k) ^ (-(s : ℤ))) •
        (dividedPowerB v E (r - s) * X * dividedPowerB v E s) =
      (v : k) ^ (r : ℤ) • ((∑ s ∈ Finset.range (r + 1), ((-1 : k) ^ s * (v : k) ^ (-(s : ℤ))) •
        (dividedPowerB v E (r - s) * X * dividedPowerB v E s)) * K) := by
  have hv0 : (v : k) ≠ 0 := v.ne_zero
  rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have e : ((v : k) ^ (2 : ℤ)) ^ (r - s) * ((v : k) ^ (-(r : ℤ)) * ((v : k) ^ (2 : ℤ)) ^ s) =
      (v : k) ^ (r : ℤ) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hv0,
      ← zpow_add₀ hv0]
    congr 1
    rw [Nat.cast_sub hsr]
    ring
  have hA : ∀ y, K * (dividedPowerB v E (r - s) * y) =
      ((v : k) ^ (2 : ℤ)) ^ (r - s) • (dividedPowerB v E (r - s) * (K * y)) := by
    intro y
    rw [← mul_assoc, mul_dividedPower_of_mul_eq_smul v E hKE, smul_mul_assoc, mul_assoc]
  have hX : ∀ y, K * (X * y) = (v : k) ^ (-(r : ℤ)) • (X * (K * y)) := by
    intro y
    rw [← mul_assoc, hKX, smul_mul_assoc, mul_assoc]
  rw [mul_smul_comm, mul_assoc (dividedPowerB v E (r - s)) X, hA, hX,
    mul_dividedPower_of_mul_eq_smul v E hKE]
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
  congr 1
  rw [← e]
  ring

/-- The quantum Serre element in divided powers:
`∑_l (-1)^l [n choose l] x^(n-l) y x^l = [n]! ∑_l (-1)^l x^(n-l) y x^(l)` with divided powers on
the right. -/
theorem qSerre_eq_qFactorial_smul (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (n : ℕ) (x y : U) :
    qSerre k v n x y = qFactorial v n • ∑ l ∈ Finset.range (n + 1),
      (-1 : k) ^ l • (dividedPowerB v x (n - l) * y * dividedPowerB v x l) := by
  rw [qSerre, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [← qFactorial_smul_dividedPower v x (KBinomial.qFactorial_ne_zero hv (n - l)),
    ← qFactorial_smul_dividedPower v x (KBinomial.qFactorial_ne_zero hv l), smul_mul_assoc,
    smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, smul_smul,
    ← qBinomial_mul_qFactorial v hln]
  congr 1
  ring

/-- The quantum Serre relation in divided powers: if the quantum Serre element of `x`, `y` of
degree `n` vanishes then `∑_l (-1)^l x^(n-l) y x^(l) = 0`. -/
theorem sum_dividedPower_mul_dividedPower_eq_zero (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) {n : ℕ}
    {x y : U} (h : qSerre k v n x y = 0) :
    ∑ l ∈ Finset.range (n + 1),
      (-1 : k) ^ l • (dividedPowerB v x (n - l) * y * dividedPowerB v x l) = 0 := by
  rw [qSerre_eq_qFactorial_smul hv] at h
  exact (smul_eq_zero.mp h).resolve_left (KBinomial.qFactorial_ne_zero hv n)

end Algebra

section Sl2

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- A module over quantum `sl₂` with finitely many weights: operators `E`, `F`, `K`, `K'` with
the relations of quantum `sl₂` at a parameter `v` which is not a root of unity, and weight
projections `P n`, `n : ℤ`: orthogonal idempotents with sum `1`, finitely many of them non-zero,
such that `K` acts on the image of `P n` by `v ^ n`. -/
structure IsSl2WeightModule (v : kˣ) (E F K K' : Module.End k V) (P : ℤ → Module.End k V) :
    Prop where
  not_root : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1
  K_mul_K' : K * K' = 1
  K'_mul_K : K' * K = 1
  K_mul_E : K * E = (v : k) ^ (2 : ℤ) • (E * K)
  K_mul_F : K * F = (v : k) ^ (-2 : ℤ) • (F * K)
  E_mul_F : E * F - F * E = ((v : k) - (v : k)⁻¹)⁻¹ • (K - K')
  proj_mul : ∀ m n, P m * P n = if m = n then P n else 0
  proj_finite : {n | P n ≠ 0}.Finite
  proj_sum : ∑ᶠ n, P n = 1
  K_mul_proj : ∀ n, K * P n = (v : k) ^ n • P n

namespace IsSl2WeightModule

variable {v : kˣ} {E F K K' : Module.End k V} {P : ℤ → Module.End k V}

/-- Exchanging `E` with `F` and `K` with `K'`, and negating the weights, gives again a module
over quantum `sl₂` with finitely many weights, at the same parameter. -/
theorem swap (h : IsSl2WeightModule v E F K K' P) :
    IsSl2WeightModule v F E K' K fun n => P (-n) where
  not_root := h.not_root
  K_mul_K' := h.K'_mul_K
  K'_mul_K := h.K_mul_K'
  K_mul_E := KBinomial.K'_mul_F h.K_mul_K' h.K'_mul_K h.K_mul_F
  K_mul_F := KBinomial.K'_mul_E h.K_mul_K' h.K'_mul_K h.K_mul_E
  E_mul_F := by rw [← neg_sub, h.E_mul_F, ← smul_neg, neg_sub]
  proj_mul m n := by
    rw [h.proj_mul]
    exact if_congr neg_inj rfl rfl
  proj_finite := by
    refine (h.proj_finite.image Neg.neg).subset fun n hn => ⟨-n, hn, neg_neg n⟩
  proj_sum := by
    rw [← h.proj_sum]
    exact finsum_comp_equiv (Equiv.neg ℤ) (f := P)
  K_mul_proj n := by
    have h1 : K' * (K * P (-n)) = (v : k) ^ (-n) • (K' * P (-n)) := by
      rw [h.K_mul_proj, mul_smul_comm]
    rw [← mul_assoc, h.K'_mul_K, one_mul] at h1
    conv_rhs => rw [h1]
    rw [smul_smul, ← zpow_add₀ v.ne_zero, add_neg_cancel, zpow_zero, one_smul]

/-- In a module over quantum `sl₂` with finitely many weights the divided powers of `E` and of
`F` vanish from some exponent on. -/
theorem exists_dividedPower_eq_zero (h : IsSl2WeightModule v E F K K' P) :
    ∃ M : ℕ, (∀ a, M ≤ a → dividedPowerB v E a = 0) ∧ ∀ a, M ≤ a → dividedPowerB v F a = 0 := by
  obtain ⟨ME, hME⟩ := exists_pow_eq_zero_of_mul_eq_smul_mul h.not_root h.proj_mul h.proj_finite
    h.proj_sum h.K_mul_proj (d := 2) (by norm_num) h.K_mul_E
  obtain ⟨MF, hMF⟩ := exists_pow_eq_zero_of_mul_eq_smul_mul h.not_root h.proj_mul h.proj_finite
    h.proj_sum h.K_mul_proj (d := -2) (by norm_num) h.K_mul_F
  exact ⟨max ME MF,
    fun a ha => dividedPower_eq_zero_of_pow_eq_zero hME (le_trans (le_max_left _ _) ha),
    fun a ha => dividedPower_eq_zero_of_pow_eq_zero hMF (le_trans (le_max_right _ _) ha)⟩

/-- A vector of weight `n` is fixed by `P n` and killed by the other weight projections. -/
theorem proj_apply (h : IsSl2WeightModule v E F K K' P) {z : V} {n : ℤ}
    (hz : K z = (v : k) ^ n • z) (m : ℤ) : P m z = if m = n then z else 0 :=
  proj_apply_of_weight h.not_root h.proj_mul h.proj_finite h.proj_sum h.K_mul_proj hz m

/-- The image of the weight projection `P n` consists of vectors of weight `n`. -/
theorem K_proj_apply (h : IsSl2WeightModule v E F K K' P) (n : ℤ) (x : V) :
    K (P n x) = (v : k) ^ n • P n x := by
  have h2 := congrArg (fun T : Module.End k V => T x) (h.K_mul_proj n)
  simpa only [Module.End.mul_apply, LinearMap.smul_apply] using h2

/-- Two operators on a module over quantum `sl₂` with finitely many weights are equal if they
agree on the vectors of all weights. -/
theorem ext_weight (h : IsSl2WeightModule v E F K K' P) {A B : Module.End k V}
    (hAB : ∀ (n : ℤ) (z : V), K z = (v : k) ^ n • z → A z = B z) : A = B := by
  refine LinearMap.ext fun x => ?_
  rw [← sum_proj_apply h.proj_finite h.proj_sum x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun n _ => hAB n _ (h.K_proj_apply n x)

/-- Two operators on a module over quantum `sl₂` with finitely many weights are equal if they
agree on the strings `F^(j) η`, `j ≤ N`, of the primitive vectors `η` of weights `N ≥ 0`. -/
theorem ext_string (h : IsSl2WeightModule v E F K K' P) {A B : Module.End k V}
    (hAB : ∀ (N : ℕ) (η : V), K η = (v : k) ^ (N : ℤ) • η → E η = 0 → ∀ j, j ≤ N →
      A (dividedPowerB v F j η) = B (dividedPowerB v F j η)) : A = B := by
  obtain ⟨M, -, hFM⟩ := h.exists_dividedPower_eq_zero
  refine LinearMap.ext fun x => ?_
  have hx : x ∈ Submodule.span k {x : V | ∃ (n : ℤ) (η : V) (j : ℕ),
      K η = (v : k) ^ n • η ∧ E η = 0 ∧ x = dividedPowerB v F j η} := by
    rw [span_dividedPower_apply_primitive_eq_top h.not_root h.K_mul_K' h.K'_mul_K h.K_mul_E
      h.K_mul_F h.E_mul_F h.proj_mul h.proj_finite h.proj_sum h.K_mul_proj]
    exact Submodule.mem_top
  refine Submodule.span_induction (p := fun x _ => A x = B x) ?_ ?_ ?_ ?_ hx
  · rintro x ⟨n, η, j, hη, hE, rfl⟩
    by_cases h0 : η = 0
    · rw [h0, map_zero, map_zero, map_zero]
    obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le
      (weight_nonneg_of_primitive h.not_root h.K_mul_K' h.K'_mul_K h.K_mul_E h.K_mul_F h.E_mul_F
        hη hE (m := M) (by rw [hFM _ le_rfl, LinearMap.zero_apply]) h0)
    rcases le_or_gt j N with hj | hj
    · exact hAB N η hη hE j hj
    · rw [dividedPower_apply_primitive_eq_zero h.not_root h.K_mul_K' h.K'_mul_K h.K_mul_E
        h.K_mul_F h.E_mul_F hη hE (hFM _ le_rfl) hj, map_zero, map_zero]
  · rw [map_zero, map_zero]
  · intro x y _ _ hx hy
    rw [map_add, map_add, hx, hy]
  · intro c x _ hx
    rw [map_smul, map_smul, hx]

/-- The string of a primitive vector `η` of weight `N ≥ 0` stops after `N` steps. -/
theorem dividedPower_apply_eq_zero (h : IsSl2WeightModule v E F K K' P) {η : V} {N : ℕ}
    (hη : K η = (v : k) ^ (N : ℤ) • η) (hE : E η = 0) {j : ℕ} (hj : N < j) :
    dividedPowerB v F j η = 0 := by
  obtain ⟨M, -, hFM⟩ := h.exists_dividedPower_eq_zero
  exact dividedPower_apply_primitive_eq_zero h.not_root h.K_mul_K' h.K'_mul_K h.K_mul_E
    h.K_mul_F h.E_mul_F hη hE (hFM _ le_rfl) hj

/-- **The braid element on a string.**  For a primitive vector `η` of weight `N ≥ 0` and
`j ≤ N`, Lusztig's braid element sends `F^(j) η` to
`(-1)^(N + j) v^(N - 2 j + j (N - j + 1)) F^(N-j) η`. -/
theorem braidElt_apply_string (h : IsSl2WeightModule v E F K K' P) {η : V} {N : ℕ}
    (hη : K η = (v : k) ^ (N : ℤ) • η) (hE : E η = 0) {j : ℕ} (hj : j ≤ N) :
    braidElt v (dividedPowerB v E) (dividedPowerB v F) P (dividedPowerB v F j η) =
      ((-1 : k) ^ (N + j) * (v : k) ^ ((N : ℤ) - 2 * j + j * ((N : ℤ) - j + 1))) •
        dividedPowerB v F (N - j) η := by
  obtain ⟨M, hEM, hFM⟩ := h.exists_dividedPower_eq_zero
  have hP : ∀ (j : ℕ) (m : ℤ), P m (dividedPowerB v F j η) =
      if m = (N : ℤ) - 2 * j then dividedPowerB v F j η else 0 := by
    intro j m
    rw [h.proj_apply (apply_dividedPower_apply_of_mul_eq_smul_mul h.K_mul_F hη j) m]
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl <;> omega
  rw [braidElt_apply_dividedPower_apply_primitive h.not_root h.K_mul_K' h.K'_mul_K h.K_mul_E
    h.K_mul_F h.E_mul_F (u := v) (fun _ _ => rfl) hEM hFM hη hE hP hj,
    Units.val_zpow_eq_zpow_val]

/-- The scalars of the braid element on consecutive vectors of a string:
`c(N, j) = -v^(2j + 2 - N) c(N, j + 1)` for `c(N, j) = (-1)^(N + j) v^(N - 2j + j (N - j + 1))`. -/
theorem stringCoeff_succ (v : kˣ) (N j : ℕ) :
    (-1 : k) ^ (N + j) * (v : k) ^ ((N : ℤ) - 2 * j + j * ((N : ℤ) - j + 1)) =
      -((v : k) ^ (2 * (j : ℤ) + 2 - N) * ((-1 : k) ^ (N + (j + 1)) *
        (v : k) ^ ((N : ℤ) - 2 * (j + 1 : ℕ) + (j + 1 : ℕ) * ((N : ℤ) - (j + 1 : ℕ) + 1)))) := by
  have hv0 : (v : k) ≠ 0 := v.ne_zero
  have e : (v : k) ^ (2 * (j : ℤ) + 2 - N) *
      (v : k) ^ ((N : ℤ) - 2 * (j + 1 : ℕ) + (j + 1 : ℕ) * ((N : ℤ) - (j + 1 : ℕ) + 1)) =
      (v : k) ^ ((N : ℤ) - 2 * j + j * ((N : ℤ) - j + 1)) := by
    rw [← zpow_add₀ hv0]
    congr 1
    push_cast
    ring
  rw [← add_assoc, pow_succ, ← e]
  ring

/-- **The braid element and `E`**: `T E = -F K T` on a module over quantum `sl₂` with finitely
many weights. -/
theorem braidElt_mul_E (h : IsSl2WeightModule v E F K K' P) :
    braidElt v (dividedPowerB v E) (dividedPowerB v F) P * E =
      -(F * K * braidElt v (dividedPowerB v E) (dividedPowerB v F) P) := by
  refine h.ext_string fun N η hη hE j hj => ?_
  have hstr := fun i (hi : i ≤ N) => h.braidElt_apply_string hη hE hi
  rw [Module.End.mul_apply, LinearMap.neg_apply, Module.End.mul_apply, Module.End.mul_apply,
    hstr j hj, map_smul, map_smul,
    apply_dividedPower_apply_of_mul_eq_smul_mul h.K_mul_F hη (N - j), map_smul,
    ← Module.End.mul_apply F, KBinomial.mul_dividedPower h.not_root, LinearMap.smul_apply]
  rcases j with _ | j
  · rw [dividedPower_zero, Module.End.one_apply, hE, map_zero, Nat.sub_zero,
      h.dividedPower_apply_eq_zero hη hE (Nat.lt_succ_self N), smul_zero, smul_zero, smul_zero,
      neg_zero]
  · have hj' : j ≤ N := by omega
    have e1 : N - (j + 1) + 1 = N - j := by omega
    have e2 : (((N - (j + 1) : ℕ) : ℤ) + 1) = (N : ℤ) - j := by
      rw [Nat.cast_sub hj]
      push_cast
      ring
    rw [apply_dividedPower_succ_apply_of_primitive h.not_root h.K_mul_K' h.K'_mul_K h.K_mul_E
      h.K_mul_F h.E_mul_F hη hE, map_smul, hstr j hj', e1, e2, smul_smul, smul_smul, smul_smul,
      ← neg_smul]
    congr 1
    have e3 : (v : k) ^ ((N : ℤ) + ((N - (j + 1) : ℕ) : ℤ) * (-2)) =
        (v : k) ^ (2 * (j : ℤ) + 2 - N) := by
      congr 1
      rw [Nat.cast_sub hj]
      push_cast
      ring
    rw [e3, stringCoeff_succ v N j]
    ring

/-- **The braid element and `F`**: `T F = -K⁻¹ E T` on a module over quantum `sl₂` with
finitely many weights. -/
theorem braidElt_mul_F (h : IsSl2WeightModule v E F K K' P) :
    braidElt v (dividedPowerB v E) (dividedPowerB v F) P * F =
      -(K' * E * braidElt v (dividedPowerB v E) (dividedPowerB v F) P) := by
  refine h.ext_string fun N η hη hE j hj => ?_
  have hstr := fun i (hi : i ≤ N) => h.braidElt_apply_string hη hE hi
  rw [Module.End.mul_apply, LinearMap.neg_apply, Module.End.mul_apply, Module.End.mul_apply,
    hstr j hj, map_smul, map_smul, ← Module.End.mul_apply F,
    KBinomial.mul_dividedPower h.not_root, LinearMap.smul_apply, map_smul]
  rcases Nat.eq_or_lt_of_le hj with rfl | hlt
  · rw [Nat.sub_self, dividedPower_zero, Module.End.one_apply, hE, map_zero, smul_zero,
      neg_zero, h.dividedPower_apply_eq_zero hη hE (Nat.lt_succ_self j), map_zero, smul_zero]
  · obtain ⟨m, hm⟩ : ∃ m, N - j = m + 1 := ⟨N - j - 1, by omega⟩
    have hm' : N - (j + 1) = m := by omega
    have hw : K (dividedPowerB v F m η) = (v : k) ^ ((N : ℤ) + (m : ℤ) * (-2)) •
        dividedPowerB v F m η := apply_dividedPower_apply_of_mul_eq_smul_mul h.K_mul_F hη m
    rw [hstr (j + 1) hlt, hm, hm',
      apply_dividedPower_succ_apply_of_primitive h.not_root h.K_mul_K' h.K'_mul_K h.K_mul_E
        h.K_mul_F h.E_mul_F hη hE, map_smul, inv_apply_of_apply_eq_zpow_smul h.K'_mul_K hw,
      smul_smul, smul_smul, smul_smul, ← neg_smul]
    congr 1
    have e1 : qInt v ((N : ℤ) - m) = qInt v ((j : ℤ) + 1) := by
      congr 1
      omega
    have e2 : (v : k) ^ (-((N : ℤ) + (m : ℤ) * (-2))) * (v : k) ^ (2 * (j : ℤ) + 2 - N) = 1 := by
      rw [← zpow_add₀ v.ne_zero]
      have : -((N : ℤ) + (m : ℤ) * (-2)) + (2 * (j : ℤ) + 2 - N) = 0 := by omega
      rw [this, zpow_zero]
    rw [e1, stringCoeff_succ v N j]
    linear_combination (-(qInt v ((j : ℤ) + 1)) * ((-1 : k) ^ (N + (j + 1)) *
      (v : k) ^ ((N : ℤ) - 2 * (j + 1 : ℕ) + (j + 1 : ℕ) * ((N : ℤ) - (j + 1 : ℕ) + 1)))) * e2

/-- **The braid element and `K`**: `T K = K⁻¹ T` on a module over quantum `sl₂` with finitely
many weights. -/
theorem braidElt_mul_K (h : IsSl2WeightModule v E F K K' P) :
    braidElt v (dividedPowerB v E) (dividedPowerB v F) P * K =
      K' * braidElt v (dividedPowerB v E) (dividedPowerB v F) P := by
  refine h.ext_string fun N η hη hE j hj => ?_
  have hw := fun i => apply_dividedPower_apply_of_mul_eq_smul_mul h.K_mul_F hη i
  rw [Module.End.mul_apply, Module.End.mul_apply, hw j, map_smul, h.braidElt_apply_string hη hE hj,
    map_smul, inv_apply_of_apply_eq_zpow_smul h.K'_mul_K (hw (N - j)), smul_comm]
  congr 3
  omega

/-- **The two braid elements** (Lusztig's `T''` and `T'`): on the vectors of weight `n` the
braid element `T = ∑ ± E^(a) F^(b) E^(c)` is `(-1)^n v^n` times the braid element
`∑ ± F^(a) E^(b) F^(c)` of the exchanged data. -/
theorem braidElt_mul_proj (h : IsSl2WeightModule v E F K K' P) (n : ℤ) :
    braidElt v (dividedPowerB v E) (dividedPowerB v F) P * P n =
      ((-1 : k) ^ n * (v : k) ^ n) •
        (braidElt v (dividedPowerB v F) (dividedPowerB v E) (fun m => P (-m)) * P n) := by
  refine h.ext_string fun N η hη hE j hj => ?_
  have hw := fun i => apply_dividedPower_apply_of_mul_eq_smul_mul h.K_mul_F hη i
  rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply, h.proj_apply (hw j) n]
  by_cases hn : n = (N : ℤ) + (j : ℤ) * (-2)
  · rw [if_pos hn, h.braidElt_apply_string hη hE hj]
    -- the lowest vector of the string is primitive for the exchanged operators
    have hξK' : K' (dividedPowerB v F N η) = (v : k) ^ (N : ℤ) • dividedPowerB v F N η := by
      rw [inv_apply_of_apply_eq_zpow_smul h.K'_mul_K (hw N)]
      congr 2
      ring
    have hξF : F (dividedPowerB v F N η) = 0 := by
      rw [← Module.End.mul_apply, KBinomial.mul_dividedPower h.not_root, LinearMap.smul_apply,
        h.dividedPower_apply_eq_zero hη hE (Nat.lt_succ_self N), smul_zero]
    have hstr : ∀ i : ℕ, i ≤ N →
        dividedPowerB v E i (dividedPowerB v F N η) = dividedPowerB v F (N - i) η := by
      intro i hi
      rw [dividedPower_apply_dividedPower_apply_of_primitive_nat h.not_root h.K_mul_K' h.K'_mul_K
        h.K_mul_E h.K_mul_F h.E_mul_F hη hE hi (Nat.le_add_right N i), Nat.add_sub_cancel_left,
        qBinomial_self, one_smul]
    have h2 := h.swap.braidElt_apply_string hξK' hξF (Nat.sub_le N j)
    rw [hstr (N - j) (Nat.sub_le N j), hstr _ (Nat.sub_le N (N - j)), Nat.sub_sub_self hj] at h2
    rw [h2, smul_smul]
    congr 1
    have hv0 : (v : k) ≠ 0 := v.ne_zero
    have e1 : (-1 : k) ^ n = (-1) ^ N := by
      have h3 : (-1 : k) ^ n * (-1 : k) ^ ((2 : ℤ) * j) = (-1) ^ (N : ℤ) := by
        rw [← zpow_add₀ (by norm_num : (-1 : k) ≠ 0)]
        congr 1
        omega
      rw [zpow_mul, zpow_natCast] at h3
      rw [show ((-1 : k) ^ (2 : ℤ)) = 1 by norm_num, one_pow, mul_one, zpow_natCast] at h3
      exact h3
    have e2 : (v : k) ^ n * (v : k) ^ ((N : ℤ) - 2 * ((N - j : ℕ) : ℤ) +
        ((N - j : ℕ) : ℤ) * ((N : ℤ) - ((N - j : ℕ) : ℤ) + 1)) =
        (v : k) ^ ((N : ℤ) - 2 * j + j * ((N : ℤ) - j + 1)) := by
      rw [← zpow_add₀ hv0, hn]
      congr 1
      rw [Nat.cast_sub hj]
      ring
    have e3 : (-1 : k) ^ (N + j) = (-1) ^ N * (-1) ^ (N + (N - j)) := by
      rw [← pow_add]
      have : N + (N + (N - j)) = N + j + 2 * (N - j) := by omega
      rw [this, pow_add (-1 : k) (N + j), pow_mul]
      norm_num
    rw [e1, e3, ← e2]
    ring
  · rw [if_neg hn, map_zero, map_zero, smul_zero]

/-- **The two braid elements** on a vector `z` of weight `n`: `T z = (-1)^n v^n T' z`. -/
theorem braidElt_apply_eq_smul_swap (h : IsSl2WeightModule v E F K K' P) {z : V} {n : ℤ}
    (hz : K z = (v : k) ^ n • z) :
    braidElt v (dividedPowerB v E) (dividedPowerB v F) P z =
      ((-1 : k) ^ n * (v : k) ^ n) •
        braidElt v (dividedPowerB v F) (dividedPowerB v E) (fun m => P (-m)) z := by
  have h1 := congrArg (fun X : Module.End k V => X z) (h.braidElt_mul_proj n)
  simpa only [Module.End.mul_apply, LinearMap.smul_apply, h.proj_apply hz n, if_true] using h1

/-- **Reduction to primitive vectors.**  Let `X` commute with `F` and let `X'` commute with
`K⁻¹ E`.  If `T (X η) = X' (T η)` for all primitive vectors `η` of weights `N ≥ 0`, then
`T X = X' T` for Lusztig's braid element `T`. -/
theorem braidElt_mul_of_forall_primitive (h : IsSl2WeightModule v E F K K' P)
    {X X' : Module.End k V} (hXF : X * F = F * X) (hX' : K' * E * X' = X' * (K' * E))
    (hprim : ∀ (N : ℕ) (η : V), K η = (v : k) ^ (N : ℤ) • η → E η = 0 →
      braidElt v (dividedPowerB v E) (dividedPowerB v F) P (X η) =
        X' (braidElt v (dividedPowerB v E) (dividedPowerB v F) P η)) :
    braidElt v (dividedPowerB v E) (dividedPowerB v F) P * X =
      X' * braidElt v (dividedPowerB v E) (dividedPowerB v F) P := by
  refine h.ext_string fun N η hη hE j _ => ?_
  have h1 : braidElt v (dividedPowerB v E) (dividedPowerB v F) P * dividedPowerB v F j =
      dividedPowerB v (-(K' * E)) j * braidElt v (dividedPowerB v E) (dividedPowerB v F) P :=
    mul_dividedPower_of_mul_eq_mul (by rw [h.braidElt_mul_F, neg_mul]) j
  have h2 : X * dividedPowerB v F j = dividedPowerB v F j * X :=
    mul_dividedPower_of_mul_eq_mul hXF j
  have h3 : dividedPowerB v (-(K' * E)) j * X' = X' * dividedPowerB v (-(K' * E)) j :=
    (mul_dividedPower_of_mul_eq_mul (by rw [mul_neg, neg_mul, hX']) j).symm
  have e1 := congrArg (fun A : Module.End k V => A (X η)) h1
  have e2 := congrArg (fun A : Module.End k V => A η) h2
  have e3 := congrArg (fun A : Module.End k V =>
    A (braidElt v (dividedPowerB v E) (dividedPowerB v F) P η)) h3
  have e4 := congrArg (fun A : Module.End k V => A η) h1
  simp only [Module.End.mul_apply] at e1 e2 e3 e4
  rw [Module.End.mul_apply, Module.End.mul_apply, e2, e1, hprim N η hη hE, e3, e4]

end IsSl2WeightModule

/-- The vector `z` is a sum `∑_{t < L} F^(t) η_t` of members of the strings of primitive vectors
`η_t` of weights `n + 2 t`; such a `z` has weight `n`. -/
def IsStringSum (v : kˣ) (E F K : Module.End k V) (n : ℤ) (L : ℕ) (z : V) : Prop :=
  ∃ η : ℕ → V, (∀ t, E (η t) = 0 ∧ K (η t) = (v : k) ^ (n + 2 * (t : ℤ)) • η t) ∧
    z = ∑ t ∈ Finset.range L, dividedPowerB v F t (η t)

namespace IsStringSum

variable {v : kˣ} {E F K K' : Module.End k V} {P : ℤ → Module.End k V} {n : ℤ}

/-- The zero vector is a sum of string vectors. -/
theorem zero (L : ℕ) : IsStringSum v E F K n L (0 : V) :=
  ⟨fun _ => 0, fun _ => ⟨map_zero _, by rw [map_zero, smul_zero]⟩, by simp⟩

/-- A sum of string vectors with `L` terms is one with `L'` terms, for `L ≤ L'`. -/
theorem mono {L L' : ℕ} {z : V} (hz : IsStringSum v E F K n L z) (hL : L ≤ L') :
    IsStringSum v E F K n L' z := by
  obtain ⟨η, hη, rfl⟩ := hz
  refine ⟨fun t => if t < L then η t else 0, fun t => ?_, ?_⟩
  · by_cases ht : t < L
    · simp only [if_pos ht]
      exact hη t
    · simp only [if_neg ht]
      exact ⟨map_zero _, by rw [map_zero, smul_zero]⟩
  · rw [← Finset.sum_subset (Finset.range_subset_range.mpr hL)]
    · exact Finset.sum_congr rfl fun t ht => by simp only [if_pos (Finset.mem_range.mp ht)]
    · intro t _ ht
      have ht' : ¬ t < L := fun h' => ht (Finset.mem_range.mpr h')
      simp only [if_neg ht', map_zero]

/-- Sums of string vectors are closed under addition. -/
theorem add {L L' : ℕ} {z z' : V} (hz : IsStringSum v E F K n L z)
    (hz' : IsStringSum v E F K n L' z') : IsStringSum v E F K n (max L L') (z + z') := by
  obtain ⟨η, hη, rfl⟩ := hz.mono (le_max_left L L')
  obtain ⟨η', hη', rfl⟩ := hz'.mono (le_max_right L L')
  refine ⟨fun t => η t + η' t, fun t => ⟨?_, ?_⟩, ?_⟩
  · rw [map_add, (hη t).1, (hη' t).1, add_zero]
  · rw [map_add, (hη t).2, (hη' t).2, smul_add]
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => (map_add _ _ _).symm

/-- Sums of string vectors are closed under scalar multiplication. -/
theorem smul {L : ℕ} {z : V} (hz : IsStringSum v E F K n L z) (c : k) :
    IsStringSum v E F K n L (c • z) := by
  obtain ⟨η, hη, rfl⟩ := hz
  refine ⟨fun t => c • η t, fun t => ⟨?_, ?_⟩, ?_⟩
  · rw [map_smul, (hη t).1, smul_zero]
  · rw [map_smul, (hη t).2, smul_comm]
  · rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun t _ => (map_smul _ _ _).symm

end IsStringSum

namespace IsSl2WeightModule

variable {v : kˣ} {E F K K' : Module.End k V} {P : ℤ → Module.End k V}

/-- **Weight components in strings.**  In a module over quantum `sl₂` with finitely many
weights, the component of weight `n` of any vector is a sum `∑_t F^(t) η_t` with `η_t` primitive
of weight `n + 2 t`. -/
theorem exists_isStringSum_proj (h : IsSl2WeightModule v E F K K' P) (n : ℤ) (x : V) :
    ∃ L, IsStringSum v E F K n L (P n x) := by
  have hx : x ∈ Submodule.span k {x : V | ∃ (n : ℤ) (η : V) (j : ℕ),
      K η = (v : k) ^ n • η ∧ E η = 0 ∧ x = dividedPowerB v F j η} := by
    rw [span_dividedPower_apply_primitive_eq_top h.not_root h.K_mul_K' h.K'_mul_K h.K_mul_E
      h.K_mul_F h.E_mul_F h.proj_mul h.proj_finite h.proj_sum h.K_mul_proj]
    exact Submodule.mem_top
  refine Submodule.span_induction (p := fun x _ => ∃ L, IsStringSum v E F K n L (P n x))
    ?_ ?_ ?_ ?_ hx
  · rintro x ⟨m, η, j, hη, hE, rfl⟩
    rw [h.proj_apply (apply_dividedPower_apply_of_mul_eq_smul_mul h.K_mul_F hη j) n]
    by_cases hn : n = m + (j : ℤ) * (-2)
    · rw [if_pos hn]
      refine ⟨j + 1, fun t => if t = j then η else 0, fun t => ?_, ?_⟩
      · by_cases ht : t = j
        · simp only [if_pos ht]
          refine ⟨hE, ?_⟩
          rw [hη, hn, ht]
          congr 2
          ring
        · simp only [if_neg ht]
          exact ⟨map_zero _, by rw [map_zero, smul_zero]⟩
      · rw [Finset.sum_eq_single j]
        · simp only [if_true]
        · intro t _ ht
          simp only [if_neg ht, map_zero]
        · intro hj
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self j)) hj
    · rw [if_neg hn]
      exact ⟨0, IsStringSum.zero 0⟩
  · rw [map_zero]
    exact ⟨0, IsStringSum.zero 0⟩
  · rintro x y _ _ ⟨L, hL⟩ ⟨L', hL'⟩
    rw [map_add]
    exact ⟨_, hL.add hL'⟩
  · rintro c x _ ⟨L, hL⟩
    rw [map_smul]
    exact ⟨L, hL.smul c⟩

/-- If `X^(a)` kills a vector, so do the higher divided powers of `X`. -/
theorem dividedPower_apply_eq_zero_of_le (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1)
    {X : Module.End k V} {z : V} {a b : ℕ} (hz : dividedPowerB v X a z = 0) (hab : a ≤ b) :
    dividedPowerB v X b z = 0 := by
  have h1 : (X ^ a) z = 0 := by
    rw [← qFactorial_smul_dividedPower v X (KBinomial.qFactorial_ne_zero hv a),
      LinearMap.smul_apply, hz, smul_zero]
  rw [dividedPowerB, LinearMap.smul_apply, ← Nat.sub_add_cancel hab, pow_add,
    Module.End.mul_apply, h1, map_zero, smul_zero]

/-- **Strings of a vector killed by a divided power of `E`.**  A sum of string vectors that is
killed by `E^(r+1)` is the sum of its first `r + 1` terms. -/
theorem isStringSum_of_dividedPower_apply_eq_zero (h : IsSl2WeightModule v E F K K' P) {n : ℤ}
    {r : ℕ} : ∀ {L : ℕ} {z : V}, IsStringSum v E F K n L z → dividedPowerB v E (r + 1) z = 0 →
      IsStringSum v E F K n (r + 1) z
  | 0, z, hz, _ => hz.mono (Nat.zero_le _)
  | L + 1, z, hz, hr => by
    rcases Nat.lt_or_ge L (r + 1) with hL | hL
    · exact hz.mono hL
    obtain ⟨η, hη, rfl⟩ := hz
    rw [Finset.sum_range_succ] at hr ⊢
    have hkill : dividedPowerB v E L (∑ t ∈ Finset.range L, dividedPowerB v F t (η t) +
        dividedPowerB v F L (η L)) = 0 := dividedPower_apply_eq_zero_of_le h.not_root hr hL
    have hlow : dividedPowerB v E L (∑ t ∈ Finset.range L, dividedPowerB v F t (η t)) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [dividedPower_apply_dividedPower_apply_of_primitive h.not_root h.K_mul_K' h.K'_mul_K
        h.K_mul_E h.K_mul_F h.E_mul_F (hη t).2 (hη t).1,
        if_neg (not_le.mpr (Finset.mem_range.mp ht))]
    have htop : dividedPowerB v F L (η L) = 0 := by
      rw [map_add, hlow, zero_add,
        dividedPower_apply_dividedPower_apply_of_primitive h.not_root h.K_mul_K' h.K'_mul_K
          h.K_mul_E h.K_mul_F h.E_mul_F (hη L).2 (hη L).1, if_pos le_rfl, Nat.sub_self,
        dividedPower_zero, Module.End.one_apply] at hkill
      rcases smul_eq_zero.mp hkill with h0 | h0
      · obtain ⟨u, hu, hu0⟩ := Finset.prod_eq_zero_iff.mp h0
        have hu1 : qInt v (n + 2 * (L : ℤ) + (L : ℤ) - (L : ℤ) - (u : ℤ)) = 0 := by
          rcases mul_eq_zero.mp hu0 with h1 | h1
          · exact absurd (inv_eq_zero.mp h1) (KBinomial.qInt_ne_zero h.not_root (by omega))
          · exact h1
        have hu2 : n + 2 * (L : ℤ) = (u : ℤ) := by
          by_contra hne
          exact KBinomial.qInt_ne_zero h.not_root (by omega) hu1
        have hη' : K (η L) = (v : k) ^ (u : ℤ) • η L := by rw [(hη L).2, hu2]
        exact h.dividedPower_apply_eq_zero hη' (hη L).1 (Finset.mem_range.mp hu)
      · rw [h0, map_zero]
    rw [htop, add_zero] at hr ⊢
    exact isStringSum_of_dividedPower_apply_eq_zero h ⟨η, hη, rfl⟩ hr

/-- **Strings of a weight vector killed by a divided power of `E`.**  A vector `z` of weight `n`
with `E^(r+1) z = 0` is a sum `∑_{t ≤ r} F^(t) η_t` with `η_t` primitive of weight `n + 2 t`. -/
theorem isStringSum_of_weight (h : IsSl2WeightModule v E F K K' P) {n : ℤ} {r : ℕ} {z : V}
    (hz : K z = (v : k) ^ n • z) (hr : dividedPowerB v E (r + 1) z = 0) :
    IsStringSum v E F K n (r + 1) z := by
  obtain ⟨L, hL⟩ := h.exists_isStringSum_proj n z
  rw [h.proj_apply hz n, if_pos rfl] at hL
  exact h.isStringSum_of_dividedPower_apply_eq_zero hL hr

/-- A primitive vector is zero or has a weight `N ≥ 0`. -/
theorem eq_zero_or_exists_nat (h : IsSl2WeightModule v E F K K' P) {η : V} {n : ℤ}
    (hη : K η = (v : k) ^ n • η) (hE : E η = 0) : η = 0 ∨ ∃ N : ℕ, n = N := by
  obtain ⟨M, -, hFM⟩ := h.exists_dividedPower_eq_zero
  by_cases h0 : η = 0
  · exact Or.inl h0
  · exact Or.inr (Int.eq_ofNat_of_zero_le
      (weight_nonneg_of_primitive h.not_root h.K_mul_K' h.K'_mul_K h.K_mul_E h.K_mul_F h.E_mul_F
        hη hE (m := M) (by rw [hFM _ le_rfl, LinearMap.zero_apply]) h0))

/-- On the string of a primitive vector `η` of weight `M ≥ 0`, with `M + r = N + 2 t`:
`E^(r-s) F^(N-s) F^(t) η = [M - j choose t] [t choose r - s] F^(M-t) η` for `s ≤ r`, `s ≤ N`. -/
theorem dividedPower_apply_dividedPower_apply_string (h : IsSl2WeightModule v E F K K' P)
    {η : V} {M : ℕ} (hη : K η = (v : k) ^ (M : ℤ) • η) (hE : E η = 0) {N r t s : ℕ}
    (htM : t ≤ M) (hM : M + r = N + 2 * t) (hsr : s ≤ r) (hsN : s ≤ N) :
    dividedPowerB v E (r - s) (dividedPowerB v F (N - s) (dividedPowerB v F t η)) =
      (qBinomial v (N - s + t) (N - s) * qBinomial v t (r - s)) •
        dividedPowerB v F (M - t) η := by
  rw [← Module.End.mul_apply (dividedPowerB v F (N - s)),
    dividedPower_mul_dividedPower v F (KBinomial.qFactorial_ne_zero h.not_root _),
    LinearMap.smul_apply, map_smul,
    dividedPower_apply_dividedPower_apply_of_primitive_nat h.not_root h.K_mul_K' h.K'_mul_K
      h.K_mul_E h.K_mul_F h.E_mul_F hη hE (a := r - s) (i := N - s + t) (by omega) (by omega),
    smul_smul]
  have e1 : M + (r - s) - (N - s + t) = t := by omega
  have e2 : N - s + t - (r - s) = M - t := by omega
  rw [e1, e2]

/-- **The Serre sum on a string.**  On the string of a primitive vector `η` of weight `M ≥ 0`,
with `t ≤ r`, `t ≤ M` and `M + r = N + 2 t`:
`∑_{s ≤ min r N} (-1)^s v^(-s) E^(r-s) F^(N-s) F^(t) η` is
`(-1)^(r-t) v^(t - r + t (M - t)) F^(M-t) η`. -/
theorem sum_dividedPower_apply_string (h : IsSl2WeightModule v E F K K' P) {η : V} {M : ℕ}
    (hη : K η = (v : k) ^ (M : ℤ) • η) (hE : E η = 0) {N r t : ℕ} (htr : t ≤ r) (htM : t ≤ M)
    (hM : M + r = N + 2 * t) :
    ∑ s ∈ Finset.range (r + 1), (if s ≤ N then ((-1 : k) ^ s * (v : k) ^ (-(s : ℤ))) •
        dividedPowerB v E (r - s) (dividedPowerB v F (N - s) (dividedPowerB v F t η)) else 0) =
      ((-1 : k) ^ (r - t) * (v : k) ^ ((t : ℤ) - r + t * ((M : ℤ) - t))) •
        dividedPowerB v F (M - t) η := by
  have hv0 : (v : k) ≠ 0 := v.ne_zero
  have hr : r + 1 = (r - t) + (t + 1) := by omega
  rw [hr, Finset.sum_range_add]
  have h1 : ∑ s ∈ Finset.range (r - t), (if s ≤ N then ((-1 : k) ^ s * (v : k) ^ (-(s : ℤ))) •
      dividedPowerB v E (r - s) (dividedPowerB v F (N - s) (dividedPowerB v F t η)) else 0) = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    have hs' := Finset.mem_range.mp hs
    split_ifs with hsN
    · rw [h.dividedPower_apply_dividedPower_apply_string hη hE htM hM (by omega) hsN,
        qBinomial_eq_zero_of_lt v (show t < r - s by omega), mul_zero, zero_smul, smul_zero]
    · rfl
  have h2 : ∀ j ∈ Finset.range (t + 1),
      (if r - t + j ≤ N then ((-1 : k) ^ (r - t + j) * (v : k) ^ (-((r - t + j : ℕ) : ℤ))) •
        dividedPowerB v E (r - (r - t + j)) (dividedPowerB v F (N - (r - t + j))
          (dividedPowerB v F t η)) else 0) =
      (((-1 : k) ^ (r - t) * (v : k) ^ ((t : ℤ) - r)) *
        ((-1 : k) ^ j * ((v ^ (-(j : ℤ)) : kˣ) : k) * qBinomial v t j *
          qBinomial v (M - j) t)) • dividedPowerB v F (M - t) η := by
    intro j hj
    have hj' : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have e3 : (v : k) ^ (-((r - t + j : ℕ) : ℤ)) =
        (v : k) ^ ((t : ℤ) - r) * ((v ^ (-(j : ℤ)) : kˣ) : k) := by
      rw [Units.val_zpow_eq_zpow_val, ← zpow_add₀ hv0]
      congr 1
      rw [Nat.cast_add, Nat.cast_sub htr]
      ring
    split_ifs with hsN
    · rw [h.dividedPower_apply_dividedPower_apply_string hη hE htM hM (by omega) hsN, smul_smul,
        e3]
      have e4 : N - (r - t + j) + t = M - j := by omega
      have e5 : N - (r - t + j) = M - j - t := by omega
      have e6 : r - (r - t + j) = t - j := by omega
      rw [e4, e5, e6, qBinomial_symm v (show t ≤ M - j by omega), qBinomial_symm v hj', pow_add]
      congr 1
      ring
    · rw [qBinomial_eq_zero_of_lt v (show M - j < t by omega), mul_zero, mul_zero, zero_smul]
  rw [h1, zero_add, Finset.sum_congr rfl h2, ← Finset.sum_smul, ← Finset.mul_sum,
    sum_qBinomial_mul_qBinomial_sub v t M htM, Units.val_zpow_eq_zpow_val, mul_assoc,
    ← zpow_add₀ hv0]

/-- **The braid element on a vector killed by a divided power of `E`.**  For a vector `z` of
weight `N - r` with `E^(r+1) z = 0`, where `N, r ≥ 0`:
`T z = (-1)^N v^N ∑_{s ≤ min r N} (-1)^s v^(-s) E^(r-s) F^(N-s) z`. -/
theorem braidElt_apply_of_dividedPower_apply_eq_zero (h : IsSl2WeightModule v E F K K' P)
    {N r : ℕ} {z : V} (hz : K z = (v : k) ^ ((N : ℤ) - r) • z)
    (hr : dividedPowerB v E (r + 1) z = 0) :
    braidElt v (dividedPowerB v E) (dividedPowerB v F) P z =
      ((-1 : k) ^ N * (v : k) ^ (N : ℤ)) • ∑ s ∈ Finset.range (r + 1),
        (if s ≤ N then ((-1 : k) ^ s * (v : k) ^ (-(s : ℤ))) •
          dividedPowerB v E (r - s) (dividedPowerB v F (N - s) z) else 0) := by
  have hv0 : (v : k) ≠ 0 := v.ne_zero
  -- the right-hand side is linear in `z`
  have hlin : ∀ z' : V, ∑ s ∈ Finset.range (r + 1),
      (if s ≤ N then ((-1 : k) ^ s * (v : k) ^ (-(s : ℤ))) •
        dividedPowerB v E (r - s) (dividedPowerB v F (N - s) z') else 0) =
      (∑ s ∈ Finset.range (r + 1), (if s ≤ N then ((-1 : k) ^ s * (v : k) ^ (-(s : ℤ))) •
        (dividedPowerB v E (r - s) * dividedPowerB v F (N - s)) else 0)) z' := by
    intro z'
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs
    · rw [LinearMap.smul_apply, Module.End.mul_apply]
    · rw [LinearMap.zero_apply]
  obtain ⟨η, hη, rfl⟩ := h.isStringSum_of_weight hz hr
  rw [hlin, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htr : t ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  rw [← hlin]
  rcases h.eq_zero_or_exists_nat (hη t).2 (hη t).1 with h0 | ⟨M, hM⟩
  · simp only [h0, map_zero, smul_zero, ite_self, Finset.sum_const_zero]
  have hηM : K (η t) = (v : k) ^ (M : ℤ) • η t := by rw [(hη t).2, hM]
  rcases Nat.lt_or_ge M t with htM | htM
  · simp only [h.dividedPower_apply_eq_zero hηM (hη t).1 htM, map_zero, smul_zero, ite_self,
      Finset.sum_const_zero]
  rw [h.braidElt_apply_string hηM (hη t).1 htM,
    h.sum_dividedPower_apply_string hηM (hη t).1 htr htM (by omega), smul_smul]
  congr 1
  have e1 : (-1 : k) ^ (M + t) = (-1) ^ N * (-1) ^ (r - t) := by
    rw [← pow_add, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := N + (r - t))]
    congr 1
    omega
  have e2 : (v : k) ^ ((M : ℤ) - 2 * t + t * ((M : ℤ) - t + 1)) =
      (v : k) ^ (N : ℤ) * (v : k) ^ ((t : ℤ) - r + t * ((M : ℤ) - t)) := by
    rw [← zpow_add₀ hv0]
    congr 1
    have hM' : (M : ℤ) = N - r + 2 * t := by omega
    rw [hM']
    ring
  rw [e1, e2]
  ring

/-- **Lusztig's braid element and a Serre pair, raising case.**  Let `X` commute with `F` and
have weight `-r` for `K`, and let the divided-power Serre relation
`∑_{s ≤ r + 1} (-1)^s E^(r+1-s) X E^(s) = 0` hold.  Then
`T X = (∑_{s ≤ r} (-1)^s v^(-s) E^(r-s) X E^(s)) T`. -/
theorem braidElt_mul_of_commute_F (h : IsSl2WeightModule v E F K K' P) {X : Module.End k V}
    (r : ℕ) (hXF : X * F = F * X) (hKX : K * X = (v : k) ^ (-(r : ℤ)) • (X * K))
    (hS : ∑ s ∈ Finset.range (r + 2),
      (-1 : k) ^ s • (dividedPowerB v E (r + 1 - s) * X * dividedPowerB v E s) = 0) :
    braidElt v (dividedPowerB v E) (dividedPowerB v F) P * X =
      (∑ s ∈ Finset.range (r + 1), ((-1 : k) ^ s * (v : k) ^ (-(s : ℤ))) •
        (dividedPowerB v E (r - s) * X * dividedPowerB v E s)) *
        braidElt v (dividedPowerB v E) (dividedPowerB v F) P := by
  have hv0 : (v : k) ≠ 0 := v.ne_zero
  have hEX := mul_sum_dividedPower_mul_dividedPower h.not_root r hS
  have hKX' := mul_sum_dividedPower_mul_dividedPower_of_weight r h.K_mul_E hKX
  set X' : Module.End k V := ∑ s ∈ Finset.range (r + 1), ((-1 : k) ^ s * (v : k) ^ (-(s : ℤ))) •
    (dividedPowerB v E (r - s) * X * dividedPowerB v E s) with hX'
  have hK'X' : K' * X' = (v : k) ^ (-(r : ℤ)) • (X' * K') := by
    have h1 : K' * (K * X') * K' = K' * ((v : k) ^ (r : ℤ) • (X' * K)) * K' := by rw [hKX']
    rw [← mul_assoc, h.K'_mul_K, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc,
      h.K_mul_K', mul_one] at h1
    rw [h1, smul_smul, ← zpow_add₀ hv0, neg_add_cancel, zpow_zero, one_smul]
  refine h.braidElt_mul_of_forall_primitive hXF ?_ fun N η hη hE => ?_
  · rw [mul_assoc, hEX, mul_smul_comm, ← mul_assoc, hK'X', smul_mul_assoc, smul_smul,
      ← zpow_add₀ hv0, add_neg_cancel, zpow_zero, one_smul, mul_assoc]
  · -- the vector `X η` has weight `N - r` and is killed by `E^(r+1)`
    have hz : K (X η) = (v : k) ^ ((N : ℤ) - r) • X η := by
      rw [← Module.End.mul_apply, hKX, LinearMap.smul_apply, Module.End.mul_apply, hη, map_smul,
        smul_smul, ← zpow_add₀ hv0]
      congr 2
      ring
    have hr : dividedPowerB v E (r + 1) (X η) = 0 := by
      have h1 := congrArg (fun A : Module.End k V => A η) hS
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply,
        LinearMap.zero_apply] at h1
      rw [Finset.sum_range_succ', Finset.sum_eq_zero, zero_add] at h1
      · simpa using h1
      · intro s _
        rw [dividedPower_succ_apply_eq_zero hE, map_zero, map_zero, smul_zero]
    have hT := h.braidElt_apply_string hη hE (Nat.zero_le N)
    rw [dividedPower_zero, Module.End.one_apply, Nat.sub_zero, Nat.add_zero] at hT
    have hc : (v : k) ^ ((N : ℤ) - 2 * ((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) * ((N : ℤ) -
        ((0 : ℕ) : ℤ) + 1)) = (v : k) ^ (N : ℤ) := by
      congr 1
      push_cast
      ring
    rw [hc] at hT
    rw [h.braidElt_apply_of_dividedPower_apply_eq_zero hz hr, hT, map_smul, hX',
      LinearMap.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [LinearMap.smul_apply, Module.End.mul_apply, Module.End.mul_apply]
    have hXF' : X * dividedPowerB v F (N - s) = dividedPowerB v F (N - s) * X :=
      mul_dividedPower_of_mul_eq_mul hXF (N - s)
    have hXF'' := congrArg (fun A : Module.End k V => A η) hXF'
    simp only [Module.End.mul_apply] at hXF''
    split_ifs with hsN
    · rw [dividedPower_apply_dividedPower_apply_of_primitive_nat h.not_root h.K_mul_K' h.K'_mul_K
        h.K_mul_E h.K_mul_F h.E_mul_F hη hE hsN (Nat.le_add_right N s), Nat.add_sub_cancel_left,
        qBinomial_self, one_smul, hXF'']
    · rw [dividedPower_apply_dividedPower_apply_of_primitive h.not_root h.K_mul_K' h.K'_mul_K
        h.K_mul_E h.K_mul_F h.E_mul_F hη hE, if_neg hsN, map_zero, map_zero, smul_zero]

/-- **Lusztig's braid element and a Serre pair, lowering case.**  Let `X` commute with `E` and
have weight `r` for `K`, and let the divided-power Serre relation
`∑_{s ≤ r + 1} (-1)^s F^(r+1-s) X F^(s) = 0` hold.  Then
`T X = (∑_{s ≤ r} (-1)^s v^s F^(s) X F^(r-s)) T`. -/
theorem braidElt_mul_of_commute_E (h : IsSl2WeightModule v E F K K' P) {X : Module.End k V}
    (r : ℕ) (hXE : X * E = E * X) (hKX : K * X = (v : k) ^ (r : ℤ) • (X * K))
    (hS : ∑ s ∈ Finset.range (r + 2),
      (-1 : k) ^ s • (dividedPowerB v F (r + 1 - s) * X * dividedPowerB v F s) = 0) :
    braidElt v (dividedPowerB v E) (dividedPowerB v F) P * X =
      (∑ s ∈ Finset.range (r + 1), ((-1 : k) ^ s * (v : k) ^ (s : ℤ)) •
        (dividedPowerB v F s * X * dividedPowerB v F (r - s))) *
        braidElt v (dividedPowerB v E) (dividedPowerB v F) P := by
  have hv0 : (v : k) ≠ 0 := v.ne_zero
  have hK'X : K' * X = (v : k) ^ (-(r : ℤ)) • (X * K') := by
    have h1 : K' * (K * X) * K' = K' * ((v : k) ^ (r : ℤ) • (X * K)) * K' := by rw [hKX]
    rw [← mul_assoc, h.K'_mul_K, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc,
      h.K_mul_K', mul_one] at h1
    rw [h1, smul_smul, ← zpow_add₀ hv0, neg_add_cancel, zpow_zero, one_smul]
  have hsw := h.swap.braidElt_mul_of_commute_F r hXE hK'X hS
  refine h.ext_weight fun n z hz => ?_
  have hXz : K (X z) = (v : k) ^ (n + r) • X z := by
    rw [← Module.End.mul_apply, hKX, LinearMap.smul_apply, Module.End.mul_apply, hz, map_smul,
      smul_smul, ← zpow_add₀ hv0, add_comm]
  have e1 := congrArg (fun A : Module.End k V => A z) hsw
  simp only [Module.End.mul_apply] at e1
  have hne : (-1 : k) ^ n * (v : k) ^ n ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ hv0)
  have e2 : braidElt v (dividedPowerB v F) (dividedPowerB v E) (fun m => P (-m)) z =
      ((-1 : k) ^ n * (v : k) ^ n)⁻¹ • braidElt v (dividedPowerB v E) (dividedPowerB v F) P z := by
    rw [h.braidElt_apply_eq_smul_swap hz, smul_smul, inv_mul_cancel₀ hne, one_smul]
  rw [Module.End.mul_apply, Module.End.mul_apply, h.braidElt_apply_eq_smul_swap hXz, e1, e2,
    map_smul, smul_smul, ← LinearMap.smul_apply]
  congr 1
  rw [← Finset.sum_range_reflect, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have e3 : r + 1 - 1 - s = r - s := by omega
  have e4 : r - (r - s) = s := by omega
  rw [e3, e4, smul_smul]
  congr 1
  have e5 : (-1 : k) ^ (n + r) = (-1) ^ n * (-1) ^ (r - s) * (-1) ^ s := by
    rw [zpow_add₀ (by norm_num : (-1 : k) ≠ 0), mul_assoc, ← pow_add, Nat.sub_add_cancel hsr,
      zpow_natCast]
  have e6 : (v : k) ^ (n + r) = (v : k) ^ n * (v : k) ^ ((r - s : ℕ) : ℤ) * (v : k) ^ (s : ℤ) := by
    rw [← zpow_add₀ hv0, ← zpow_add₀ hv0]
    congr 1
    rw [Nat.cast_sub hsr]
    ring
  have e7 : (-1 : k) ^ (r - s) * (-1 : k) ^ (r - s) = 1 := by
    rw [← mul_pow]
    norm_num
  have e8 : (v : k) ^ ((r - s : ℕ) : ℤ) * (v : k) ^ (-((r - s : ℕ) : ℤ)) = 1 := by
    rw [← zpow_add₀ hv0, add_neg_cancel, zpow_zero]
  have e9 : ((-1 : k) ^ n * (v : k) ^ n) * ((-1 : k) ^ n * (v : k) ^ n)⁻¹ = 1 :=
    mul_inv_cancel₀ hne
  calc (-1 : k) ^ (n + r) * (v : k) ^ (n + r) * ((-1 : k) ^ n * (v : k) ^ n)⁻¹ *
        ((-1 : k) ^ (r - s) * (v : k) ^ (-((r - s : ℕ) : ℤ)))
      = (((-1 : k) ^ n * (v : k) ^ n) * ((-1 : k) ^ n * (v : k) ^ n)⁻¹) *
          ((-1 : k) ^ (r - s) * (-1 : k) ^ (r - s)) *
          ((v : k) ^ ((r - s : ℕ) : ℤ) * (v : k) ^ (-((r - s : ℕ) : ℤ))) *
          ((-1 : k) ^ s * (v : k) ^ (s : ℤ)) := by
        rw [e5, e6]
        ring
    _ = (-1 : k) ^ s * (v : k) ^ (s : ℤ) := by
        rw [e7, e8, e9, one_mul, one_mul, one_mul]

/-- **Lusztig's braid element and a torus element.**  Let `G` commute with `K` and have
`G E = v^m E G`, `G F = v^(-m) F G`, and let `D` multiply the image of the weight projection
`P n` by `v^(-m n)`, for all `n` (as `K^(-m)` does).  Then `T G = G D T`. -/
theorem braidElt_mul_of_torus (h : IsSl2WeightModule v E F K K' P) {G D : Module.End k V}
    (m : ℤ) (hGE : G * E = (v : k) ^ m • (E * G)) (hGF : G * F = (v : k) ^ (-m) • (F * G))
    (hGK : G * K = K * G) (hDP : ∀ n : ℤ, D * P n = (v : k) ^ (-(m * n)) • P n) :
    braidElt v (dividedPowerB v E) (dividedPowerB v F) P * G =
      G * D * braidElt v (dividedPowerB v E) (dividedPowerB v F) P := by
  have hv0 : (v : k) ≠ 0 := v.ne_zero
  have hD : ∀ (n : ℤ) (z : V), K z = (v : k) ^ n • z → D z = (v : k) ^ (-(m * n)) • z := by
    intro n z hz
    have h1 := congrArg (fun A : Module.End k V => A z) (hDP n)
    simpa only [Module.End.mul_apply, LinearMap.smul_apply, h.proj_apply hz n, if_true] using h1
  refine h.ext_string fun N η hη hE j hj => ?_
  have hGη : K (G η) = (v : k) ^ (N : ℤ) • G η := by
    rw [← Module.End.mul_apply, ← hGK, Module.End.mul_apply, hη, map_smul]
  have hEG : E (G η) = 0 := by
    have h1 := congrArg (fun A : Module.End k V => A η) hGE
    simp only [Module.End.mul_apply, LinearMap.smul_apply, hE, map_zero] at h1
    exact (smul_eq_zero.mp h1.symm).resolve_left (zpow_ne_zero _ hv0)
  have hGF' : ∀ b : ℕ, G (dividedPowerB v F b η) =
      ((v : k) ^ (-m)) ^ b • dividedPowerB v F b (G η) := by
    intro b
    have h1 := congrArg (fun A : Module.End k V => A η)
      (mul_dividedPower_of_mul_eq_smul v F hGF b)
    simpa only [Module.End.mul_apply, LinearMap.smul_apply] using h1
  rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, hGF' j, map_smul,
    h.braidElt_apply_string hGη hEG hj, h.braidElt_apply_string hη hE hj, map_smul, map_smul,
    hD _ _ (apply_dividedPower_apply_of_mul_eq_smul_mul h.K_mul_F hη (N - j)), map_smul,
    hGF' (N - j), smul_smul, smul_smul, smul_smul]
  congr 1
  have e1 : ((v : k) ^ (-m)) ^ j = (v : k) ^ (-(m * ((N : ℤ) + ((N - j : ℕ) : ℤ) * (-2)))) *
      ((v : k) ^ (-m)) ^ (N - j) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hv0]
    congr 1
    rw [Nat.cast_sub hj]
    ring
  rw [e1]
  ring

end IsSl2WeightModule

end Sl2

end QuantumGroup
