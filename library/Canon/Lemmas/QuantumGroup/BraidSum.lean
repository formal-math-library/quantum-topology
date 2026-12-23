/-
Sums of products of divided powers on the strings of a module over a quantum group, and operators
given on the weight spaces.
-/
import Canon.Lemmas.QuantumGroup.PointwiseSum
import Canon.Lemmas.QuantumGroup.BraidEltInverse
import Canon.Lemmas.Crystal.UqString
import Canon.Lemmas.QuantumGroup.HighestWeight.WeightSpaces
import Canon.Lemmas.QuantumGroup.HighestWeight.Integrable

/-!
# Braid sums on the strings of an integrable module

Lusztig's operators on an integrable module of a quantum group are given, on the vectors of
weight `n` for the index `i`, by sums of the shape
`∑ (-1)^b u^(b - a c) e^(a) f^(b) e^(c)` over the natural numbers `a`, `b`, `c` with
`b - a - c = n`, where `e`, `f` are `E_i`, `F_i` in one of the two orders and `u` is `q_i` or
`q_i⁻¹`.  This file evaluates such sums and prepares the modules on which they act.

* `QuantumGroup.braidSum`: the sum, for two endomorphisms of a vector space;
  `QuantumGroup.braidSum_apply_dividedPower_apply_primitive`: its value on the vectors
  `F^(j) η` of the string of a primitive vector `η` (Lusztig, Introduction to Quantum Groups,
  Proposition 5.2.2); `QuantumGroup.isLinearMap_braidSum`: it is linear when `e` and `f` are
  locally nilpotent.
* `QuantumGroup.Uq.weightwise`: the endomorphism of a module that is the direct sum of its weight
  spaces which is given by a linear map on each weight space;
  `QuantumGroup.Uq.toModule_weightSpace_apply_of_K_root_smul`: its value at a vector on which
  `K_i` acts as `q_i ^ n`.
* `QuantumGroup.Uq.string_induction_of_iSup_weightSpace`: a module that is the sum of its weight
  spaces, with `E_i` and `F_i` locally nilpotent, is spanned by the strings `F_i^(j) η` of its
  primitive vectors, when `q` is not a root of unity.
* `QuantumGroup.Uq.finsum_smul_F_smul_of_weight_one`: sums of multiples of
  `F_i^(a) E_i^(b) F_i^(c)` at the vector `F_i η` of the string of a primitive vector `η` of
  weight one.
-/

namespace QuantumGroup

section Abstract

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {v : kˣ}
  {E F K K' : Module.End k V}

/-- The sum `∑ (-1)^b u^(b - a c) e^(a) f^(b) e^(c) z` over the natural numbers `a`, `b`, `c`
with `b - a - c = n`, where `e^(a)` and `f^(b)` are the divided powers at `v`.  It runs over the
pairs `(a, c)`, with `b = n + a + c`, and is zero if infinitely many terms are non-zero. -/
noncomputable def braidSum (u v : kˣ) (e f : Module.End k V) (n : ℤ) (z : V) : V :=
  ∑ᶠ p : ℕ × ℕ,
    if 0 ≤ n + p.1 + p.2 then
      ((-1 : k) ^ (n + p.1 + p.2).toNat *
        ((u ^ (((n + p.1 + p.2).toNat : ℤ) - p.1 * p.2) : kˣ) : k)) •
        dividedPowerB v e p.1 (dividedPowerB v f (n + p.1 + p.2).toNat (dividedPowerB v e p.2 z))
    else 0

/-- **The braid sum on a string.**  Let `η` be a primitive vector of weight `N ≥ 0` in a module
over quantum `sl₂` (`K η = v ^ N η`, `E η = 0`), and let `u` be `v` or `v⁻¹`.  The sum
`∑ (-1)^b u^(b - a c) E^(a) F^(b) E^(c)` over `b - a - c = N - 2 j` sends `F^(j) η` to
`(-1)^(N + j) u^(N - 2 j + j (N - j + 1)) F^(N-j) η`, for `j ≤ N`.  No nilpotency is assumed:
all but finitely many terms vanish on the string. -/
theorem braidSum_apply_dividedPower_apply_primitive (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1)
    (hKK' : K * K' = 1) (hK'K : K' * K = 1) (hKE : K * E = (v : k) ^ (2 : ℤ) • (E * K))
    (hKF : K * F = (v : k) ^ (-2 : ℤ) • (F * K))
    (hEF : E * F - F * E = ((v : k) - (v : k)⁻¹)⁻¹ • (K - K')) {u : kˣ}
    (hu : ∀ n m, qBinomial u n m = qBinomial v n m)
    {η : V} {N : ℕ} (hη : K η = (v : k) ^ (N : ℤ) • η) (hE : E η = 0) {j : ℕ} (hj : j ≤ N) :
    braidSum u v E F ((N : ℤ) - 2 * j) (dividedPowerB v F j η) =
      ((-1 : k) ^ (N + j) * ((u ^ ((N : ℤ) - 2 * j + j * ((N : ℤ) - j + 1)) : kˣ) : k)) •
        dividedPowerB v F (N - j) η := by
  have hterm : ∀ a c : ℕ, c ≤ j →
      (if 0 ≤ (N : ℤ) - 2 * j + a + c then
        ((-1 : k) ^ ((N : ℤ) - 2 * j + a + c).toNat *
          ((u ^ ((((N : ℤ) - 2 * j + a + c).toNat : ℤ) - a * c) : kˣ) : k)) •
          dividedPowerB v E a (dividedPowerB v F ((N : ℤ) - 2 * j + a + c).toNat
            (dividedPowerB v E c (dividedPowerB v F j η)))
       else 0) =
      (if 0 ≤ (N : ℤ) - 2 * j + a + c then
        ((-1 : k) ^ ((N : ℤ) - 2 * j + a + c).toNat *
          ((u ^ ((((N : ℤ) - 2 * j + a + c).toNat : ℤ) - a * c) : kˣ) : k)) *
          (qBinomial u (N - j + c) c *
            qBinomial u (((N : ℤ) - 2 * j + a + c).toNat + (j - c))
              ((N : ℤ) - 2 * j + a + c).toNat *
            qBinomial u j a)
       else 0) • dividedPowerB v F (N - j) η := by
    intro a c hc
    split_ifs with h
    · obtain ⟨b, hb⟩ : ∃ b : ℕ, (N : ℤ) - 2 * j + a + c = b := ⟨_, (Int.toNat_of_nonneg h).symm⟩
      rw [hb, Int.toNat_natCast]
      have e1 : N + c - j = N - j + c := by omega
      have e2 : N + a - (b + (j - c)) = j := by omega
      have e3 : b + (j - c) - a = N - j := by omega
      rw [dividedPower_apply_dividedPower_apply_of_primitive_nat hv hKK' hK'K hKE hKF hEF hη hE
          hc (by omega), map_smul, ← Module.End.mul_apply (dividedPowerB v F b),
        dividedPower_mul_dividedPower v F (KBinomial.qFactorial_ne_zero hv _),
        LinearMap.smul_apply, map_smul, map_smul,
        dividedPower_apply_dividedPower_apply_of_primitive_nat hv hKK' hK'K hKE hKF hEF hη hE
          (by omega) (by omega), e1, e2, e3, smul_smul, smul_smul, smul_smul, hu, hu, hu]
      congr 1
      ring
    · rw [zero_smul]
  have hzero : ∀ a c : ℕ, j < c →
      (if 0 ≤ (N : ℤ) - 2 * j + a + c then
        ((-1 : k) ^ ((N : ℤ) - 2 * j + a + c).toNat *
          ((u ^ ((((N : ℤ) - 2 * j + a + c).toNat : ℤ) - a * c) : kˣ) : k)) •
          dividedPowerB v E a (dividedPowerB v F ((N : ℤ) - 2 * j + a + c).toNat
            (dividedPowerB v E c (dividedPowerB v F j η)))
       else 0) = 0 := by
    intro a c hc
    rw [dividedPower_apply_dividedPower_apply_of_primitive hv hKK' hK'K hKE hKF hEF hη hE,
      if_neg (not_le.mpr hc), map_zero, map_zero, smul_zero, ite_self]
  have hsupp : Function.support (fun p : ℕ × ℕ =>
      if 0 ≤ (N : ℤ) - 2 * j + p.1 + p.2 then
        ((-1 : k) ^ ((N : ℤ) - 2 * j + p.1 + p.2).toNat *
          ((u ^ ((((N : ℤ) - 2 * j + p.1 + p.2).toNat : ℤ) - p.1 * p.2) : kˣ) : k)) •
          dividedPowerB v E p.1 (dividedPowerB v F ((N : ℤ) - 2 * j + p.1 + p.2).toNat
            (dividedPowerB v E p.2 (dividedPowerB v F j η)))
      else 0) ⊆ ↑(Finset.range (j + 1) ×ˢ Finset.range (j + 1)) := by
    intro p hp
    rw [Function.mem_support] at hp
    by_contra hmem
    apply hp
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio, not_and_or,
      not_lt] at hmem
    by_cases hc : p.2 ≤ j
    · rcases hmem with h1 | h1
      · rw [hterm p.1 p.2 hc, qBinomial_eq_zero_of_lt u (Nat.lt_of_succ_le h1), mul_zero,
          mul_zero, ite_self, zero_smul]
      · omega
    · exact hzero p.1 p.2 (not_le.mp hc)
  rw [braidSum, finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_product,
    ← sum_braidElt_coeff u hj, Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun c hc => hterm a c (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))

/-- If `e` and `f` are locally nilpotent, the braid sum has finitely many non-zero terms at each
vector and is linear. -/
theorem isLinearMap_braidSum (u v : kˣ) {e f : Module.End k V}
    (he : ∀ x : V, ∃ N : ℕ, (e ^ N) x = 0) (hf : ∀ x : V, ∃ N : ℕ, (f ^ N) x = 0) (n : ℤ) :
    IsLinearMap k (braidSum u v e f n) := by
  have key : braidSum u v e f n = fun z => ∑ᶠ p : ℕ × ℕ,
      ((if 0 ≤ n + p.1 + p.2 then
          (-1 : k) ^ (n + p.1 + p.2).toNat *
            ((u ^ (((n + p.1 + p.2).toNat : ℤ) - p.1 * p.2) : kˣ) : k)
        else 0) •
        (dividedPowerB v e p.1 * dividedPowerB v f (n + p.1 + p.2).toNat *
          dividedPowerB v e p.2)) • z := by
    funext z
    refine finsum_congr fun p => ?_
    split_ifs with h
    · rfl
    · rw [zero_smul, zero_smul]
  rw [key]
  exact isLinearMap_finsum_smul _ fun x =>
    finite_support_mul_mul_smul (dividedPowerB v f) (dividedPowerB v e)
      (exists_forall_dividedPower_smul_eq_zero v hf)
      (exists_forall_dividedPower_smul_eq_zero v he) _
      (fun p => (n + p.1 + p.2).toNat)
      (fun _ => ⟨_, (smul_mul_assoc _ _ _).symm.trans
        (congrArg (· * _) (smul_mul_assoc _ _ _).symm)⟩)
      (fun B c => (Set.finite_Iio (B + n.natAbs + 1)).subset fun a ha => by
        have h0 : 0 ≤ n + a + c := by
          by_contra h0
          exact ha.2 (by simp only [if_neg h0, zero_smul])
        have h1 : (n + a + c).toNat < B := ha.1
        exact Set.mem_Iio.mpr (by omega)) x

end Abstract

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ}
variable {M : Type*} [AddCommGroup M] [Module k M] [Module (Uq k q R) M]
  [IsScalarTower k (Uq k q R) M]

namespace Uq

/-! ### The generators of one index as a quantum `sl₂`-triple -/

/-- If `q` is not a root of unity, neither is `q_i = q ^ d i`. -/
theorem pow_ne_one_of_not_root (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) :
    ∀ n : ℕ, n ≠ 0 → (q ^ C.d i) ^ n ≠ 1 := fun n hn h =>
  hq (C.d i * n) (Nat.mul_ne_zero (C.d_pos i).ne' hn) (by rw [pow_mul]; exact h)

/-- A unit none of whose positive powers is `1` has no integer power equal to `1` either,
except the zeroth. -/
theorem zpow_ne_one_of_pow_ne_one {g : kˣ} (h : ∀ n : ℕ, n ≠ 0 → g ^ n ≠ 1) :
    ∀ m : ℤ, m ≠ 0 → g ^ m ≠ 1 := fun m hm h1 => by
  refine h m.natAbs (Int.natAbs_ne_zero.mpr hm) ?_
  rcases Int.natAbs_eq m with e | e
  · rw [← zpow_natCast, ← e, h1]
  · rw [← zpow_natCast, ← inv_inj, ← zpow_neg, ← e, h1, inv_one]

variable (q R M)

/-- The relation `K_i E_i = q_i² E_i K_i` for the endomorphisms of a module. -/
theorem toEnd_K_root_mul_E (i : I) :
    toEnd q R M (K k q R (R.root i)) * toEnd q R M (E k q R i) =
      ((q ^ C.d i : kˣ) : k) ^ (2 : ℤ) •
        (toEnd q R M (E k q R i) * toEnd q R M (K k q R (R.root i))) := by
  rw [(isQuantumSl2Triple q R M i).K_mul_E, Units.val_pow_eq_pow_val, zpow_ofNat]

/-- The relation `K_i F_i = q_i⁻² F_i K_i` for the endomorphisms of a module. -/
theorem toEnd_K_root_mul_F (i : I) :
    toEnd q R M (K k q R (R.root i)) * toEnd q R M (F k q R i) =
      ((q ^ C.d i : kˣ) : k) ^ (-2 : ℤ) •
        (toEnd q R M (F k q R i) * toEnd q R M (K k q R (R.root i))) := by
  rw [(isQuantumSl2Triple q R M i).K_mul_F, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
    zpow_neg, zpow_ofNat]

/-- The relation `E_i F_i - F_i E_i = (K_i - K_i⁻¹) / (q_i - q_i⁻¹)` for the endomorphisms of a
module. -/
theorem toEnd_E_mul_F_sub (i : I) :
    toEnd q R M (E k q R i) * toEnd q R M (F k q R i) -
        toEnd q R M (F k q R i) * toEnd q R M (E k q R i) =
      (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i : kˣ) : k)⁻¹)⁻¹ •
        (toEnd q R M (K k q R (R.root i)) - toEnd q R M (K k q R (-R.root i))) := by
  rw [(isQuantumSl2Triple q R M i).E_mul_F, Units.val_inv_eq_inv_val]

variable {q R M}

/-- The action of a divided power of an element of the quantum group is the divided power of
its endomorphism. -/
theorem dividedPower_smul_eq (v : kˣ) (u : Uq k q R) (m : ℕ) (x : M) :
    dividedPowerB v u m • x = dividedPowerB v (toEnd q R M u) m x := by
  rw [dividedPowerB, dividedPowerB, smul_assoc, LinearMap.smul_apply, toEnd_pow_apply]

/-- `F_i^(j)` lowers the exponent of the eigenvalue of `K_i` by `2 j`. -/
theorem K_root_smul_dividedPower_F_smul (i : I) {η : M} {n : ℤ}
    (hK : K k q R (R.root i) • η = (((q ^ C.d i) ^ n : kˣ) : k) • η) (j : ℕ) :
    K k q R (R.root i) • dividedPowerB (q ^ C.d i) (F k q R i) j • η =
      (((q ^ C.d i) ^ (n - 2 * j) : kˣ) : k) • dividedPowerB (q ^ C.d i) (F k q R i) j • η := by
  have hK' : toEnd q R M (K k q R (R.root i)) η = ((q ^ C.d i : kˣ) : k) ^ n • η := by
    rw [toEnd_apply, hK, Units.val_zpow_eq_zpow_val]
  have h := apply_dividedPower_apply_of_mul_eq_smul_mul (toEnd_K_root_mul_F q R M i) hK' j
  rw [toEnd_apply, ← dividedPower_smul_eq] at h
  rw [h, Units.val_zpow_eq_zpow_val]
  congr 2
  ring

/-- A divided power `F_i^(m)` lowers the weight by `m α_i`. -/
theorem dividedPower_F_smul_mem_weightSpace {wt : Λ →+ ℤ} {x : M}
    (hx : x ∈ weightSpace q R M wt) (i : I) (v : kˣ) (m : ℕ) :
    dividedPowerB v (F k q R i) m • x ∈ weightSpace q R M (wt - m • R.pairing i) := by
  rw [dividedPowerB, smul_assoc]
  exact Submodule.smul_mem _ _ (F_pow_smul_mem_weightSpace hx i m)

/-- A divided power `E_i^(m)` raises the weight by `m α_i`. -/
theorem dividedPower_E_smul_mem_weightSpace {wt : Λ →+ ℤ} {x : M}
    (hx : x ∈ weightSpace q R M wt) (i : I) (v : kˣ) (m : ℕ) :
    dividedPowerB v (E k q R i) m • x ∈ weightSpace q R M (wt + m • R.pairing i) := by
  rw [dividedPowerB, smul_assoc]
  exact Submodule.smul_mem _ _ (E_pow_smul_mem_weightSpace hx i m)

/-- The braid sum of the endomorphisms of two elements `e`, `f` of the quantum group, written
with the action of their divided powers. -/
theorem braidSum_toEnd_eq_finsum (u v : kˣ) (e f : Uq k q R) (n : ℤ) (x : M) :
    braidSum u v (toEnd q R M e) (toEnd q R M f) n x =
      ∑ᶠ p : ℕ × ℕ,
        if 0 ≤ n + p.1 + p.2 then
          ((-1 : k) ^ (n + p.1 + p.2).toNat *
            ((u ^ (((n + p.1 + p.2).toNat : ℤ) - p.1 * p.2) : kˣ) : k)) •
            dividedPowerB v e p.1 • dividedPowerB v f (n + p.1 + p.2).toNat •
              dividedPowerB v e p.2 • x
        else 0 := by
  unfold braidSum
  refine finsum_congr fun p => ?_
  split_ifs with h
  · rw [dividedPower_smul_eq, dividedPower_smul_eq, dividedPower_smul_eq]
  · rfl

/-! ### Operators given on the weight spaces -/

/-- A module of type 1 is the sum of its weight spaces. -/
theorem iSup_weightSpace_eq_top_of_isTypeOne (h : IsTypeOne q R M) :
    ⨆ wt, weightSpace q R M wt = ⊤ := by
  rw [eq_top_iff, ← (isTypeOne_iff_iSup q R M).1 h]
  exact iSup₂_le fun wt _ => le_iSup (weightSpace q R M) wt

/-- If `q` is not a root of unity and a module is the sum of its weight spaces, every vector on
which `K_i` acts as `q_i ^ n` is a sum of weight vectors whose weights `wt` have
`wt (root i) = d i * n`. -/
theorem mem_iSup_weightSpace_of_K_root_smul (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q R M wt = ⊤) (i : I) {n : ℤ} {x : M}
    (hx : K k q R (R.root i) • x = (((q ^ C.d i) ^ n : kˣ) : k) • x) :
    x ∈ ⨆ (wt : Λ →+ ℤ) (_ : wt (R.root i) = (C.d i : ℤ) * n), weightSpace q R M wt := by
  have hx' : x ∈ (⊤ : Submodule k M) := Submodule.mem_top
  rw [← hsup, iSup_split _ fun wt : Λ →+ ℤ => wt (R.root i) = (C.d i : ℤ) * n] at hx'
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx'
  have h1 : (⨆ (wt : Λ →+ ℤ) (_ : wt (R.root i) = (C.d i : ℤ) * n), weightSpace q R M wt) ≤
      Module.End.eigenspace (toEnd q R M (K k q R (R.root i))) (((q ^ C.d i) ^ n : kˣ) : k) :=
    iSup₂_le fun wt hwt w hw => Module.End.mem_eigenspace_iff.mpr (by
      rw [toEnd_apply, hw (R.root i), hwt, zpow_mul, zpow_natCast])
  have h2 : (⨆ (wt : Λ →+ ℤ) (_ : ¬ wt (R.root i) = (C.d i : ℤ) * n), weightSpace q R M wt) ≤
      ⨆ (c : k) (_ : c ≠ (((q ^ C.d i) ^ n : kˣ) : k)),
        Module.End.eigenspace (toEnd q R M (K k q R (R.root i))) c :=
    iSup₂_le fun wt hwt => le_trans
      (fun w hw => Module.End.mem_eigenspace_iff.mpr (by rw [toEnd_apply, hw (R.root i)]))
      (le_iSup₂_of_le ((q ^ wt (R.root i) : kˣ) : k) (fun hc => hwt (by
        rw [← zpow_natCast, ← zpow_mul, Units.val_zpow_eq_zpow_val,
          Units.val_zpow_eq_zpow_val] at hc
        exact zpow_injective_of_not_isRoot hq hc)) le_rfl)
  have hzK : z ∈ Module.End.eigenspace (toEnd q R M (K k q R (R.root i)))
      (((q ^ C.d i) ^ n : kˣ) : k) := by
    have hyK := Module.End.mem_eigenspace_iff.mp (h1 hy)
    rw [Module.End.mem_eigenspace_iff, toEnd_apply]
    rw [toEnd_apply] at hyK
    rw [smul_add, smul_add, hyK] at hx
    exact add_left_cancel hx
  have hz0 : z = 0 :=
    Submodule.disjoint_def.mp (Module.End.eigenspaces_iSupIndep _ _) z hzK (h2 hz)
  rw [hz0, add_zero]
  exact hy

/-- Let `q` be not a root of unity and let a module be the direct sum of its weight spaces.
The linear map that is given on the weight space of weight `wt` by the linear map `φ wt` has the
value `ψ x` at every vector `x` on which `K_i` acts as `q_i ^ n`, provided that `φ wt = ψ` for
all weights with `wt (root i) = d i * n`. -/
theorem toModule_weightSpace_apply_of_K_root_smul [DecidableEq (Λ →+ ℤ)]
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (hint : DirectSum.IsInternal (weightSpace q R M)) (i : I)
    (φ : (Λ →+ ℤ) → M →ₗ[k] M) {n : ℤ} {ψ : M →ₗ[k] M}
    (hφ : ∀ wt : Λ →+ ℤ, wt (R.root i) = (C.d i : ℤ) * n → φ wt = ψ) {x : M}
    (hx : K k q R (R.root i) • x = (((q ^ C.d i) ^ n : kˣ) : k) • x) :
    DirectSum.toModule k (Λ →+ ℤ) M (fun wt => φ wt ∘ₗ (weightSpace q R M wt).subtype)
      ((LinearEquiv.ofBijective (DirectSum.coeLinearMap (weightSpace q R M)) hint).symm x) =
      ψ x := by
  refine Submodule.iSup_induction _
    (motive := fun x => DirectSum.toModule k (Λ →+ ℤ) M
      (fun wt => φ wt ∘ₗ (weightSpace q R M wt).subtype)
      ((LinearEquiv.ofBijective (DirectSum.coeLinearMap (weightSpace q R M)) hint).symm x) =
      ψ x)
    (mem_iSup_weightSpace_of_K_root_smul hq hint.submodule_iSup_eq_top i hx)
    (fun wt y hy => ?_) (by simp) (fun y z hy hz => by rw [map_add, map_add, map_add, hy, hz])
  refine Submodule.iSup_induction _
    (motive := fun x => DirectSum.toModule k (Λ →+ ℤ) M
      (fun wt => φ wt ∘ₗ (weightSpace q R M wt).subtype)
      ((LinearEquiv.ofBijective (DirectSum.coeLinearMap (weightSpace q R M)) hint).symm x) =
      ψ x)
    hy (fun hwt z hz => ?_) (by simp) (fun y z hy hz => by rw [map_add, map_add, map_add, hy, hz])
  rw [toModule_comp_subtype_ofBijective_symm_apply _ hint φ wt hz, hφ wt hwt]

variable (q R M) in
/-- The endomorphism of a module over the quantum group that is given on the weight space of
each weight `wt` by the linear map `φ wt`, when the module is the direct sum of its weight
spaces; it is zero otherwise. -/
noncomputable def weightwise (φ : (Λ →+ ℤ) → M →ₗ[k] M) : Module.End k M := by
  classical
  exact
    if h : DirectSum.IsInternal (weightSpace q R M) then
      (DirectSum.toModule k (Λ →+ ℤ) M fun wt => φ wt ∘ₗ (weightSpace q R M wt).subtype) ∘ₗ
        (LinearEquiv.ofBijective (DirectSum.coeLinearMap (weightSpace q R M)) h).symm.toLinearMap
    else 0

/-- On a module that is the direct sum of its weight spaces, the endomorphism given by the
linear maps `φ wt` on the weight spaces has the value `φ wt x` at a vector `x` of weight `wt`. -/
theorem weightwise_apply_of_mem (hind : iSupIndep (weightSpace q R M))
    (hsup : ⨆ wt, weightSpace q R M wt = ⊤) (φ : (Λ →+ ℤ) → M →ₗ[k] M) {wt : Λ →+ ℤ} {x : M}
    (hx : x ∈ weightSpace q R M wt) : weightwise q R M φ x = φ wt x := by
  classical
  have h := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind hsup
  unfold weightwise
  rw [dif_pos h]
  exact toModule_comp_subtype_ofBijective_symm_apply _ h φ wt hx

/-- Let `q` be not a root of unity and let a module be the sum of its weight spaces.  The
endomorphism that is given on the weight space of weight `wt` by the linear map
`ψ (wt (root i) / d i)` has the value `ψ n x` at every vector `x` on which `K_i` acts as
`q_i ^ n`. -/
theorem weightwise_apply_of_K_root_smul (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q R M wt = ⊤) (i : I) (ψ : ℤ → M →ₗ[k] M) {n : ℤ} {x : M}
    (hx : K k q R (R.root i) • x = (((q ^ C.d i) ^ n : kˣ) : k) • x) :
    weightwise q R M (fun wt => ψ (wt (R.root i) / (C.d i : ℤ))) x = ψ n x := by
  have hd : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
  refine Submodule.iSup_induction _
    (motive := fun x => weightwise q R M (fun wt => ψ (wt (R.root i) / (C.d i : ℤ))) x = ψ n x)
    (mem_iSup_weightSpace_of_K_root_smul hq hsup i hx) (fun wt y hy => ?_) (by simp)
    (fun y z hy hz => by rw [map_add, map_add, hy, hz])
  refine Submodule.iSup_induction _
    (motive := fun x => weightwise q R M (fun wt => ψ (wt (R.root i) / (C.d i : ℤ))) x = ψ n x)
    hy (fun hwt z hz => ?_) (by simp) (fun y z hy hz => by rw [map_add, map_add, hy, hz])
  rw [weightwise_apply_of_mem (iSupIndep_weightSpace hq) hsup _ hz, hwt,
    Int.mul_ediv_cancel_left _ hd]

/-! ### Strings of an integrable module -/

/-- Let `q` be not a root of unity and let `M` be the sum of its weight spaces, with `E_i` and
`F_i` locally nilpotent.  Then `E_i`, `F_i`, `K_i` make `M` an integrable module of quantum
`sl₂` at the parameter `q_i`. -/
theorem isSl2_of_iSup_weightSpace (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q R M wt = ⊤) (i : I)
    (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) :
    Crystal.IsSl2 (q ^ C.d i) (toEnd q R M (E k q R i)) (toEnd q R M (F k q R i))
      (toEnd q R M (K k q R (R.root i))) where
  not_root := zpow_ne_one_of_not_root (zpow_ne_one_of_pow_ne_one hq) i
  weight_raise := (isQuantumSl2Triple q R M i).K_apply_E_apply
  weight_lower := (isQuantumSl2Triple q R M i).K_apply_F_apply
  comm := (isQuantumSl2Triple q R M i).E_apply_F_apply_sub
    (zpow_ne_one_of_not_root (zpow_ne_one_of_pow_ne_one hq) i)
  nilpotent_raise := exists_toEnd_pow_apply_eq_zero hE
  nilpotent_lower := exists_toEnd_pow_apply_eq_zero hF
  span_weight := by
    rw [eq_top_iff, ← hsup]
    refine iSup_le fun wt x hx => ?_
    rcases eq_or_ne x 0 with rfl | hx0
    · exact Submodule.zero_mem _
    obtain ⟨m, hm⟩ := dvd_weight_root (zpow_ne_one_of_pow_ne_one hq) i hE hF hx hx0
    refine Submodule.mem_iSup_of_mem m ?_
    rw [Module.End.mem_eigenspace_iff, toEnd_apply, hx (R.root i), hm, zpow_mul, zpow_natCast]

/-- **Induction along strings.**  Let `q` be not a root of unity and let `M` be the sum of its
weight spaces, with `E_i` and `F_i` locally nilpotent.  A property of vectors that holds for
`0`, is preserved by sums and holds for the vectors `F_i^(j) η` with `E_i η = 0`,
`K_i η = q_i ^ N η` and `j ≤ N` holds for every vector of `M`. -/
theorem string_induction_of_iSup_weightSpace (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q R M wt = ⊤) (i : I)
    (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) {P : M → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hstr : ∀ (N j : ℕ) (η : M), j ≤ N → E k q R i • η = 0 →
      K k q R (R.root i) • η = (((q ^ C.d i) ^ (N : ℤ) : kˣ) : k) • η →
      P (dividedPowerB (q ^ C.d i) (F k q R i) j • η)) (x : M) : P x := by
  have hS := isSl2_of_iSup_weightSpace hq hsup i hE hF
  refine Crystal.string_induction (q ^ C.d i) _ _ hS.bijective.2 h0 hadd (fun n u hu => ?_) x
  have h0' : P (Crystal.dividedPowerInt (q ^ C.d i) (toEnd q R M (F k q R i)) n 0) := by
    rw [map_zero]
    exact h0
  refine Submodule.iSup_induction _
    (motive := fun u => P (Crystal.dividedPowerInt (q ^ C.d i) (toEnd q R M (F k q R i)) n u))
    hu (fun m u hu => ?_) h0' (fun y z hy hz => by rw [map_add]; exact hadd _ _ hy hz)
  refine Submodule.iSup_induction _
    (motive := fun u => P (Crystal.dividedPowerInt (q ^ C.d i) (toEnd q R M (F k q R i)) n u))
    hu (fun hnm u hu => ?_) h0' (fun y z hy hz => by rw [map_add]; exact hadd _ _ hy hz)
  have hK := Module.End.mem_eigenspace_iff.mp hu.2
  rw [toEnd_apply] at hK
  have h := hstr m n u hnm (LinearMap.mem_ker.mp hu.1)
    (by simp only [hK, zpow_natCast, Units.val_pow_eq_pow_val])
  rwa [dividedPower_smul_eq, dividedPower_eq_inv_smul,
    ← Crystal.dividedPowerInt_natCast] at h

/-! ### The string of a primitive vector of weight one -/

/-- If `q` is not a root of unity, `F_i` is locally nilpotent, `E_i η = 0` and `K_i η = q_i η`,
then `F_i F_i η = 0`: the string of `η` has length one. -/
theorem F_smul_F_smul_of_weight_one (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) {η : M} (hEη : E k q R i • η = 0)
    (hKη : K k q R (R.root i) • η = ((q ^ C.d i : kˣ) : k) • η) :
    F k q R i • F k q R i • η = 0 := by
  have h := (isQuantumSl2Triple q R M i).F_pow_succ_apply_eq_zero
    (zpow_ne_one_of_not_root (zpow_ne_one_of_pow_ne_one hq) i)
    (exists_toEnd_pow_apply_eq_zero hF) (l := 1) (u := η)
    (by rw [toEnd_apply, Nat.cast_one, zpow_one]; exact hKη) hEη
  rwa [pow_succ, pow_one, Module.End.mul_apply, toEnd_apply, toEnd_apply] at h

/-- If `q` is not a root of unity, `E_i η = 0` and `K_i η = q_i η`, then `E_i F_i η = η`. -/
theorem E_smul_F_smul_of_weight_one (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) {η : M}
    (hEη : E k q R i • η = 0) (hKη : K k q R (R.root i) • η = ((q ^ C.d i : kˣ) : k) • η) :
    E k q R i • F k q R i • η = η := by
  have h := (isQuantumSl2Triple q R M i).E_apply_F_apply_sub
    (zpow_ne_one_of_not_root (zpow_ne_one_of_pow_ne_one hq) i) 1 η
    (by rw [toEnd_apply, zpow_one]; exact hKη)
  rwa [toEnd_apply, toEnd_apply, toEnd_apply, toEnd_apply, hEη, smul_zero, sub_zero, qInt_one,
    one_smul] at h

/-- On the string of a primitive vector `η` of weight one the divided powers `F_i^(c)` with
`c ≥ 1` kill `F_i η`. -/
theorem dividedPower_F_smul_F_smul_of_weight_one (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) {η : M} (hEη : E k q R i • η = 0)
    (hKη : K k q R (R.root i) • η = ((q ^ C.d i : kˣ) : k) • η) (v : kˣ) {c : ℕ} (hc : 1 ≤ c) :
    dividedPowerB v (F k q R i) c • F k q R i • η = 0 := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hc
  rw [dividedPowerB, smul_assoc, pow_succ, mul_smul,
    F_smul_F_smul_of_weight_one hq i hF hEη hKη, smul_zero, smul_zero]

/-- On the string of a primitive vector `η` of weight one the divided powers `E_i^(b)` with
`b ≥ 2` kill `F_i η`. -/
theorem dividedPower_E_smul_F_smul_of_weight_one (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    {η : M} (hEη : E k q R i • η = 0)
    (hKη : K k q R (R.root i) • η = ((q ^ C.d i : kˣ) : k) • η) (v : kˣ) {b : ℕ} (hb : 2 ≤ b) :
    dividedPowerB v (E k q R i) b • F k q R i • η = 0 := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hb
  rw [dividedPowerB, smul_assoc, pow_add, mul_smul, pow_two, mul_smul,
    E_smul_F_smul_of_weight_one hq i hEη hKη, hEη, smul_zero, smul_zero]

/-- **A sum on the string of length one.**  Let `η` be a primitive vector of weight one
(`E_i η = 0`, `K_i η = q_i η`).  In a sum of multiples `s (a, c) F_i^(a) E_i^(β (a, c)) F_i^(c)`
over the pairs `(a, c)`, applied to `F_i η`, only the term of `(0, 0)` survives if
`β (0, 0) = 1` and `β (a, 0) ≥ 2` for `a ≥ 1`: the sum is `s (0, 0) η`. -/
theorem finsum_smul_F_smul_of_weight_one (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) {η : M} (hEη : E k q R i • η = 0)
    (hKη : K k q R (R.root i) • η = ((q ^ C.d i : kˣ) : k) • η) (v : kˣ) (s : ℕ × ℕ → k)
    (β : ℕ × ℕ → ℕ) (h0 : β (0, 0) = 1) (hβ : ∀ a : ℕ, 2 ≤ β (a + 1, 0)) :
    ∑ᶠ p : ℕ × ℕ, (s p • (dividedPowerB v (F k q R i) p.1 * dividedPowerB v (E k q R i) (β p) *
      dividedPowerB v (F k q R i) p.2)) • F k q R i • η = s (0, 0) • η := by
  rw [finsum_eq_single _ (0, 0) fun p hp => ?_]
  · rw [h0, dividedPower_zero, dividedPower_one, one_mul, mul_one, smul_assoc,
      E_smul_F_smul_of_weight_one hq i hEη hKη]
  · obtain ⟨a, c⟩ := p
    rw [smul_assoc, mul_smul, mul_smul]
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 :=
        Nat.exists_eq_succ_of_ne_zero fun h1 => hp (by rw [h1])
      rw [dividedPower_zero, one_smul,
        dividedPower_E_smul_F_smul_of_weight_one hq i hEη hKη v (hβ a), smul_zero, smul_zero]
    · rw [dividedPower_F_smul_F_smul_of_weight_one hq i hF hEη hKη v hc, smul_zero, smul_zero,
        smul_zero]

/-- Let `η` be a primitive vector of weight one.  A sum of multiples
`s (a, c) F_i^(a) E_i^(β (a, c)) F_i^(c)` over the pairs `(a, c)`, applied to `F_i η`, is zero if
`β (a, 0) ≥ 2` for all `a`. -/
theorem finsum_smul_F_smul_eq_zero_of_weight_one (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) {η : M} (hEη : E k q R i • η = 0)
    (hKη : K k q R (R.root i) • η = ((q ^ C.d i : kˣ) : k) • η) (v : kˣ) (s : ℕ × ℕ → k)
    (β : ℕ × ℕ → ℕ) (hβ : ∀ a : ℕ, 2 ≤ β (a, 0)) :
    ∑ᶠ p : ℕ × ℕ, (s p • (dividedPowerB v (F k q R i) p.1 * dividedPowerB v (E k q R i) (β p) *
      dividedPowerB v (F k q R i) p.2)) • F k q R i • η = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun p => ?_
  obtain ⟨a, c⟩ := p
  rw [smul_assoc, mul_smul, mul_smul]
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [dividedPower_zero, one_smul,
      dividedPower_E_smul_F_smul_of_weight_one hq i hEη hKη v (hβ a), smul_zero, smul_zero]
  · rw [dividedPower_F_smul_F_smul_of_weight_one hq i hF hEη hKη v hc, smul_zero, smul_zero,
      smul_zero]

end Uq

end QuantumGroup
