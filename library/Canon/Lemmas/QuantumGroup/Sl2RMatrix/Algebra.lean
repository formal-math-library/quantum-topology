import Canon.Lemmas.QuantumGroup.QBinomialTheorem
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Canon.Lemmas.QuantumGroup.QNumber
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Canon.Lemmas.QuantumGroup.Sl2Weyl
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

section

/-
The Yang–Baxter equation for the truncated `R`-matrix of quantum `sl₂`, in an abstract algebra.
-/

/-!
# The `R`-matrix of quantum `sl₂` in an abstract algebra

Let `A` be an algebra over a commutative ring `k` and `v` a unit of `k`.  This file proves the
Yang–Baxter equation for elements of `A` of the form `Θ * D`, where `Θ = ∑ c m • (E₁ ^ m * F₂ ^ m)`
is a truncated quasi-`R`-matrix and `D` is a Cartan twist, from the relations of quantum `sl₂`
alone.  No matrices occur: the elements `E`, `F`, `K`, `K⁻¹` live in an algebra `B` and are sent
to `A` by a family of algebra homomorphisms `φ i : B →ₐ[k] A` with commuting images, one for each
leg `i`.

## Main definitions

* `QuantumGroup.Sl2RMatrix.Rel v d E F K Kinv`: the relations of quantum `sl₂`, with the
  commutator in the form `E F - F E = d (K - K⁻¹)`.
* `QuantumGroup.Sl2RMatrix.CartanRel φ E F K Kinv D`: the relations of the Cartan twists
  `D i j` with the generators on the legs.
* `QuantumGroup.Sl2RMatrix.theta`, `QuantumGroup.Sl2RMatrix.rmat`: the elements `Θ` and `Θ * D`.

## Main results

* `QuantumGroup.Sl2RMatrix.Rel.E_mul_F_pow_succ`: the commutator of `E` with a power of `F`.
* `QuantumGroup.Sl2RMatrix.theta_mul_E`, `QuantumGroup.Sl2RMatrix.theta_mul_F`: the element `Θ`
  intertwines two coproducts of `E` and of `F`.
* `QuantumGroup.Sl2RMatrix.sum_add_pow_mul_pow`: the coproduct of `Θ`, from the quantum binomial
  theorem.
* `QuantumGroup.Sl2RMatrix.yangBaxter`: `R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂`.
* `QuantumGroup.Sl2RMatrix.theta_mul_theta`: a product of two elements `Θ` with coefficients
  that are inverse for the convolution is `1`.
-/

namespace QuantumGroup

namespace Sl2RMatrix

variable {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B]

/-- The relations of quantum `sl₂` for four elements `E`, `F`, `K`, `Kinv` of an algebra over a
commutative ring `k` with a unit `v`: `K` and `Kinv` are inverse to each other,
`K E = v² E K`, `K F = v⁻² F K` and `E F - F E = d (K - Kinv)`; the scalar `d` stands for
`1 / (v - v⁻¹)`. -/
structure Rel (v : kˣ) (d : k) (E F K Kinv : B) : Prop where
  K_mul_Kinv : K * Kinv = 1
  Kinv_mul_K : Kinv * K = 1
  K_mul_E : K * E = ((v : k) ^ 2) • (E * K)
  K_mul_F : K * F = (((v⁻¹ : kˣ) : k) ^ 2) • (F * K)
  comm : E * F - F * E = d • (K - Kinv)

namespace Rel

variable {v : kˣ} {d : k} {E F K Kinv : B}

/-- `v² v⁻² = 1` in the ring of scalars. -/
theorem sq_mul_inv_sq (v : kˣ) : (v : k) ^ 2 * ((v⁻¹ : kˣ) : k) ^ 2 = 1 := by
  rw [← mul_pow, Units.mul_inv, one_pow]

/-- `K⁻¹ E = v⁻² E K⁻¹`. -/
theorem Kinv_mul_E (h : Rel v d E F K Kinv) : Kinv * E = (((v⁻¹ : kˣ) : k) ^ 2) • (E * Kinv) := by
  have h1 : Kinv * (K * E) * Kinv = Kinv * (((v : k) ^ 2) • (E * K)) * Kinv := by rw [h.K_mul_E]
  rw [← mul_assoc, h.Kinv_mul_K, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc,
    h.K_mul_Kinv, mul_one] at h1
  rw [h1, smul_smul, mul_comm, sq_mul_inv_sq, one_smul]

/-- `K⁻¹ F = v² F K⁻¹`. -/
theorem Kinv_mul_F (h : Rel v d E F K Kinv) : Kinv * F = ((v : k) ^ 2) • (F * Kinv) := by
  have h1 : Kinv * (K * F) * Kinv = Kinv * ((((v⁻¹ : kˣ) : k) ^ 2) • (F * K)) * Kinv := by
    rw [h.K_mul_F]
  rw [← mul_assoc, h.Kinv_mul_K, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc,
    h.K_mul_Kinv, mul_one] at h1
  rw [h1, smul_smul, sq_mul_inv_sq, one_smul]

/-- The relations are symmetric under the exchange of `E` with `F` and of `K` with `K⁻¹`. -/
theorem swap (h : Rel v d E F K Kinv) : Rel v d F E Kinv K where
  K_mul_Kinv := h.Kinv_mul_K
  Kinv_mul_K := h.K_mul_Kinv
  K_mul_E := h.Kinv_mul_F
  K_mul_F := h.Kinv_mul_E
  comm := by
    have := h.comm
    rw [← neg_sub (E * F), this, ← smul_neg, neg_sub]

/-- The relations are preserved by homomorphisms of algebras. -/
theorem map {A : Type*} [Ring A] [Algebra k A] (f : B →ₐ[k] A) (h : Rel v d E F K Kinv) :
    Rel v d (f E) (f F) (f K) (f Kinv) where
  K_mul_Kinv := by rw [← map_mul, h.K_mul_Kinv, map_one]
  Kinv_mul_K := by rw [← map_mul, h.Kinv_mul_K, map_one]
  K_mul_E := by rw [← map_mul, h.K_mul_E, map_smul, map_mul]
  K_mul_F := by rw [← map_mul, h.K_mul_F, map_smul, map_mul]
  comm := by rw [← map_mul, ← map_mul, ← map_sub, h.comm, map_smul, map_sub]

/-- `K F ^ m = v ^ (-2 m) F ^ m K`. -/
theorem K_mul_F_pow (h : Rel v d E F K Kinv) (m : ℕ) :
    K * F ^ m = (((v⁻¹ : kˣ) : k) ^ (2 * m)) • (F ^ m * K) :=
  qcomm_pow_right v⁻¹ h.K_mul_F m

/-- `K⁻¹ F ^ m = v ^ (2 m) F ^ m K⁻¹`. -/
theorem Kinv_mul_F_pow (h : Rel v d E F K Kinv) (m : ℕ) :
    Kinv * F ^ m = ((v : k) ^ (2 * m)) • (F ^ m * Kinv) :=
  qcomm_pow_right v h.Kinv_mul_F m

/-- `K E ^ m = v ^ (2 m) E ^ m K`. -/
theorem K_mul_E_pow (h : Rel v d E F K Kinv) (m : ℕ) :
    K * E ^ m = ((v : k) ^ (2 * m)) • (E ^ m * K) :=
  qcomm_pow_right v h.K_mul_E m

/-- `K⁻¹ E ^ m = v ^ (-2 m) E ^ m K⁻¹`. -/
theorem Kinv_mul_E_pow (h : Rel v d E F K Kinv) (m : ℕ) :
    Kinv * E ^ m = (((v⁻¹ : kˣ) : k) ^ (2 * m)) • (E ^ m * Kinv) :=
  qcomm_pow_right v⁻¹ h.Kinv_mul_E m

/-- The identity `[m + 2] v ^ (-(m + 1)) = [m + 1] v ^ (-(m + 2)) + 1` for quantum integers. -/
theorem qInt_succ_mul_inv_pow (v : kˣ) (m : ℕ) :
    qInt v ((m : ℤ) + 1 + 1) * ((v⁻¹ : kˣ) : k) ^ (m + 1) =
      qInt v ((m : ℤ) + 1) * ((v⁻¹ : kˣ) : k) ^ (m + 2) + 1 := by
  have h1 := qInt_natCast_succ' v (m + 1)
  have e : ((v ^ ((m + 1 : ℕ) : ℤ) : kˣ) : k) * ((v⁻¹ : kˣ) : k) ^ (m + 1) = 1 := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val, ← mul_pow, Units.mul_inv, one_pow]
  push_cast at h1 e
  rw [h1]
  linear_combination e

/-- The identity `[m + 2] v ^ (m + 1) = [m + 1] v ^ (m + 2) + 1` for quantum integers. -/
theorem qInt_succ_mul_pow (v : kˣ) (m : ℕ) :
    qInt v ((m : ℤ) + 1 + 1) * (v : k) ^ (m + 1) =
      qInt v ((m : ℤ) + 1) * (v : k) ^ (m + 2) + 1 := by
  have h1 := qInt_natCast_succ v (m + 1)
  have e : ((v ^ (-((m + 1 : ℕ) : ℤ)) : kˣ) : k) * (v : k) ^ (m + 1) = 1 := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, ← mul_pow, Units.inv_mul,
      one_pow]
  push_cast at h1 e
  rw [h1]
  linear_combination e

/-- The commutator of `E` with a power of `F`:
`E F ^ (m + 1) - F ^ (m + 1) E = d [m + 1] F ^ m (v ^ (-m) K - v ^ m K⁻¹)`. -/
theorem E_mul_F_pow_succ (h : Rel v d E F K Kinv) (m : ℕ) :
    E * F ^ (m + 1) - F ^ (m + 1) * E =
      (d * qInt v ((m : ℤ) + 1)) •
        (F ^ m * ((((v⁻¹ : kˣ) : k) ^ m) • K - ((v : k) ^ m) • Kinv)) := by
  induction m with
  | zero => simp [h.comm]
  | succ m ih =>
    have key : E * F ^ (m + 1 + 1) - F ^ (m + 1 + 1) * E =
        (E * F ^ (m + 1) - F ^ (m + 1) * E) * F + F ^ (m + 1) * (E * F - F * E) := by
      rw [pow_succ F (m + 1)]
      noncomm_ring
    have e1 : ((((v⁻¹ : kˣ) : k) ^ m) • K - ((v : k) ^ m) • Kinv) * F =
        F * ((((v⁻¹ : kˣ) : k) ^ (m + 2)) • K - ((v : k) ^ (m + 2)) • Kinv) := by
      rw [sub_mul, smul_mul_assoc, smul_mul_assoc, h.K_mul_F, h.Kinv_mul_F, mul_sub,
        mul_smul_comm, mul_smul_comm, smul_smul, smul_smul, ← pow_add, ← pow_add]
    rw [key, ih, h.comm, smul_mul_assoc, mul_assoc, e1, ← mul_assoc, ← pow_succ]
    simp only [mul_sub, smul_sub, mul_smul_comm, smul_smul]
    have c1 := qInt_succ_mul_inv_pow v m
    have c2 := qInt_succ_mul_pow v m
    have a1 : d * qInt v (((m + 1 : ℕ) : ℤ) + 1) * ((v⁻¹ : kˣ) : k) ^ (m + 1) =
        d * qInt v ((m : ℤ) + 1) * ((v⁻¹ : kˣ) : k) ^ (m + 2) + d := by
      push_cast
      linear_combination d * c1
    have a2 : d * qInt v (((m + 1 : ℕ) : ℤ) + 1) * (v : k) ^ (m + 1) =
        d * qInt v ((m : ℤ) + 1) * (v : k) ^ (m + 2) + d := by
      push_cast
      linear_combination d * c2
    rw [a1, a2, add_smul, add_smul]
    abel

end Rel

section Theta

variable {A : Type*} [Ring A] [Algebra k A] {v : kˣ} {d : k}

/-- The truncated quasi-`R`-matrix `∑ c m • (e₁ ^ m * f₂ ^ m)` intertwines the two coproducts
`e₁ K₂⁻¹ + e₂` and `e₂ + K₂ e₁` of `E`, when `e₁` commutes with the second leg, `e₁ ^ (n + 1) = 0`
and the coefficients satisfy `c (m + 1) d [m + 1] = -v ^ (-m) c m`. -/
theorem sum_mul_E {e1 e2 f2 k2 k2' : A} (h2 : Rel v d e2 f2 k2 k2')
    (he : Commute e1 e2) (hf : Commute e1 f2) (hk : Commute e1 k2)
    (c : ℕ → k)
    (hc : ∀ m, c (m + 1) * (d * qInt v ((m : ℤ) + 1)) = -(((v⁻¹ : kˣ) : k) ^ m * c m))
    (n : ℕ) (hn : e1 ^ (n + 1) = 0) :
    (∑ m ∈ Finset.range (n + 1), c m • (e1 ^ m * f2 ^ m)) * (e1 * k2' + e2) =
      (e2 + k2 * e1) * ∑ m ∈ Finset.range (n + 1), c m • (e1 ^ m * f2 ^ m) := by
  set U : ℕ → A := fun m =>
    e1 ^ (m + 1) * f2 ^ m * (k2' - (((v⁻¹ : kˣ) : k) ^ (2 * m)) • k2) with hU
  have hT0 : ∀ m, (e1 ^ m * f2 ^ m) * (e1 * k2' + e2) - (e2 + k2 * e1) * (e1 ^ m * f2 ^ m) =
      U m - e1 ^ m * (e2 * f2 ^ m - f2 ^ m * e2) := by
    intro m
    have a1 : f2 ^ m * e1 = e1 * f2 ^ m := (hf.pow_right m).eq.symm
    have a2 : e2 * e1 ^ m = e1 ^ m * e2 := (he.pow_left m).eq.symm
    have a3 : k2 * e1 ^ (m + 1) = e1 ^ (m + 1) * k2 := (hk.pow_left (m + 1)).eq.symm
    have a4 := h2.K_mul_F_pow m
    calc (e1 ^ m * f2 ^ m) * (e1 * k2' + e2) - (e2 + k2 * e1) * (e1 ^ m * f2 ^ m)
        = e1 ^ m * (f2 ^ m * e1) * k2' + e1 ^ m * (f2 ^ m * e2) - (e2 * e1 ^ m) * f2 ^ m -
            k2 * (e1 * e1 ^ m) * f2 ^ m := by noncomm_ring
      _ = e1 ^ (m + 1) * f2 ^ m * k2' + e1 ^ m * (f2 ^ m * e2) - e1 ^ m * e2 * f2 ^ m -
            e1 ^ (m + 1) * (k2 * f2 ^ m) := by
          rw [a1, a2, ← pow_succ', a3, ← mul_assoc (e1 ^ m) e1, ← pow_succ]
          noncomm_ring
      _ = U m - e1 ^ m * (e2 * f2 ^ m - f2 ^ m * e2) := by
          rw [a4, hU]
          simp only [mul_sub, mul_smul_comm, mul_assoc]
          abel
  let G : ℕ → A := fun m => Nat.casesOn m 0 fun j => c j • U j
  have hT : ∀ m, c m • ((e1 ^ m * f2 ^ m) * (e1 * k2' + e2) -
      (e2 + k2 * e1) * (e1 ^ m * f2 ^ m)) = G (m + 1) - G m := by
    intro m
    rw [hT0]
    rcases m with _ | j
    · simp [G]
    · have hcj := hc j
      have hxy : (v : k) ^ j * ((v⁻¹ : kˣ) : k) ^ j = 1 := by
        rw [← mul_pow, Units.mul_inv, one_pow]
      have e1' : e1 ^ (j + 1) * (e2 * f2 ^ (j + 1) - f2 ^ (j + 1) * e2) =
          (-(d * qInt v ((j : ℤ) + 1) * (v : k) ^ j)) • U j := by
        rw [h2.E_mul_F_pow_succ j, hU]
        simp only [mul_smul_comm, mul_sub, smul_sub, smul_smul, mul_assoc]
        linear_combination (norm := module)
          (-(d * qInt v ((j : ℤ) + 1) * ((v⁻¹ : kˣ) : k) ^ j) * hxy) •
            (e1 ^ (j + 1) * (f2 ^ j * k2))
      have e2' : c (j + 1) * (d * qInt v ((j : ℤ) + 1) * (v : k) ^ j) = -c j := by
        linear_combination (v : k) ^ j * hcj - c j * hxy
      rw [e1']
      change c (j + 1) • (U (j + 1) - _) = c (j + 1) • U (j + 1) - c j • U j
      rw [smul_sub, smul_smul, mul_neg, e2', neg_neg]
  rw [← sub_eq_zero, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hsum : ∀ m ∈ Finset.range (n + 1),
      c m • (e1 ^ m * f2 ^ m) * (e1 * k2' + e2) - (e2 + k2 * e1) * c m • (e1 ^ m * f2 ^ m) =
        G (m + 1) - G m := by
    intro m _
    rw [← hT m, smul_mul_assoc, mul_smul_comm, smul_sub]
  rw [Finset.sum_congr rfl hsum, Finset.sum_range_sub]
  change c n • U n - 0 = 0
  rw [hU]
  simp only [hn, zero_mul, smul_zero, sub_zero]

/-- The truncated quasi-`R`-matrix `∑ c m • (e₁ ^ m * f₂ ^ m)` intertwines the two coproducts
`f₁ + f₂ K₁` and `f₂ K₁⁻¹ + f₁` of `F`, when `f₂` commutes with the first leg, `f₂ ^ (n + 1) = 0`
and the coefficients satisfy `c (m + 1) d [m + 1] = -v ^ (-m) c m`. -/
theorem sum_mul_F {e1 f1 k1 k1' f2 : A} (h1 : Rel v d e1 f1 k1 k1')
    (hf : Commute f2 f1) (he : Commute f2 e1) (hk' : Commute f2 k1')
    (c : ℕ → k)
    (hc : ∀ m, c (m + 1) * (d * qInt v ((m : ℤ) + 1)) = -(((v⁻¹ : kˣ) : k) ^ m * c m))
    (n : ℕ) (hn : f2 ^ (n + 1) = 0) :
    (∑ m ∈ Finset.range (n + 1), c m • (e1 ^ m * f2 ^ m)) * (f1 + f2 * k1) =
      (f2 * k1' + f1) * ∑ m ∈ Finset.range (n + 1), c m • (e1 ^ m * f2 ^ m) := by
  have key := sum_mul_E h1.swap hf he hk' c hc n hn
  have hs : ∀ m, f2 ^ m * e1 ^ m = e1 ^ m * f2 ^ m := fun m => (he.pow_pow m m).eq
  simp only [hs] at key
  rw [add_comm f1, key, hk'.eq, add_comm]

/-- The coproduct of the truncated quasi-`R`-matrix: if `y x = v² x y`, `z ^ (n + 1) = 0` and
the coefficients satisfy `c a c b = c (a + b) v ^ (a b) [a + b choose a]`, then
`∑ c m • ((x + y) ^ m * z ^ m) = ∑ (c a c b) • (x ^ a * y ^ b * z ^ (a + b))`. -/
theorem sum_add_pow_mul_pow {x y z : A} (hxy : y * x = ((v : k) ^ 2) • (x * y))
    (c : ℕ → k)
    (hadd : ∀ a b, c a * c b = c (a + b) * ((v : k) ^ (a * b) * qBinomial v (a + b) a))
    (n : ℕ) (hz : z ^ (n + 1) = 0) :
    ∑ m ∈ Finset.range (n + 1), c m • ((x + y) ^ m * z ^ m) =
      ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
        (c a * c b) • (x ^ a * y ^ b * z ^ (a + b)) := by
  have hcut : ∀ a ∈ Finset.range (n + 1),
      ∑ b ∈ Finset.range (n + 1), (c a * c b) • (x ^ a * y ^ b * z ^ (a + b)) =
        ∑ b ∈ Finset.range (n + 1 - a), (c a * c b) • (x ^ a * y ^ b * z ^ (a + b)) := by
    intro a _
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.sub_le _ _)) fun b _ hb => ?_
    rw [Finset.mem_range, not_lt] at hb
    have hab : a + b = (n + 1) + (a + b - (n + 1)) := by omega
    rw [hab, pow_add, hz, zero_mul, mul_zero, smul_zero]
  rw [Finset.sum_congr rfl hcut,
    ← Finset.sum_range_diag_flip (n + 1) fun a b => (c a * c b) • (x ^ a * y ^ b * z ^ (a + b))]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [add_pow_of_qcomm v hxy m, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have h1 := hadd s (m - s)
  rw [Nat.add_sub_cancel' hsm] at h1
  rw [smul_mul_assoc, smul_smul, Nat.add_sub_cancel' hsm, h1]

end Theta

section Family

variable {A : Type*} [Ring A] [Algebra k A] {ι : Type*}

/-- The relations between Cartan twists `D i j` and the generators `E`, `F`, `K`, `K⁻¹` placed
on the legs by the homomorphisms `φ i`: the twist is symmetric in its two legs, moving it past
`E` or `F` on one of its legs produces `K⁻¹` or `K` on the other leg, and it commutes with `K`
and `K⁻¹` on every leg, with all operators on the other legs and with the other twists. -/
structure CartanRel (φ : ι → B →ₐ[k] A) (E F K Kinv : B) (D : ι → ι → A) : Prop where
  symm : ∀ i j, D i j = D j i
  conj_E : ∀ i j, i ≠ j → D i j * φ i E = φ i E * φ j Kinv * D i j
  conj_F : ∀ i j, i ≠ j → D i j * φ i F = φ i F * φ j K * D i j
  comm_K : ∀ i j l, Commute (D i j) (φ l K)
  comm_Kinv : ∀ i j l, Commute (D i j) (φ l Kinv)
  comm_far : ∀ i j l, l ≠ i → l ≠ j → ∀ x, Commute (D i j) (φ l x)
  comm_D : ∀ i j i' j', Commute (D i j) (D i' j')

variable (φ : ι → B →ₐ[k] A) (E F : B) (D : ι → ι → A) (c : ℕ → k) (n : ℕ)

/-- The truncated quasi-`R`-matrix `Θ = ∑ c m • (E ^ m ⊗ F ^ m)` with `E` on the leg `i` and
`F` on the leg `j`, the sum running over `m ≤ n`. -/
def theta (i j : ι) : A :=
  ∑ m ∈ Finset.range (n + 1), c m • (φ i E ^ m * φ j F ^ m)

/-- The `R`-matrix `Θ D` on the legs `i` and `j`. -/
def rmat (i j : ι) : A :=
  theta φ E F c n i j * D i j

/-- The coproduct `∑ c m • ((E ⊗ 1 + K ⊗ E) ^ m ⊗ F ^ m)` of the quasi-`R`-matrix, with the
coproduct of `E` on the legs `i`, `j` and `F` on the leg `l`. -/
def thetaCoprod (K : B) (i j l : ι) : A :=
  ∑ m ∈ Finset.range (n + 1), c m • ((φ i E + φ i K * φ j E) ^ m * φ l F ^ m)

variable {φ E F D c n} {K Kinv : B} {v : kˣ} {d : k}

/-- The `R`-matrix intertwines the coproduct `E ⊗ 1 + K ⊗ E` with the opposite coproduct. -/
theorem rmat_mul_coprod (hrel : Rel v d E F K Kinv)
    (hφ : ∀ i j, i ≠ j → ∀ x y, Commute (φ i x) (φ j y))
    (hD : CartanRel φ E F K Kinv D)
    (hc : ∀ m, c (m + 1) * (d * qInt v ((m : ℤ) + 1)) = -(((v⁻¹ : kˣ) : k) ^ m * c m))
    (hE : E ^ (n + 1) = 0) {i j : ι} (hij : i ≠ j) :
    rmat φ E F D c n i j * (φ i E + φ i K * φ j E) =
      (φ j E + φ j K * φ i E) * rmat φ E F D c n i j := by
  have hD1 : D i j * (φ i E + φ i K * φ j E) = (φ i E * φ j Kinv + φ j E) * D i j := by
    have h1 := hD.conj_E i j hij
    have h2 := hD.conj_E j i hij.symm
    rw [hD.symm j i] at h2
    have h3 := (hD.comm_K i j i).eq
    have h4 : φ i K * φ j E * φ i Kinv = φ j E := by
      rw [(hφ i j hij K E).eq, mul_assoc, ← map_mul, hrel.K_mul_Kinv, map_one, mul_one]
    calc D i j * (φ i E + φ i K * φ j E)
        = D i j * φ i E + (D i j * φ i K) * φ j E := by rw [mul_add, mul_assoc]
      _ = φ i E * φ j Kinv * D i j + φ i K * (D i j * φ j E) := by
          rw [h1, h3, mul_assoc (φ i K)]
      _ = (φ i E * φ j Kinv + φ i K * φ j E * φ i Kinv) * D i j := by
          rw [h2, add_mul]
          simp only [mul_assoc]
      _ = (φ i E * φ j Kinv + φ j E) * D i j := by rw [h4]
  have hΘ := sum_mul_E (hrel.map (φ j)) (hφ i j hij E E) (hφ i j hij E F) (hφ i j hij E K) c hc n
    (by rw [← map_pow, hE, map_zero])
  unfold rmat theta
  rw [mul_assoc, hD1, ← mul_assoc, hΘ, mul_assoc]

/-- The product `R₁₃ R₂₃` is the coproduct of the quasi-`R`-matrix in its first leg, times
the two Cartan twists. -/
theorem rmat_mul_rmat (hrel : Rel v d E F K Kinv)
    (hφ : ∀ i j, i ≠ j → ∀ x y, Commute (φ i x) (φ j y))
    (hD : CartanRel φ E F K Kinv D)
    (hadd : ∀ a b, c a * c b = c (a + b) * ((v : k) ^ (a * b) * qBinomial v (a + b) a))
    (hF : F ^ (n + 1) = 0) {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    rmat φ E F D c n i l * rmat φ E F D c n j l =
      thetaCoprod φ E F c n K i j l * (D i l * D j l) := by
  have hmove : D i l * theta φ E F c n j l =
      (∑ b ∈ Finset.range (n + 1), c b • (φ j E ^ b * (φ l F ^ b * φ i K ^ b))) * D i l := by
    unfold theta
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    have s1 : Commute (D i l) (φ j E ^ b) := (hD.comm_far i l j hij.symm hjl E).pow_right b
    have s2 : SemiconjBy (D i l) (φ l F ^ b) ((φ l F * φ i K) ^ b) := by
      have h := hD.conj_F l i hil.symm
      rw [hD.symm l i] at h
      exact SemiconjBy.pow_right h b
    have s3 : (φ l F * φ i K) ^ b = φ l F ^ b * φ i K ^ b := (hφ l i hil.symm F K).mul_pow b
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    calc D i l * (φ j E ^ b * φ l F ^ b) = (D i l * φ j E ^ b) * φ l F ^ b := by rw [mul_assoc]
      _ = φ j E ^ b * (D i l * φ l F ^ b) := by rw [s1.eq, mul_assoc]
      _ = φ j E ^ b * (φ l F ^ b * φ i K ^ b) * D i l := by rw [s2.eq, s3, ← mul_assoc]
  have hterm : ∀ a b : ℕ, φ i E ^ a * φ l F ^ a * (φ j E ^ b * (φ l F ^ b * φ i K ^ b)) =
      φ i E ^ a * (φ i K * φ j E) ^ b * φ l F ^ (a + b) := by
    intro a b
    have c1 : φ l F ^ a * φ j E ^ b = φ j E ^ b * φ l F ^ a :=
      ((hφ l j hjl.symm F E).pow_pow a b).eq
    have c2 : φ l F ^ (a + b) * φ i K ^ b = φ i K ^ b * φ l F ^ (a + b) :=
      ((hφ l i hil.symm F K).pow_pow (a + b) b).eq
    have c3 : φ j E ^ b * φ i K ^ b = φ i K ^ b * φ j E ^ b :=
      ((hφ j i hij.symm E K).pow_pow b b).eq
    calc φ i E ^ a * φ l F ^ a * (φ j E ^ b * (φ l F ^ b * φ i K ^ b))
        = φ i E ^ a * (φ l F ^ a * φ j E ^ b) * (φ l F ^ b * φ i K ^ b) := by
          simp only [mul_assoc]
      _ = φ i E ^ a * φ j E ^ b * (φ l F ^ (a + b) * φ i K ^ b) := by
          rw [c1, pow_add]
          simp only [mul_assoc]
      _ = φ i E ^ a * (φ j E ^ b * φ i K ^ b) * φ l F ^ (a + b) := by
          rw [c2]
          simp only [mul_assoc]
      _ = φ i E ^ a * (φ i K * φ j E) ^ b * φ l F ^ (a + b) := by
          rw [c3, (hφ i j hij K E).mul_pow]
  have hxy : (φ i K * φ j E) * φ i E = ((v : k) ^ 2) • (φ i E * (φ i K * φ j E)) := by
    rw [mul_assoc, ← (hφ i j hij E E).eq, ← mul_assoc, (hrel.map (φ i)).K_mul_E, smul_mul_assoc,
      mul_assoc]
  have hC := sum_add_pow_mul_pow (v := v) hxy c hadd n
    (show φ l F ^ (n + 1) = 0 by rw [← map_pow, hF, map_zero])
  unfold rmat thetaCoprod
  rw [hC]
  calc theta φ E F c n i l * D i l * (theta φ E F c n j l * D j l)
      = theta φ E F c n i l * (D i l * theta φ E F c n j l) * D j l := by simp only [mul_assoc]
    _ = theta φ E F c n i l *
          (∑ b ∈ Finset.range (n + 1), c b • (φ j E ^ b * (φ l F ^ b * φ i K ^ b))) *
            (D i l * D j l) := by
        rw [hmove]
        simp only [mul_assoc]
    _ = _ := by
        congr 1
        unfold theta
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [smul_mul_smul_comm, hterm]

/-- The quasi-`R`-matrix on the legs `i`, `j` commutes with every operator on a third leg. -/
theorem theta_commute_far (hφ : ∀ i j, i ≠ j → ∀ x y, Commute (φ i x) (φ j y))
    {i j l : ι} (hil : i ≠ l) (hjl : j ≠ l) (x : B) :
    Commute (theta φ E F c n i j) (φ l x) := by
  unfold theta
  exact Commute.sum_left _ _ _ fun m _ =>
    (((hφ i l hil E x).pow_left m).mul_left ((hφ j l hjl F x).pow_left m)).smul_left (c m)

/-- The `R`-matrix on the legs `i`, `j` commutes with every operator on a third leg. -/
theorem rmat_commute_far (hφ : ∀ i j, i ≠ j → ∀ x y, Commute (φ i x) (φ j y))
    (hD : CartanRel φ E F K Kinv D) {i j l : ι} (hil : i ≠ l) (hjl : j ≠ l) (x : B) :
    Commute (rmat φ E F D c n i j) (φ l x) :=
  (theta_commute_far hφ hil hjl x).mul_left (hD.comm_far i j l hil.symm hjl.symm x)

/-- The `R`-matrix on the legs `i`, `j` commutes with the product of the Cartan twists that
join these two legs to a third one. -/
theorem rmat_commute_cartan (hrel : Rel v d E F K Kinv)
    (hφ : ∀ i j, i ≠ j → ∀ x y, Commute (φ i x) (φ j y))
    (hD : CartanRel φ E F K Kinv D) {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    Commute (rmat φ E F D c n i j) (D i l * D j l) := by
  have hKK : Commute (φ l Kinv) (φ l K) := by
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, hrel.Kinv_mul_K, hrel.K_mul_Kinv]
  have hterm : ∀ m, Commute (D i l * D j l) (φ i E ^ m * φ j F ^ m) := by
    intro m
    have s1 : SemiconjBy (D i l) (φ i E ^ m) ((φ i E * φ l Kinv) ^ m) :=
      SemiconjBy.pow_right (hD.conj_E i l hil) m
    have s2 : SemiconjBy (D j l) (φ j F ^ m) ((φ j F * φ l K) ^ m) :=
      SemiconjBy.pow_right (hD.conj_F j l hjl) m
    have s3 : Commute (D j l) (φ i E ^ m) := (hD.comm_far j l i hij hil E).pow_right m
    have s4 : Commute (D i l) ((φ j F * φ l K) ^ m) :=
      ((hD.comm_far i l j hij.symm hjl F).mul_right (hD.comm_K i l l)).pow_right m
    have t1 : φ l Kinv ^ m * φ j F ^ m = φ j F ^ m * φ l Kinv ^ m :=
      ((hφ l j hjl.symm Kinv F).pow_pow m m).eq
    have t2 : φ l Kinv ^ m * φ l K ^ m = 1 := by
      rw [← hKK.mul_pow, ← map_mul, hrel.Kinv_mul_K, map_one, one_pow]
    have s5 : (φ i E * φ l Kinv) ^ m * (φ j F * φ l K) ^ m = φ i E ^ m * φ j F ^ m := by
      rw [(hφ i l hil E Kinv).mul_pow, (hφ j l hjl F K).mul_pow]
      calc φ i E ^ m * φ l Kinv ^ m * (φ j F ^ m * φ l K ^ m)
          = φ i E ^ m * (φ l Kinv ^ m * φ j F ^ m) * φ l K ^ m := by simp only [mul_assoc]
        _ = φ i E ^ m * φ j F ^ m * (φ l Kinv ^ m * φ l K ^ m) := by
            rw [t1]
            simp only [mul_assoc]
        _ = φ i E ^ m * φ j F ^ m := by rw [t2, mul_one]
    calc D i l * D j l * (φ i E ^ m * φ j F ^ m)
        = D i l * (D j l * φ i E ^ m) * φ j F ^ m := by simp only [mul_assoc]
      _ = (D i l * φ i E ^ m) * (D j l * φ j F ^ m) := by
          rw [s3.eq]
          simp only [mul_assoc]
      _ = (φ i E * φ l Kinv) ^ m * (D i l * (φ j F * φ l K) ^ m) * D j l := by
          rw [s1.eq, s2.eq]
          simp only [mul_assoc]
      _ = (φ i E * φ l Kinv) ^ m * (φ j F * φ l K) ^ m * (D i l * D j l) := by
          rw [s4.eq]
          simp only [mul_assoc]
      _ = φ i E ^ m * φ j F ^ m * (D i l * D j l) := by rw [s5]
  have hΘ : Commute (D i l * D j l) (theta φ E F c n i j) := by
    unfold theta
    exact Commute.sum_right _ _ _ fun m _ => (hterm m).smul_right (c m)
  have hDD : Commute (D i l * D j l) (D i j) :=
    (hD.comm_D i l i j).mul_left (hD.comm_D j l i j)
  exact (hΘ.mul_right hDD).symm

/-- **The Yang–Baxter equation** `R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂` for the `R`-matrix `Θ D` of quantum
`sl₂` on three different legs.  The coefficients of `Θ` satisfy the recursion
`c (m + 1) d [m + 1] = -v ^ (-m) c m` and the addition law
`c a c b = c (a + b) v ^ (a b) [a + b choose a]`, and `E` and `F` are nilpotent of order
`n + 1`. -/
theorem yangBaxter (hrel : Rel v d E F K Kinv)
    (hφ : ∀ i j, i ≠ j → ∀ x y, Commute (φ i x) (φ j y))
    (hD : CartanRel φ E F K Kinv D)
    (hc : ∀ m, c (m + 1) * (d * qInt v ((m : ℤ) + 1)) = -(((v⁻¹ : kˣ) : k) ^ m * c m))
    (hadd : ∀ a b, c a * c b = c (a + b) * ((v : k) ^ (a * b) * qBinomial v (a + b) a))
    (hE : E ^ (n + 1) = 0) (hF : F ^ (n + 1) = 0)
    {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    rmat φ E F D c n i j * rmat φ E F D c n i l * rmat φ E F D c n j l =
      rmat φ E F D c n j l * rmat φ E F D c n i l * rmat φ E F D c n i j := by
  have h1 := rmat_mul_rmat (c := c) (n := n) hrel hφ hD hadd hF hij hil hjl
  have h2 := rmat_mul_rmat (c := c) (n := n) hrel hφ hD hadd hF hij.symm hjl hil
  have h3 : rmat φ E F D c n i j * thetaCoprod φ E F c n K i j l =
      thetaCoprod φ E F c n K j i l * rmat φ E F D c n i j := by
    unfold thetaCoprod
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    have s1 : SemiconjBy (rmat φ E F D c n i j) ((φ i E + φ i K * φ j E) ^ m)
        ((φ j E + φ j K * φ i E) ^ m) :=
      SemiconjBy.pow_right (rmat_mul_coprod hrel hφ hD hc hE hij) m
    have s2 : Commute (rmat φ E F D c n i j) (φ l F ^ m) :=
      (rmat_commute_far hφ hD hil hjl F).pow_right m
    rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, s1.eq, mul_assoc, s2.eq, mul_assoc]
  have h4 := rmat_commute_cartan (c := c) (n := n) hrel hφ hD hij hil hjl
  calc rmat φ E F D c n i j * rmat φ E F D c n i l * rmat φ E F D c n j l
      = rmat φ E F D c n i j * (thetaCoprod φ E F c n K i j l * (D i l * D j l)) := by
        rw [mul_assoc, h1]
    _ = thetaCoprod φ E F c n K j i l * (rmat φ E F D c n i j * (D i l * D j l)) := by
        rw [← mul_assoc, h3, mul_assoc]
    _ = thetaCoprod φ E F c n K j i l * (D j l * D i l) * rmat φ E F D c n i j := by
        rw [h4.eq, (hD.comm_D i l j l).eq]
        simp only [mul_assoc]
    _ = rmat φ E F D c n j l * rmat φ E F D c n i l * rmat φ E F D c n i j := by rw [h2]

/-- The `R`-matrix intertwines the coproduct `F ⊗ K⁻¹ + 1 ⊗ F` with the opposite coproduct. -/
theorem rmat_mul_coprod_F (hrel : Rel v d E F K Kinv)
    (hφ : ∀ i j, i ≠ j → ∀ x y, Commute (φ i x) (φ j y))
    (hD : CartanRel φ E F K Kinv D)
    (hc : ∀ m, c (m + 1) * (d * qInt v ((m : ℤ) + 1)) = -(((v⁻¹ : kˣ) : k) ^ m * c m))
    (hF : F ^ (n + 1) = 0) {i j : ι} (hij : i ≠ j) :
    rmat φ E F D c n i j * (φ i F * φ j Kinv + φ j F) =
      (φ j F * φ i Kinv + φ i F) * rmat φ E F D c n i j := by
  have hD1 : D i j * (φ i F * φ j Kinv + φ j F) = (φ i F + φ j F * φ i K) * D i j := by
    have h1 := hD.conj_F i j hij
    have h2 := hD.conj_F j i hij.symm
    rw [hD.symm j i] at h2
    have h3 := (hD.comm_Kinv i j j).eq
    have h4 : φ j K * φ j Kinv = 1 := by rw [← map_mul, hrel.K_mul_Kinv, map_one]
    calc D i j * (φ i F * φ j Kinv + φ j F)
        = (D i j * φ i F) * φ j Kinv + D i j * φ j F := by rw [mul_add, mul_assoc]
      _ = φ i F * (φ j K * (D i j * φ j Kinv)) + φ j F * φ i K * D i j := by
          rw [h1, h2]
          simp only [mul_assoc]
      _ = φ i F * ((φ j K * φ j Kinv) * D i j) + φ j F * φ i K * D i j := by
          rw [h3]
          simp only [mul_assoc]
      _ = (φ i F + φ j F * φ i K) * D i j := by rw [h4, one_mul, add_mul]
  have hΘ := sum_mul_F (hrel.map (φ i)) (hφ j i hij.symm F F) (hφ j i hij.symm F E)
    (hφ j i hij.symm F Kinv) c hc n (show φ j F ^ (n + 1) = 0 by rw [← map_pow, hF, map_zero])
  unfold rmat theta
  rw [mul_assoc, hD1, ← mul_assoc, hΘ, mul_assoc]

/-- Two quasi-`R`-matrices on the same legs whose coefficient sequences are inverse to each
other for the convolution product multiply to `1`. -/
theorem theta_mul_theta (hφ : ∀ i j, i ≠ j → ∀ x y, Commute (φ i x) (φ j y)) (c' : ℕ → k)
    (hcc : ∀ m, m ≤ n →
      ∑ s ∈ Finset.range (m + 1), c s * c' (m - s) = if m = 0 then 1 else 0)
    (hE : E ^ (n + 1) = 0) {i j : ι} (hij : i ≠ j) :
    theta φ E F c n i j * theta φ E F c' n i j = 1 := by
  unfold theta
  rw [Finset.sum_mul_sum]
  have hterm : ∀ a b : ℕ, c a • (φ i E ^ a * φ j F ^ a) * c' b • (φ i E ^ b * φ j F ^ b) =
      (c a * c' b) • (φ i E ^ (a + b) * φ j F ^ (a + b)) := by
    intro a b
    have c1 : φ j F ^ a * φ i E ^ b = φ i E ^ b * φ j F ^ a :=
      ((hφ j i hij.symm F E).pow_pow a b).eq
    rw [smul_mul_smul_comm, pow_add, pow_add]
    congr 1
    calc φ i E ^ a * φ j F ^ a * (φ i E ^ b * φ j F ^ b)
        = φ i E ^ a * (φ j F ^ a * φ i E ^ b) * φ j F ^ b := by simp only [mul_assoc]
      _ = φ i E ^ a * φ i E ^ b * (φ j F ^ a * φ j F ^ b) := by
          rw [c1]
          simp only [mul_assoc]
  have hcut : ∀ a ∈ Finset.range (n + 1),
      ∑ b ∈ Finset.range (n + 1), c a • (φ i E ^ a * φ j F ^ a) * c' b • (φ i E ^ b * φ j F ^ b) =
        ∑ b ∈ Finset.range (n + 1 - a), (c a * c' b) • (φ i E ^ (a + b) * φ j F ^ (a + b)) := by
    intro a _
    rw [Finset.sum_congr rfl fun b _ => hterm a b]
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.sub_le _ _)) fun b _ hb => ?_
    rw [Finset.mem_range, not_lt] at hb
    have hab : a + b = (n + 1) + (a + b - (n + 1)) := by omega
    have hz : φ i E ^ (a + b) = 0 := by
      rw [hab, pow_add, ← map_pow, hE, map_zero, zero_mul]
    rw [hz, zero_mul, smul_zero]
  rw [Finset.sum_congr rfl hcut,
    ← Finset.sum_range_diag_flip (n + 1)
      fun a b => (c a * c' b) • (φ i E ^ (a + b) * φ j F ^ (a + b))]
  have hinner : ∀ m ∈ Finset.range (n + 1),
      ∑ s ∈ Finset.range (m + 1),
        (c s * c' (m - s)) • (φ i E ^ (s + (m - s)) * φ j F ^ (s + (m - s))) =
      (if m = 0 then (1 : k) else 0) • (φ i E ^ m * φ j F ^ m) := by
    intro m hm
    rw [← hcc m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)), Finset.sum_smul]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]
  rw [Finset.sum_congr rfl hinner, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm
    rw [if_neg hm, zero_smul]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h

end Family

end Sl2RMatrix

end QuantumGroup


end

section

/-
The generic unit: transfer of identities from the fraction field of `ℤ[T;T⁻¹]`.
-/

/-!
# The generic unit

Every unit `v` of a commutative ring `k` is the image of the variable `T` of the ring
`ℤ[T;T⁻¹]` of Laurent polynomials under a unique homomorphism of rings.  Identities between
Laurent polynomials in `v` with integer coefficients can therefore be proved in the fraction
field of `ℤ[T;T⁻¹]`, where the quantum integers `[m]` with `m ≠ 0` and `v - v⁻¹` are invertible.

## Main definitions

* `QuantumGroup.Sl2RMatrix.genericUnit`: the unit `T` of `ℤ[T;T⁻¹]`.
* `QuantumGroup.Sl2RMatrix.evalHom v`: the homomorphism `ℤ[T;T⁻¹] → k` with `T ↦ v`.
* `QuantumGroup.Sl2RMatrix.fieldUnit`: the image of `T` in the fraction field of `ℤ[T;T⁻¹]`.

## Main results

* `QuantumGroup.Sl2RMatrix.qFactorial_fieldUnit_ne_zero`,
  `QuantumGroup.Sl2RMatrix.fieldUnit_sub_inv_ne_zero`: the quantum factorials and `v - v⁻¹` do
  not vanish at the generic unit.
-/

open LaurentPolynomial

namespace QuantumGroup

namespace Sl2RMatrix

/-- The unit `T` of the ring `ℤ[T;T⁻¹]` of Laurent polynomials. -/
noncomputable def genericUnit : (LaurentPolynomial ℤ)ˣ where
  val := T 1
  inv := T (-1)
  val_inv := by rw [← T_add]; exact T_zero
  inv_val := by rw [← T_add]; exact T_zero

/-- The homomorphism of rings `ℤ[T;T⁻¹] → k` that sends `T` to the unit `v`. -/
noncomputable def evalHom {k : Type*} [CommRing k] (v : kˣ) : LaurentPolynomial ℤ →+* k :=
  LaurentPolynomial.eval₂ (Int.castRingHom k) v

/-- The homomorphism `evalHom v` sends the generic unit to `v`. -/
theorem map_evalHom_genericUnit {k : Type*} [CommRing k] (v : kˣ) :
    Units.map (evalHom v : LaurentPolynomial ℤ →* k) genericUnit = v := by
  ext
  change LaurentPolynomial.eval₂ (Int.castRingHom k) v (T 1) = v
  rw [eval₂_T, zpow_one]

/-- The image of the generic unit in the fraction field of `ℤ[T;T⁻¹]`. -/
noncomputable def fieldUnit : (FractionRing (LaurentPolynomial ℤ))ˣ :=
  Units.map (algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ)) :
    LaurentPolynomial ℤ →* FractionRing (LaurentPolynomial ℤ)) genericUnit

/-- The quantum integers `[m + 1]` do not vanish at the generic unit. -/
theorem qInt_genericUnit_ne_zero (m : ℕ) : qInt genericUnit ((m : ℤ) + 1) ≠ 0 := by
  intro h
  have h1 := congrArg (evalHom (1 : ℤˣ)) h
  rw [map_qInt, map_zero, map_evalHom_genericUnit, qInt_one_unit] at h1
  have h2 : (m : ℤ) + 1 = 0 := by
    simpa using h1
  omega

/-- The quantum factorials do not vanish at the generic unit. -/
theorem qFactorial_genericUnit_ne_zero (m : ℕ) : qFactorial genericUnit m ≠ 0 := by
  unfold qFactorial
  exact Finset.prod_ne_zero_iff.mpr fun j _ => qInt_genericUnit_ne_zero j

/-- The quantum factorials do not vanish in the fraction field of `ℤ[T;T⁻¹]`. -/
theorem qFactorial_fieldUnit_ne_zero (m : ℕ) : qFactorial fieldUnit m ≠ 0 := by
  unfold fieldUnit
  rw [← map_qFactorial]
  exact fun h => qFactorial_genericUnit_ne_zero m
    (IsFractionRing.injective (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
      (by rw [h, map_zero]))

/-- `T - T⁻¹` does not vanish in `ℤ[T;T⁻¹]`. -/
theorem genericUnit_sub_inv_ne_zero :
    (genericUnit : LaurentPolynomial ℤ) - ((genericUnit⁻¹ : (LaurentPolynomial ℤ)ˣ) :
      LaurentPolynomial ℤ) ≠ 0 := by
  intro h
  have h1 := congrArg (evalHom (Units.mk0 (2 : ℚ) (by norm_num))) h
  have e1 : evalHom (Units.mk0 (2 : ℚ) (by norm_num)) (genericUnit : LaurentPolynomial ℤ) = 2 := by
    have := congrArg Units.val (map_evalHom_genericUnit (Units.mk0 (2 : ℚ) (by norm_num)))
    simpa using this
  have e2 : evalHom (Units.mk0 (2 : ℚ) (by norm_num))
      ((genericUnit⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = 2⁻¹ := by
    have := congrArg (fun u : ℚˣ => ((u⁻¹ : ℚˣ) : ℚ))
      (map_evalHom_genericUnit (Units.mk0 (2 : ℚ) (by norm_num)))
    simpa using this
  rw [map_sub, e1, e2, map_zero] at h1
  norm_num at h1

/-- `v - v⁻¹` does not vanish in the fraction field of `ℤ[T;T⁻¹]`. -/
theorem fieldUnit_sub_inv_ne_zero :
    (fieldUnit : FractionRing (LaurentPolynomial ℤ)) -
      ((fieldUnit⁻¹ : (FractionRing (LaurentPolynomial ℤ))ˣ) :
        FractionRing (LaurentPolynomial ℤ)) ≠ 0 := by
  intro h
  refine genericUnit_sub_inv_ne_zero
    (IsFractionRing.injective (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ)) ?_)
  rw [map_zero, map_sub]
  exact h

end Sl2RMatrix

end QuantumGroup


end

section

/-
The coefficients of the quasi-`R`-matrix of quantum `sl₂`.
-/

/-!
# The coefficients of the quasi-`R`-matrix of quantum `sl₂`

The quasi-`R`-matrix of quantum `sl₂` is the sum of the terms `c m • (E ^ m ⊗ F ^ m)` with
`c m = (-1) ^ m v ^ (-m (m - 1) / 2) (v - v⁻¹) ^ m / [m]!`.  This file proves the three
properties of the sequence `c` that the Yang–Baxter equation and the formula for the inverse
need: a recursion, an addition law, and the fact that the sequence obtained by replacing `v` by
`v⁻¹` is inverse to `c` for the convolution product.

## Main definitions

* `QuantumGroup.Sl2RMatrix.coeff v m`: the coefficient `c m`, over a field.

## Main results

* `QuantumGroup.Sl2RMatrix.sum_neg_one_pow_mul_qBinomial`:
  `∑ s, (-1) ^ s v ^ (-m s) [m + 1 choose s] = 0`, over any commutative ring.
* `QuantumGroup.Sl2RMatrix.coeff_succ`, `QuantumGroup.Sl2RMatrix.coeff_mul_coeff`,
  `QuantumGroup.Sl2RMatrix.sum_coeff_mul_coeff_inv`: the recursion, the addition law and the
  convolution inverse.
-/

namespace QuantumGroup

namespace Sl2RMatrix

/-- `(a + b choose 2) = (a choose 2) + (b choose 2) + a b`. -/
theorem choose_two_add (a b : ℕ) : (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, Nat.choose_succ_succ', ih, Nat.choose_succ_succ' b 1, Nat.choose_one_right,
      Nat.choose_one_right]
    ring

/-- `(m + 1 choose 2) = (m choose 2) + m`. -/
theorem choose_two_succ (m : ℕ) : (m + 1).choose 2 = m.choose 2 + m := by
  rw [choose_two_add]
  simp

/-- `2 (s choose 2) + s = s²`. -/
theorem two_mul_choose_two_add (s : ℕ) : 2 * s.choose 2 + s = s * s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [choose_two_succ]
    linarith

section Ring

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- The alternating sum `∑ s, (-1) ^ s v ^ (-m s) [m + 1 choose s]` vanishes. -/
theorem sum_neg_one_pow_mul_qBinomial (m : ℕ) :
    ∑ s ∈ Finset.range (m + 2),
      (-1 : R) ^ s * ((v⁻¹ : Rˣ) : R) ^ (m * s) * qBinomial v (m + 1) s = 0 := by
  set w : R := ((v⁻¹ : Rˣ) : R) with hw
  let g : ℕ → R := fun s => (-1) ^ s * w ^ ((m + 1) * s) * qBinomial v m s
  have hstep : ∀ s ∈ Finset.range (m + 1),
      (-1 : R) ^ (s + 1) * w ^ (m * (s + 1)) * qBinomial v (m + 1) (s + 1) = g (s + 1) - g s := by
    intro s hs
    obtain ⟨r, rfl⟩ : ∃ r, m = s + r :=
      ⟨m - s, by have := Finset.mem_range.mp hs; omega⟩
    have e1 : ((v ^ (-((s : ℤ) + 1)) : Rˣ) : R) = w ^ (s + 1) := by
      rw [show -((s : ℤ) + 1) = -((s + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
        ← inv_pow, Units.val_pow_eq_pow_val]
    have e2 : ((v ^ (((s + r : ℕ) : ℤ) - (s : ℤ)) : Rˣ) : R) * w ^ r = 1 := by
      rw [show ((s + r : ℕ) : ℤ) - (s : ℤ) = (r : ℤ) by push_cast; ring, zpow_natCast,
        Units.val_pow_eq_pow_val, ← mul_pow, Units.mul_inv, one_pow]
    rw [qBinomial_succ_succ, e1]
    simp only [g]
    linear_combination
      ((-1 : R) ^ (s + 1) * w ^ ((s + r + 1) * s) * qBinomial v (s + r) s) * e2
  rw [Finset.sum_range_succ', Finset.sum_congr rfl hstep, Finset.sum_range_sub]
  simp only [g]
  rw [qBinomial_eq_zero_of_lt v (Nat.lt_succ_self m)]
  simp

end Ring

section Field

variable {K : Type*} [Field K] (v : Kˣ)

/-- The coefficient `c m = (-1) ^ m v ^ (-m (m - 1) / 2) (v - v⁻¹) ^ m / [m]!` of
`E ^ m ⊗ F ^ m` in the quasi-`R`-matrix of quantum `sl₂`, over a field. -/
noncomputable def coeff (m : ℕ) : K :=
  (-1) ^ m * ((v⁻¹ : Kˣ) : K) ^ (m.choose 2) * ((v : K) - ((v⁻¹ : Kˣ) : K)) ^ m / qFactorial v m

/-- The coefficient of `E ^ 0 ⊗ F ^ 0` is `1`. -/
theorem coeff_zero : coeff v 0 = 1 := by
  simp [coeff]

/-- The recursion `c (m + 1) (v - v⁻¹)⁻¹ [m + 1] = -v ^ (-m) c m`. -/
theorem coeff_succ (hfac : ∀ m, qFactorial v m ≠ 0) (hd : (v : K) - ((v⁻¹ : Kˣ) : K) ≠ 0)
    (m : ℕ) :
    coeff v (m + 1) * (((v : K) - ((v⁻¹ : Kˣ) : K))⁻¹ * qInt v ((m : ℤ) + 1)) =
      -(((v⁻¹ : Kˣ) : K) ^ m * coeff v m) := by
  have h1 := hfac m
  have h2 : qInt v ((m : ℤ) + 1) ≠ 0 := by
    intro h
    exact hfac (m + 1) (by rw [qFactorial_succ, h, mul_zero])
  unfold coeff
  rw [qFactorial_succ, choose_two_succ]
  field_simp
  ring

/-- The addition law `c a c b = c (a + b) v ^ (a b) [a + b choose a]`. -/
theorem coeff_mul_coeff (hfac : ∀ m, qFactorial v m ≠ 0) (a b : ℕ) :
    coeff v a * coeff v b = coeff v (a + b) * ((v : K) ^ (a * b) * qBinomial v (a + b) a) := by
  have ha := hfac a
  have hb := hfac b
  have hab := hfac (a + b)
  have hbin : qBinomial v (a + b) a = qFactorial v (a + b) / (qFactorial v a * qFactorial v b) := by
    have h := qBinomial_eq_div v (Nat.le_add_right a b)
      (by rw [Nat.add_sub_cancel_left]; exact mul_ne_zero ha hb)
    rwa [Nat.add_sub_cancel_left] at h
  have hvw : (v : K) ^ (a * b) * ((v⁻¹ : Kˣ) : K) ^ (a * b) = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  unfold coeff
  rw [hbin, choose_two_add]
  field_simp
  linear_combination
    (-((-1 : K) ^ (a + b) * ((v⁻¹ : Kˣ) : K) ^ (a.choose 2 + b.choose 2) *
      ((v : K) - ((v⁻¹ : Kˣ) : K)) ^ (a + b))) * hvw

/-- The sequence of coefficients for `v⁻¹` is inverse to the sequence for `v` for the
convolution product. -/
theorem sum_coeff_mul_coeff_inv (hfac : ∀ m, qFactorial v m ≠ 0) (m : ℕ) :
    ∑ s ∈ Finset.range (m + 1), coeff v s * coeff v⁻¹ (m - s) = if m = 0 then 1 else 0 := by
  rcases m with _ | j
  · simp [coeff]
  · rw [if_neg (Nat.succ_ne_zero j)]
    have hterm : ∀ s ∈ Finset.range (j + 1 + 1), coeff v s * coeff v⁻¹ (j + 1 - s) =
        (((v : K) - ((v⁻¹ : Kˣ) : K)) ^ (j + 1) * (v : K) ^ ((j + 1).choose 2) /
          qFactorial v (j + 1)) *
          ((-1 : K) ^ s * ((v⁻¹ : Kˣ) : K) ^ (j * s) * qBinomial v (j + 1) s) := by
      intro s hs
      obtain ⟨r, hr⟩ : ∃ r, j + 1 = s + r :=
        ⟨j + 1 - s, by have := Finset.mem_range.mp hs; omega⟩
      have hsub : j + 1 - s = r := by omega
      have hjs : j * s = 2 * s.choose 2 + r * s := by
        have h1 := two_mul_choose_two_add s
        have h2 : (j + 1) * s = (s + r) * s := by rw [hr]
        nlinarith
      have hs0 := hfac s
      have hr0 := hfac r
      have hsr0 := hfac (s + r)
      have hbin : qBinomial v (s + r) s =
          qFactorial v (s + r) / (qFactorial v s * qFactorial v r) := by
        have h := qBinomial_eq_div v (Nat.le_add_right s r)
          (by rw [Nat.add_sub_cancel_left]; exact mul_ne_zero hs0 hr0)
        rwa [Nat.add_sub_cancel_left] at h
      have hvw : (v : K) ^ (s.choose 2 + s * r) * ((v⁻¹ : Kˣ) : K) ^ (s.choose 2 + s * r) = 1 := by
        rw [← mul_pow, Units.mul_inv, one_pow]
      rw [hsub, hjs, hr, hbin, choose_two_add]
      unfold coeff
      rw [qFactorial_inv, inv_inv]
      field_simp
      have hneg : (((v⁻¹ : Kˣ) : K) - (v : K)) ^ r =
          (-1) ^ r * ((v : K) - ((v⁻¹ : Kˣ) : K)) ^ r := by
        rw [← mul_pow]
        congr 1
        ring
      have h11 : (-1 : K) ^ r * (-1) ^ r = 1 := by
        rw [← mul_pow]
        simp
      rw [hneg]
      linear_combination
        (((v : K) - ((v⁻¹ : Kˣ) : K)) ^ (s + r) * ((v⁻¹ : Kˣ) : K) ^ s.choose 2 *
          (v : K) ^ r.choose 2) * h11 -
        (((v : K) - ((v⁻¹ : Kˣ) : K)) ^ (s + r) * ((v⁻¹ : Kˣ) : K) ^ s.choose 2 *
          (v : K) ^ r.choose 2) * hvw
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_neg_one_pow_mul_qBinomial, mul_zero]

end Field

end Sl2RMatrix

end QuantumGroup


end

section

/-
Matrices acting on one tensor factor of a tensor power, in the basis of labellings.
-/

/-!
# Operators on one factor of a tensor power, as matrices

Let `V` be a free module with a basis indexed by `I`.  The tensor power of `V` over a finite set
`ι` of sites has the basis `e_a = ⊗ e_{a l}` indexed by the labellings `a : ι → I`.  This file
gives, for a matrix `X` on `V` and a site `i`, the matrix of the operator that applies `X` to
the factor at `i` and the identity to the other factors.

## Main definitions

* `SiteMatrix.single i X`: the matrix of `X` acting at the site `i`.
* `SiteMatrix.singleHom i`: the same as a homomorphism of algebras.
* `SiteMatrix.permRows σ M`, `SiteMatrix.permConj σ M`: a matrix with its rows, or its rows and
  columns, reindexed by a permutation `σ` of the sites: the product with, and the conjugate by,
  the operator that permutes the tensor factors.

## Main results

* `SiteMatrix.single_mul`: `single i` is multiplicative.
* `SiteMatrix.single_mul_single_apply`: the entries of a product of operators at two
  different sites.
* `SiteMatrix.single_commute`: operators at different sites commute.
* `SiteMatrix.permRows_mul`, `SiteMatrix.mul_permRows`, `SiteMatrix.permConj_single`: the rules
  for moving a permutation of the factors through a product.
-/

namespace SiteMatrix

variable {ι I k : Type*}

/-- Two labellings that agree away from the site `i` and at `i` are equal. -/
theorem eq_of_agree {i : ι} {b a : ι → I} (h1 : ∀ l, l ≠ i → b l = a l) (h2 : b i = a i) :
    b = a := by
  funext l
  by_cases hl : l = i
  · rw [hl, h2]
  · exact h1 l hl

section Single

variable [Fintype ι] [DecidableEq ι] [DecidableEq I]

/-- The matrix, in the basis of labellings, of the operator that applies the matrix `X` to the
tensor factor at the site `i` and the identity to all other factors: the entry in row `b` and
column `a` is `X (b i) (a i)` when `b` and `a` agree away from `i`, and zero otherwise. -/
def single [Zero k] (i : ι) (X : Matrix I I k) : Matrix (ι → I) (ι → I) k :=
  Matrix.of fun b a => if ∀ l, l ≠ i → b l = a l then X (b i) (a i) else 0

/-- Entries of `single`. -/
theorem single_apply [Zero k] (i : ι) (X : Matrix I I k) (b a : ι → I) :
    single i X b a = if ∀ l, l ≠ i → b l = a l then X (b i) (a i) else 0 :=
  rfl

/-- `single i 1 = 1`. -/
theorem single_one [Zero k] [One k] (i : ι) : single i (1 : Matrix I I k) = 1 := by
  ext b a
  rw [single_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases hba : b = a
  · subst hba
    simp
  · rw [if_neg hba]
    split_ifs with h1 h2
    · exact absurd (eq_of_agree h1 h2) hba
    · rfl
    · rfl

/-- `single i` is additive. -/
theorem single_add [AddZeroClass k] (i : ι) (X Y : Matrix I I k) :
    single i (X + Y) = single i X + single i Y := by
  ext b a
  rw [Matrix.add_apply, single_apply, single_apply, single_apply, Matrix.add_apply]
  split_ifs <;> simp

/-- `single i 0 = 0`. -/
theorem single_zero [Zero k] (i : ι) : single i (0 : Matrix I I k) = 0 := by
  ext b a
  rw [single_apply]
  simp

/-- `single i` commutes with scalar multiplication. -/
theorem single_smul [MulZeroClass k] (i : ι) (r : k) (X : Matrix I I k) :
    single i (r • X) = r • single i X := by
  ext b a
  rw [Matrix.smul_apply, single_apply, single_apply, Matrix.smul_apply]
  split_ifs <;> simp

/-- An operator at one site that is diagonal is a diagonal matrix. -/
theorem single_diagonal [Zero k] (i : ι) (f : I → k) :
    single i (Matrix.diagonal f) = Matrix.diagonal fun a : ι → I => f (a i) := by
  ext b a
  rw [single_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases hba : b = a
  · subst hba
    simp
  · rw [if_neg hba]
    split_ifs with h1 h2
    · exact absurd (eq_of_agree h1 h2) hba
    · rfl
    · rfl

variable [Fintype I]

/-- A sum over the labellings that agree with `b` away from the site `i` is a sum over the
label at `i`. -/
theorem sum_agree_eq_sum_update {M : Type*} [AddCommMonoid M] (i : ι) (b : ι → I)
    (h : (ι → I) → M) :
    ∑ c : ι → I, (if ∀ l, l ≠ i → b l = c l then h c else 0) =
      ∑ x : I, h (Function.update b i x) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun x _ => Function.update b i x) ?_ ?_ ?_ ?_
  · intro x _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun l hl => (Function.update_of_ne hl x b).symm⟩
  · intro x _ y _ hxy
    have := congrFun hxy i
    rwa [Function.update_self, Function.update_self] at this
  · intro c hc
    rw [Finset.mem_filter] at hc
    refine ⟨c i, Finset.mem_univ _, ?_⟩
    funext l
    by_cases hl : l = i
    · subst hl
      rw [Function.update_self]
    · rw [Function.update_of_ne hl, hc.2 l hl]
  · intro x _
    rfl

/-- `single i` is multiplicative. -/
theorem single_mul [NonUnitalNonAssocSemiring k] (i : ι) (X Y : Matrix I I k) :
    single i (X * Y) = single i X * single i Y := by
  ext b a
  rw [Matrix.mul_apply]
  have h1 : ∀ c : ι → I, single i X b c * single i Y c a =
      if ∀ l, l ≠ i → b l = c l then X (b i) (c i) * single i Y c a else 0 := by
    intro c
    rw [single_apply i X]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun c _ => h1 c, sum_agree_eq_sum_update]
  simp only [Function.update_self, single_apply]
  by_cases hba : ∀ l, l ≠ i → b l = a l
  · rw [if_pos hba, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [if_pos]
    intro l hl
    rw [Function.update_of_ne hl, hba l hl]
  · rw [if_neg hba]
    refine (Finset.sum_eq_zero fun x _ => ?_).symm
    rw [if_neg, mul_zero]
    intro h
    exact hba fun l hl => by rw [← h l hl, Function.update_of_ne hl]

/-- The entries of the product of two operators acting at different sites. -/
theorem single_mul_single_apply [NonUnitalNonAssocSemiring k] {i j : ι} (hij : i ≠ j)
    (X Y : Matrix I I k) (b a : ι → I) :
    (single i X * single j Y) b a =
      if ∀ l, l ≠ i → l ≠ j → b l = a l then X (b i) (a i) * Y (b j) (a j) else 0 := by
  rw [Matrix.mul_apply]
  have h1 : ∀ c : ι → I, single i X b c * single j Y c a =
      if ∀ l, l ≠ i → b l = c l then X (b i) (c i) * single j Y c a else 0 := by
    intro c
    rw [single_apply i X]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun c _ => h1 c, sum_agree_eq_sum_update]
  simp only [Function.update_self, single_apply]
  rw [Finset.sum_eq_single (a i)]
  · rw [Function.update_of_ne hij.symm]
    by_cases hba : ∀ l, l ≠ i → l ≠ j → b l = a l
    · rw [if_pos hba, if_pos]
      intro l hl
      by_cases hli : l = i
      · rw [hli, Function.update_self]
      · rw [Function.update_of_ne hli, hba l hli hl]
    · rw [if_neg hba, if_neg, mul_zero]
      intro h
      exact hba fun l hli hlj => by rw [← h l hlj, Function.update_of_ne hli]
  · intro x _ hx
    rw [if_neg, mul_zero]
    intro h
    have := h i hij
    rw [Function.update_self] at this
    exact hx this
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Operators acting at different sites commute. -/
theorem single_commute [NonUnitalNonAssocCommSemiring k] {i j : ι} (hij : i ≠ j)
    (X Y : Matrix I I k) : Commute (single i X) (single j Y) := by
  ext b a
  rw [single_mul_single_apply hij, single_mul_single_apply hij.symm]
  by_cases h : ∀ l, l ≠ i → l ≠ j → b l = a l
  · rw [if_pos h, if_pos fun l hlj hli => h l hli hlj, mul_comm]
  · rw [if_neg h, if_neg fun h' => h fun l hli hlj => h' l hlj hli]

/-- The operator acting at the site `i`, as a homomorphism of algebras from the matrices on one
factor to the matrices on the tensor power. -/
def singleHom [CommSemiring k] (i : ι) : Matrix I I k →ₐ[k] Matrix (ι → I) (ι → I) k :=
  AlgHom.ofLinearMap
    { toFun := single i
      map_add' := single_add i
      map_smul' := single_smul i }
    (single_one i) (single_mul i)

/-- `singleHom i` is `single i`. -/
theorem singleHom_apply [CommSemiring k] (i : ι) (X : Matrix I I k) :
    singleHom i X = single i X :=
  rfl

end Single

section Perm

/-- Precomposition with a permutation of the sites, as a permutation of the labellings. -/
def relabel (σ : Equiv.Perm ι) : (ι → I) ≃ (ι → I) where
  toFun b := b ∘ σ
  invFun b := b ∘ σ.symm
  left_inv b := by
    funext l
    simp
  right_inv b := by
    funext l
    simp

/-- `relabel σ b = b ∘ σ`. -/
theorem relabel_apply (σ : Equiv.Perm ι) (b : ι → I) (l : ι) : relabel σ b l = b (σ l) :=
  rfl

/-- `(relabel σ).symm b = b ∘ σ⁻¹`. -/
theorem relabel_symm_apply (σ : Equiv.Perm ι) (b : ι → I) (l : ι) :
    (relabel σ).symm b l = b (σ.symm l) :=
  rfl

/-- The matrix `M` with its rows reindexed by the permutation `σ` of the sites: the product
`P M` of `M` with the matrix `P` of the operator that permutes the tensor factors by `σ`. -/
def permRows (σ : Equiv.Perm ι) (M : Matrix (ι → I) (ι → I) k) : Matrix (ι → I) (ι → I) k :=
  M.submatrix (relabel σ) id

/-- The matrix `M` with its rows and columns reindexed by the permutation `σ` of the sites: the
conjugate `P M P⁻¹` of `M` by the operator that permutes the tensor factors by `σ`. -/
def permConj (σ : Equiv.Perm ι) (M : Matrix (ι → I) (ι → I) k) : Matrix (ι → I) (ι → I) k :=
  M.submatrix (relabel σ).symm (relabel σ).symm

/-- Entries of `permRows`. -/
theorem permRows_apply (σ : Equiv.Perm ι) (M : Matrix (ι → I) (ι → I) k) (b a : ι → I) :
    permRows σ M b a = M (b ∘ σ) a :=
  rfl

/-- Entries of `permConj`. -/
theorem permConj_apply (σ : Equiv.Perm ι) (M : Matrix (ι → I) (ι → I) k) (b a : ι → I) :
    permConj σ M b a = M (b ∘ σ.symm) (a ∘ σ.symm) :=
  rfl

/-- Reindexing the rows twice. -/
theorem permRows_permRows (σ τ : Equiv.Perm ι) (M : Matrix (ι → I) (ι → I) k) :
    permRows σ (permRows τ M) = permRows (σ * τ) M := by
  ext b a
  rw [permRows_apply, permRows_apply, permRows_apply]
  rfl

/-- Conjugation by a permutation of the sites moves an operator at the site `i` to the site
`σ⁻¹ i`. -/
theorem permConj_single [Fintype ι] [DecidableEq ι] [DecidableEq I] [Zero k]
    (σ : Equiv.Perm ι) (i : ι) (X : Matrix I I k) :
    permConj σ (single i X) = single (σ.symm i) X := by
  ext b a
  rw [permConj_apply, single_apply, single_apply]
  simp only [Function.comp_apply]
  refine if_congr ⟨fun h l hl => ?_, fun h l hl => ?_⟩ rfl rfl
  · have := h (σ l) (fun hh => hl (by rw [← hh, Equiv.symm_apply_apply]))
    rwa [Equiv.symm_apply_apply] at this
  · exact h (σ.symm l) fun hh => hl (σ.symm.injective hh)

variable [Fintype ι] [DecidableEq ι] [Fintype I] [NonUnitalNonAssocSemiring k]

/-- `(P M) N = P (M N)`. -/
theorem permRows_mul (σ : Equiv.Perm ι) (M N : Matrix (ι → I) (ι → I) k) :
    permRows σ M * N = permRows σ (M * N) := by
  ext b a
  rw [permRows_apply, Matrix.mul_apply, Matrix.mul_apply]
  rfl

/-- `M (P N) = P ((P⁻¹ M P) N)`, with the conjugate written as `permConj σ M`. -/
theorem mul_permRows (σ : Equiv.Perm ι) (M N : Matrix (ι → I) (ι → I) k) :
    M * permRows σ N = permRows σ (permConj σ M * N) := by
  ext b a
  rw [permRows_apply, Matrix.mul_apply, Matrix.mul_apply]
  refine Fintype.sum_equiv (relabel σ) _ _ fun c => ?_
  have h1 : (b ∘ σ) ∘ σ.symm = b := by
    funext l
    simp
  have h2 : (relabel σ c) ∘ σ.symm = c := by
    funext l
    simp [relabel_apply]
  rw [permRows_apply, permConj_apply, h1, h2]
  rfl

/-- Conjugation by a permutation of the sites is multiplicative. -/
theorem permConj_mul (σ : Equiv.Perm ι) (M N : Matrix (ι → I) (ι → I) k) :
    permConj σ (M * N) = permConj σ M * permConj σ N := by
  unfold permConj
  rw [Matrix.submatrix_mul_equiv]

end Perm

end SiteMatrix


end

section

/-
Operators on tensor powers: adding a tensor factor and tracing out the last factor.
-/

/-!
# Adding and tracing out the last tensor factor

For operators on tensor powers of a free module, written as matrices indexed by labellings of
the sites, this file defines the operator `Y ⊗ 1` with one more tensor factor, the partial trace
over the last tensor factor, and the operator that acts on two tensor factors by a given matrix
on the tensor square.  These are the ingredients of the invariance of quantum traces of braids
under stabilisation.

## Main definitions

* `SiteMatrix.pair i j M`: the operator acting by `M` on the factors `i` and `j`.
* `SiteMatrix.extend Y`: the operator `Y ⊗ 1`.
* `SiteMatrix.ptraceLast Z`: the partial trace over the last factor.

## Main results

* `SiteMatrix.trace_extend_mul`: `tr ((Y ⊗ 1) Z) = tr (Y * ptraceLast Z)`.
* `SiteMatrix.ptraceLast_pair_mul_diagonal`: the partial trace of an operator on the two last
  factors whose matrix has a scalar partial trace.
-/

namespace SiteMatrix

variable {k : Type*} {I : Type*}

section Pair

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq I]

/-- The operator on a tensor power that acts on the tensor factors `i` and `j` by the matrix
`M` on the tensor square and by the identity on the other factors; an entry `M (c, d) (a, b)`
is the coefficient of `e_c ⊗ e_d` in the image of `e_a ⊗ e_b`. -/
def pair [Zero k] (i j : ι) (M : Matrix (I × I) (I × I) k) : Matrix (ι → I) (ι → I) k :=
  Matrix.of fun b a => if ∀ l, l ≠ i → l ≠ j → b l = a l then M (b i, b j) (a i, a j) else 0

/-- Entries of `pair`. -/
theorem pair_apply [Zero k] (i j : ι) (M : Matrix (I × I) (I × I) k) (b a : ι → I) :
    pair i j M b a = if ∀ l, l ≠ i → l ≠ j → b l = a l then M (b i, b j) (a i, a j) else 0 :=
  rfl

end Pair

section Extend

variable [Fintype I] [DecidableEq I] {m : ℕ}

/-- The operator `Y ⊗ 1` on the `(m + 1)`-st tensor power, for an operator `Y` on the `m`-th
tensor power: it acts by `Y` on the first `m` factors and by the identity on the last one. -/
def extend [Zero k] (Y : Matrix (Fin m → I) (Fin m → I) k) :
    Matrix (Fin (m + 1) → I) (Fin (m + 1) → I) k :=
  Matrix.of fun b a => if b (Fin.last m) = a (Fin.last m) then Y (Fin.init b) (Fin.init a) else 0

omit [Fintype I] in
/-- Entries of `extend`. -/
theorem extend_apply [Zero k] (Y : Matrix (Fin m → I) (Fin m → I) k) (b a : Fin (m + 1) → I) :
    extend Y b a = if b (Fin.last m) = a (Fin.last m) then Y (Fin.init b) (Fin.init a) else 0 :=
  rfl

omit [DecidableEq I] in
/-- A sum over the labellings of `m + 1` sites is a double sum over the labellings of the first
`m` sites and the labels of the last site. -/
theorem sum_snoc {M : Type*} [AddCommMonoid M] (g : (Fin (m + 1) → I) → M) :
    ∑ c : Fin (m + 1) → I, g c = ∑ c' : Fin m → I, ∑ x : I, g (Fin.snoc c' x) := by
  rw [← (Fin.snocEquiv fun _ : Fin (m + 1) => I).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  rfl

omit [Fintype I] in
/-- `extend 1 = 1`. -/
theorem extend_one [Zero k] [One k] :
    extend (1 : Matrix (Fin m → I) (Fin m → I) k) = 1 := by
  ext b a
  rw [extend_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases hba : b = a
  · subst hba
    simp
  · rw [if_neg hba]
    by_cases h1 : b (Fin.last m) = a (Fin.last m)
    · rw [if_pos h1, if_neg]
      intro h2
      apply hba
      rw [← Fin.snoc_init_self b, ← Fin.snoc_init_self a, h1, h2]
    · rw [if_neg h1]

/-- `extend` is multiplicative. -/
theorem extend_mul [NonUnitalNonAssocSemiring k] (X Y : Matrix (Fin m → I) (Fin m → I) k) :
    extend (X * Y) = extend X * extend Y := by
  ext b a
  have hR : (extend X * extend Y) b a =
      ∑ c' : Fin m → I, ∑ x : I, extend X b (Fin.snoc c' x) * extend Y (Fin.snoc c' x) a := by
    rw [Matrix.mul_apply, sum_snoc]
  rw [hR, extend_apply, Matrix.mul_apply]
  by_cases h : b (Fin.last m) = a (Fin.last m)
  · rw [if_pos h]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [Finset.sum_eq_single (a (Fin.last m))]
    · rw [extend_apply, extend_apply, Fin.snoc_last, Fin.init_snoc, if_pos h, if_pos rfl]
    · intro x _ hx
      rw [extend_apply, extend_apply, Fin.snoc_last, if_neg hx, mul_zero]
    · intro hx
      exact absurd (Finset.mem_univ _) hx
  · rw [if_neg h]
    symm
    refine Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun x _ => ?_
    rw [extend_apply, extend_apply, Fin.snoc_last]
    by_cases h1 : b (Fin.last m) = x
    · rw [if_neg (fun h2 : x = a (Fin.last m) => h (h1.trans h2)), mul_zero]
    · rw [if_neg h1, zero_mul]

omit [Fintype I] in
/-- `extend` commutes with scalar multiplication. -/
theorem extend_smul [MulZeroClass k] (r : k) (Y : Matrix (Fin m → I) (Fin m → I) k) :
    extend (r • Y) = r • extend Y := by
  ext b a
  rw [Matrix.smul_apply, extend_apply, extend_apply, Matrix.smul_apply]
  split_ifs <;> simp

/-- `extend` as a homomorphism of monoids. -/
def extendHom [Semiring k] :
    Matrix (Fin m → I) (Fin m → I) k →* Matrix (Fin (m + 1) → I) (Fin (m + 1) → I) k where
  toFun := extend
  map_one' := extend_one
  map_mul' := extend_mul

omit [Fintype I] in
/-- `extend` of an operator on two factors is the operator on the same two factors. -/
theorem extend_pair [Zero k] (i j : Fin m) (M : Matrix (I × I) (I × I) k) :
    extend (pair i j M) = pair i.castSucc j.castSucc M := by
  ext b a
  rw [extend_apply, pair_apply, pair_apply]
  by_cases h : ∀ l : Fin (m + 1), l ≠ i.castSucc → l ≠ j.castSucc → b l = a l
  · have h1 : b (Fin.last m) = a (Fin.last m) :=
      h _ (Fin.castSucc_lt_last i).ne' (Fin.castSucc_lt_last j).ne'
    have h2 : ∀ l : Fin m, l ≠ i → l ≠ j → Fin.init b l = Fin.init a l := fun l hli hlj =>
      h l.castSucc (fun hh => hli (Fin.castSucc_injective _ hh))
        fun hh => hlj (Fin.castSucc_injective _ hh)
    rw [if_pos h, if_pos h1, if_pos h2]
    rfl
  · rw [if_neg h]
    by_cases h1 : b (Fin.last m) = a (Fin.last m)
    · rw [if_pos h1, if_neg]
      intro h2
      apply h
      intro l
      induction l using Fin.lastCases with
      | last => exact fun _ _ => h1
      | cast l => exact fun hli hlj => h2 l (fun hh => hli (by rw [hh])) fun hh => hlj (by rw [hh])
    · rw [if_neg h1]

/-- The partial trace over the last tensor factor of an operator on the `(m + 1)`-st tensor
power. -/
def ptraceLast [AddCommMonoid k] (Z : Matrix (Fin (m + 1) → I) (Fin (m + 1) → I) k) :
    Matrix (Fin m → I) (Fin m → I) k :=
  Matrix.of fun b a => ∑ x : I, Z (Fin.snoc b x) (Fin.snoc a x)

omit [DecidableEq I] in
/-- Entries of `ptraceLast`. -/
theorem ptraceLast_apply [AddCommMonoid k] (Z : Matrix (Fin (m + 1) → I) (Fin (m + 1) → I) k)
    (b a : Fin m → I) : ptraceLast Z b a = ∑ x : I, Z (Fin.snoc b x) (Fin.snoc a x) :=
  rfl

/-- The trace of `(Y ⊗ 1) Z` is the trace of `Y` times the partial trace of `Z` over the last
tensor factor. -/
theorem trace_extend_mul [NonUnitalNonAssocSemiring k] (Y : Matrix (Fin m → I) (Fin m → I) k)
    (Z : Matrix (Fin (m + 1) → I) (Fin (m + 1) → I) k) :
    Matrix.trace (extend Y * Z) = Matrix.trace (Y * ptraceLast Z) := by
  unfold Matrix.trace
  rw [sum_snoc]
  refine Finset.sum_congr rfl fun b' _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  calc ∑ x : I, ∑ a : Fin (m + 1) → I, extend Y (Fin.snoc b' x) a * Z a (Fin.snoc b' x)
      = ∑ x : I, ∑ a' : Fin m → I, Y b' a' * Z (Fin.snoc a' x) (Fin.snoc b' x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [sum_snoc]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_eq_single x]
        · rw [extend_apply, Fin.snoc_last, Fin.snoc_last, if_pos rfl, Fin.init_snoc,
            Fin.init_snoc]
        · intro y _ hy
          rw [extend_apply, Fin.snoc_last, Fin.snoc_last, if_neg (Ne.symm hy), zero_mul]
        · intro hx
          exact absurd (Finset.mem_univ _) hx
    _ = ∑ a' : Fin m → I, Y b' a' * ptraceLast Z a' b' := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [ptraceLast_apply, Finset.mul_sum]

/-- The partial trace over the last tensor factor of an operator on the factor `i` and the last
factor, times a diagonal operator: if the partial trace of the matrix `M` on the tensor square
against the diagonal entries `e` is the scalar `c`, the result is `c` times the diagonal
operator on the first `m` factors. -/
theorem ptraceLast_pair_mul_diagonal [CommSemiring k] (i : Fin m) (M : Matrix (I × I) (I × I) k)
    (d : (Fin m → I) → k) (e : I → k) (c : k)
    (hM : ∀ x y : I, ∑ z : I, M (x, z) (y, z) * e z = if x = y then c else 0) :
    ptraceLast (pair i.castSucc (Fin.last m) M *
        Matrix.diagonal fun a : Fin (m + 1) → I => d (Fin.init a) * e (a (Fin.last m))) =
      c • Matrix.diagonal d := by
  ext b a
  rw [ptraceLast_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  have h1 : ∀ z : I, (pair i.castSucc (Fin.last m) M *
      Matrix.diagonal fun a : Fin (m + 1) → I => d (Fin.init a) * e (a (Fin.last m)))
      (Fin.snoc b z) (Fin.snoc a z) =
      if ∀ l : Fin m, l ≠ i → b l = a l then M (b i, z) (a i, z) * e z * d a else 0 := by
    intro z
    rw [Matrix.mul_diagonal, pair_apply, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      Fin.snoc_last, Fin.init_snoc]
    by_cases h : ∀ l : Fin m, l ≠ i → b l = a l
    · rw [if_pos h, if_pos]
      · ring
      · intro l
        induction l using Fin.lastCases with
        | last => exact fun _ hh => absurd rfl hh
        | cast l =>
          intro hli _
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact h l fun hh => hli (by rw [hh])
    · rw [if_neg h, if_neg, zero_mul]
      intro h'
      apply h
      intro l hli
      have := h' l.castSucc (fun hh => hli (Fin.castSucc_injective _ hh))
        (Fin.castSucc_lt_last l).ne
      rwa [Fin.snoc_castSucc, Fin.snoc_castSucc] at this
  rw [Finset.sum_congr rfl fun z _ => h1 z]
  by_cases h : ∀ l : Fin m, l ≠ i → b l = a l
  · simp only [if_pos h]
    rw [← Finset.sum_mul, hM]
    by_cases hi : b i = a i
    · have hba : b = a := eq_of_agree h hi
      rw [if_pos hi, if_pos hba, hba]
    · have hba : b ≠ a := fun hh => hi (by rw [hh])
      rw [if_neg hi, if_neg hba, zero_mul, mul_zero]
  · simp only [if_neg h]
    have hba : b ≠ a := fun hh => h fun l _ => by rw [hh]
    rw [Finset.sum_const_zero, if_neg hba, mul_zero]

end Extend

end SiteMatrix


end

section

/-
The `R`-matrix of quantum `sl₂` on tensor powers of a Weyl module, as explicit matrices.
-/

/-!
# The `R`-matrix on tensor powers of a Weyl module of quantum `sl₂`

Let `v` be a unit of a commutative ring `k` and `n` a natural number.  The Weyl module of highest
weight `n` has the basis `e_0, …, e_n`, and its tensor power over a finite set `ι` of sites has
the basis of labellings `ι → Fin (n + 1)`.  This file defines, without division, the matrix

`R i j = (∑ m, (-1) ^ m v ^ (-m (m - 1) / 2) (v - v⁻¹) ^ m [m]! • E⁽ᵐ⁾ at i * F⁽ᵐ⁾ at j) * D i j`

of the `R`-matrix acting on the sites `i` and `j`, where `E⁽ᵐ⁾`, `F⁽ᵐ⁾` are the divided powers
and `D i j` is diagonal with the entry `v ^ (n (a i + a j) - 2 a i a j)` at the labelling `a`
(the inverse of `v ^ (H ⊗ H / 2)` up to the scalar `v ^ (n² / 2)`), and proves the Yang–Baxter
equation `R i j * R i l * R j l = R j l * R i l * R i j`.

## Main definitions

* `QuantumGroup.Sl2RMatrix.cartan v n i j`: the diagonal matrix `D i j`.
* `QuantumGroup.Sl2RMatrix.thetaSite v n i j`, `QuantumGroup.Sl2RMatrix.rSite v n i j`: the
  quasi-`R`-matrix and the `R`-matrix on the sites `i`, `j`.
-/

namespace QuantumGroup

namespace Sl2RMatrix

open SiteMatrix

variable {k : Type*} [CommRing k] (v : kˣ) (n : ℕ)

/-- The entry `v ^ (n (x + y) - 2 x y)` of the Cartan twist at a pair of labels `x`, `y`. -/
def cartanFun (x y : Fin (n + 1)) : k :=
  ((v ^ ((n : ℤ) * (((x : ℕ) : ℤ) + ((y : ℕ) : ℤ)) - 2 * ((x : ℕ) : ℤ) * ((y : ℕ) : ℤ)) : kˣ) : k)

/-- The Cartan twist is symmetric. -/
theorem cartanFun_comm (x y : Fin (n + 1)) : cartanFun v n x y = cartanFun v n y x :=
  val_zpow_congr v (by ring)

/-- Raising the first label by one multiplies the Cartan twist by `v ^ (n - 2 y)`. -/
theorem cartanFun_succ {x x' : Fin (n + 1)} (h : (x : ℕ) + 1 = (x' : ℕ)) (y : Fin (n + 1)) :
    cartanFun v n x' y =
      ((v ^ ((n : ℤ) - 2 * ((y : ℕ) : ℤ)) : kˣ) : k) * cartanFun v n x y := by
  unfold cartanFun
  rw [← h, ← val_zpow_add]
  exact val_zpow_congr v (by push_cast; ring)

section Site

variable {ι : Type*} [Fintype ι]

/-- The Cartan twist on the sites `i` and `j`: the diagonal matrix with the entry
`v ^ (n (a i + a j) - 2 a i a j)` at the labelling `a`. -/
def cartan (i j : ι) : Matrix (ι → Fin (n + 1)) (ι → Fin (n + 1)) k :=
  Matrix.diagonal fun a => cartanFun v n (a i) (a j)

variable [DecidableEq ι]

/-- The coefficient `(-1) ^ m v ^ (-m (m - 1) / 2) (v - v⁻¹) ^ m [m]!` of the product of divided
powers `E⁽ᵐ⁾ ⊗ F⁽ᵐ⁾` in the quasi-`R`-matrix. -/
def dcoeff (m : ℕ) : k :=
  (-1) ^ m * ((v⁻¹ : kˣ) : k) ^ (m.choose 2) * ((v : k) - ((v⁻¹ : kˣ) : k)) ^ m * qFactorial v m

/-- The quasi-`R`-matrix on the sites `i` and `j`, with the divided powers of `E` at `i` and of
`F` at `j`. -/
def thetaSite (i j : ι) : Matrix (ι → Fin (n + 1)) (ι → Fin (n + 1)) k :=
  ∑ m ∈ Finset.range (n + 1),
    dcoeff v m • (single i (Sl2Weyl.EDiv v n m) * single j (Sl2Weyl.FDiv v n m))

/-- The `R`-matrix on the sites `i` and `j`: the quasi-`R`-matrix times the Cartan twist. -/
def rSite (i j : ι) : Matrix (ι → Fin (n + 1)) (ι → Fin (n + 1)) k :=
  thetaSite v n i j * cartan v n i j

/-- The inverse of the `R`-matrix on the sites `i` and `j`: the inverse Cartan twist times the
quasi-`R`-matrix for `v⁻¹`. -/
def rSiteInv (i j : ι) : Matrix (ι → Fin (n + 1)) (ι → Fin (n + 1)) k :=
  cartan v⁻¹ n i j * thetaSite v⁻¹ n i j

/-- The Cartan twists for `v` and for `v⁻¹` are inverse to each other. -/
theorem cartan_mul_cartan_inv (i j : ι) : cartan v n i j * cartan v⁻¹ n i j = 1 := by
  unfold cartan
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext a
  unfold cartanFun
  rw [inv_zpow, ← Units.val_mul, mul_inv_cancel, Units.val_one]

/-- A diagonal matrix can be moved through a matrix `M` when its entries at the two indices of
every non-zero entry of `M` are related. -/
theorem diagonal_mul_eq_mul_diagonal {m : Type*} [Fintype m] [DecidableEq m] (d₁ d₂ : m → k)
    (M : Matrix m m k) (h : ∀ b a, M b a ≠ 0 → d₁ b = d₂ a) :
    Matrix.diagonal d₁ * M = M * Matrix.diagonal d₂ := by
  ext b a
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h0 : M b a = 0
  · rw [h0, mul_zero, zero_mul]
  · rw [h b a h0, mul_comm]

/-- A non-zero entry of an operator at the site `i` sits at two labellings that agree away
from `i`, and comes from a non-zero entry of the matrix. -/
theorem single_ne_zero {I : Type*} [DecidableEq I] {i : ι} {X : Matrix I I k} {b a : ι → I}
    (h : single i X b a ≠ 0) : (∀ l, l ≠ i → b l = a l) ∧ X (b i) (a i) ≠ 0 := by
  rw [single_apply] at h
  by_cases hc : ∀ l, l ≠ i → b l = a l
  · rw [if_pos hc] at h
    exact ⟨hc, h⟩
  · rw [if_neg hc] at h
    exact absurd rfl h

/-- The relations of quantum `sl₂` hold on the Weyl module, for a scalar `d` inverse to
`v - v⁻¹`. -/
theorem rel_weyl {d : k} (hd : d * ((v : k) - ((v⁻¹ : kˣ) : k)) = 1) :
    Rel v d (Sl2Weyl.E v n) (Sl2Weyl.F v n) (Sl2Weyl.K v n) (Sl2Weyl.Kinv v n) where
  K_mul_Kinv := Sl2Weyl.K_mul_Kinv v n
  Kinv_mul_K := Sl2Weyl.Kinv_mul_K v n
  K_mul_E := by
    rw [Sl2Weyl.K_mul_E, zpow_ofNat, Units.val_pow_eq_pow_val]
  K_mul_F := by
    rw [Sl2Weyl.K_mul_F, zpow_neg, zpow_ofNat, ← inv_pow, Units.val_pow_eq_pow_val]
  comm := by
    rw [← Sl2Weyl.commutator, smul_smul, hd, one_smul]

/-- The Cartan twists satisfy their relations with the generators on the sites. -/
theorem cartanRel_weyl :
    CartanRel (fun i : ι => singleHom i) (Sl2Weyl.E v n) (Sl2Weyl.F v n) (Sl2Weyl.K v n)
      (Sl2Weyl.Kinv v n) (cartan v n) where
  symm i j := by
    unfold cartan
    congr 1
    funext a
    exact cartanFun_comm v n _ _
  conj_E i j hij := by
    have hK : singleHom j (Sl2Weyl.Kinv v n) * cartan v n i j =
        Matrix.diagonal fun a : ι → Fin (n + 1) =>
          ((v ^ (2 * (((a j : Fin (n + 1)) : ℕ) : ℤ) - (n : ℤ)) : kˣ) : k) *
            cartanFun v n (a i) (a j) := by
      rw [singleHom_apply, Sl2Weyl.Kinv, single_diagonal, cartan, Matrix.diagonal_mul_diagonal]
    rw [mul_assoc, hK]
    refine diagonal_mul_eq_mul_diagonal _ _ _ fun b a hba => ?_
    obtain ⟨h1, h2⟩ := single_ne_zero hba
    rw [Sl2Weyl.E_apply] at h2
    have h3 : ((b i : Fin (n + 1)) : ℕ) + 1 = ((a i : Fin (n + 1)) : ℕ) := by
      by_contra hne
      exact h2 (if_neg hne)
    rw [h1 j hij.symm, cartanFun_succ v n h3, ← mul_assoc,
      val_zpow_mul_val_zpow v (c := 0) (by ring), zpow_zero, Units.val_one, one_mul]
  conj_F i j hij := by
    have hK : singleHom j (Sl2Weyl.K v n) * cartan v n i j =
        Matrix.diagonal fun a : ι → Fin (n + 1) =>
          ((v ^ ((n : ℤ) - 2 * (((a j : Fin (n + 1)) : ℕ) : ℤ)) : kˣ) : k) *
            cartanFun v n (a i) (a j) := by
      rw [singleHom_apply, Sl2Weyl.K, single_diagonal, cartan, Matrix.diagonal_mul_diagonal]
    rw [mul_assoc, hK]
    refine diagonal_mul_eq_mul_diagonal _ _ _ fun b a hba => ?_
    obtain ⟨h1, h2⟩ := single_ne_zero hba
    rw [Sl2Weyl.F_apply] at h2
    have h3 : ((a i : Fin (n + 1)) : ℕ) + 1 = ((b i : Fin (n + 1)) : ℕ) := by
      by_contra hne
      exact h2 (if_neg fun h => hne h.symm)
    rw [h1 j hij.symm, cartanFun_succ v n h3]
  comm_K i j l := by
    rw [singleHom_apply, Sl2Weyl.K, single_diagonal, cartan]
    exact Matrix.commute_diagonal _ _
  comm_Kinv i j l := by
    rw [singleHom_apply, Sl2Weyl.Kinv, single_diagonal, cartan]
    exact Matrix.commute_diagonal _ _
  comm_far i j l hli hlj x := by
    refine diagonal_mul_eq_mul_diagonal _ _ _ fun b a hba => ?_
    obtain ⟨h1, -⟩ := single_ne_zero hba
    rw [h1 i (Ne.symm hli), h1 j (Ne.symm hlj)]
  comm_D i j i' j' := Matrix.commute_diagonal _ _

end Site

section Field

variable {K : Type*} [Field K] (v : Kˣ) (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Over a field in which the quantum factorials do not vanish, the division-free
quasi-`R`-matrix is the sum of the terms `c m • (E ^ m ⊗ F ^ m)` with the coefficients
`QuantumGroup.Sl2RMatrix.coeff`. -/
theorem thetaSite_eq_theta (hfac : ∀ m, qFactorial v m ≠ 0) (i j : ι) :
    thetaSite v n i j =
      theta (fun i : ι => singleHom i) (Sl2Weyl.E v n) (Sl2Weyl.F v n) (coeff v) n i j := by
  unfold thetaSite theta
  refine Finset.sum_congr rfl fun m _ => ?_
  have hm := hfac m
  rw [← map_pow, ← map_pow, Sl2Weyl.E_pow, Sl2Weyl.F_pow, map_smul, map_smul, singleHom_apply,
    singleHom_apply, smul_mul_smul_comm, smul_smul]
  congr 1
  unfold dcoeff coeff
  field_simp

/-- Over a field in which the quantum factorials do not vanish, the division-free `R`-matrix is
the `R`-matrix `Θ D` built from the powers of `E` and `F` with the coefficients
`QuantumGroup.Sl2RMatrix.coeff`. -/
theorem rSite_eq_rmat (hfac : ∀ m, qFactorial v m ≠ 0) (i j : ι) :
    rSite v n i j =
      rmat (fun i : ι => singleHom i) (Sl2Weyl.E v n) (Sl2Weyl.F v n) (cartan v n) (coeff v) n
        i j := by
  unfold rSite rmat
  rw [thetaSite_eq_theta v n hfac]

/-- Over a field in which the quantum factorials do not vanish, the quasi-`R`-matrices for `v`
and for `v⁻¹` are inverse to each other. -/
theorem thetaSite_mul_thetaSite_inv_field (hfac : ∀ m, qFactorial v m ≠ 0) {i j : ι}
    (hij : i ≠ j) : thetaSite v n i j * thetaSite v⁻¹ n i j = 1 := by
  have hfac' : ∀ m, qFactorial v⁻¹ m ≠ 0 := fun m => by
    rw [qFactorial_inv]
    exact hfac m
  have hE : Sl2Weyl.E v⁻¹ n = Sl2Weyl.E v n := by
    unfold Sl2Weyl.E
    simp only [qInt_inv]
  have hF : Sl2Weyl.F v⁻¹ n = Sl2Weyl.F v n := by
    unfold Sl2Weyl.F
    simp only [qInt_inv]
  rw [thetaSite_eq_theta v n hfac, thetaSite_eq_theta v⁻¹ n hfac', hE, hF]
  exact theta_mul_theta (fun i j hij x y => single_commute hij x y) (coeff v⁻¹)
    (fun m _ => sum_coeff_mul_coeff_inv v hfac m) (Sl2Weyl.E_pow_succ v n) hij

/-- The Yang–Baxter equation for the `R`-matrix on three different sites, over a field in which
the quantum factorials and `v - v⁻¹` do not vanish. -/
theorem rSite_yangBaxter_field (hfac : ∀ m, qFactorial v m ≠ 0)
    (hd : (v : K) - ((v⁻¹ : Kˣ) : K) ≠ 0) {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    rSite v n i j * rSite v n i l * rSite v n j l =
      rSite v n j l * rSite v n i l * rSite v n i j := by
  rw [rSite_eq_rmat v n hfac, rSite_eq_rmat v n hfac, rSite_eq_rmat v n hfac]
  exact yangBaxter (rel_weyl v n (inv_mul_cancel₀ hd))
    (fun i j hij x y => single_commute hij x y) (cartanRel_weyl v n) (coeff_succ v hfac hd)
    (coeff_mul_coeff v hfac) (Sl2Weyl.E_pow_succ v n) (Sl2Weyl.F_pow_succ v n) hij hil hjl

end Field

section Map

variable {k : Type*} [CommRing k] {S : Type*} [CommRing S] (f : k →+* S) (v : kˣ) (n : ℕ)
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Ring homomorphisms commute with `SiteMatrix.single`. -/
theorem map_single {I : Type*} [DecidableEq I] (i : ι) (X : Matrix I I k) :
    (single i X).map f = single i (X.map f) := by
  ext b a
  simp only [Matrix.map_apply, single_apply]
  split_ifs
  · rfl
  · exact map_zero f

/-- Ring homomorphisms carry the coefficients of the quasi-`R`-matrix to the coefficients for
the image of the unit. -/
theorem map_dcoeff (m : ℕ) : f (dcoeff v m) = dcoeff (Units.map (f : k →* S) v) m := by
  unfold dcoeff
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_neg, map_one, map_sub,
    map_qFactorial]
  rfl

omit [DecidableEq ι] in
/-- Ring homomorphisms carry the Cartan twist to the Cartan twist for the image of the unit. -/
theorem map_cartan (i j : ι) :
    (cartan v n i j).map f = cartan (Units.map (f : k →* S) v) n i j := by
  unfold cartan
  rw [Matrix.diagonal_map (map_zero f)]
  congr 1
  funext a
  exact map_val_zpow v f _

/-- Ring homomorphisms carry the quasi-`R`-matrix to the quasi-`R`-matrix for the image of the
unit. -/
theorem map_thetaSite (i j : ι) :
    (thetaSite v n i j).map f = thetaSite (Units.map (f : k →* S) v) n i j := by
  unfold thetaSite
  have h : ∀ M : Matrix (ι → Fin (n + 1)) (ι → Fin (n + 1)) k, M.map f = f.mapMatrix M :=
    fun M => rfl
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_smul' _ _ _ (map_mul f), Matrix.map_mul, map_single,
    map_single, Sl2Weyl.map_EDiv, Sl2Weyl.map_FDiv, map_dcoeff]

/-- Ring homomorphisms carry the `R`-matrix to the `R`-matrix for the image of the unit. -/
theorem map_rSite (i j : ι) :
    (rSite v n i j).map f = rSite (Units.map (f : k →* S) v) n i j := by
  unfold rSite
  rw [Matrix.map_mul, map_cartan, map_thetaSite]

end Map

section YangBaxter

variable {k : Type*} [CommRing k] (v : kˣ) (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Yang–Baxter equation** `R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂` for the `R`-matrix of quantum `sl₂`
on three different tensor factors of a tensor power of the Weyl module of highest weight `n`,
over any commutative ring with a unit `v`. -/
theorem rSite_yangBaxter {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    rSite v n i j * rSite v n i l * rSite v n j l =
      rSite v n j l * rSite v n i l * rSite v n i j := by
  have hF := rSite_yangBaxter_field fieldUnit n qFactorial_fieldUnit_ne_zero
    fieldUnit_sub_inv_ne_zero hij hil hjl
  have hL : rSite genericUnit n i j * rSite genericUnit n i l * rSite genericUnit n j l =
      rSite genericUnit n j l * rSite genericUnit n i l * rSite genericUnit n i j := by
    apply Matrix.map_injective
      (IsFractionRing.injective (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ)))
    simp only [Matrix.map_mul, map_rSite]
    exact hF
  have hk := congrArg (fun M => M.map (evalHom v)) hL
  simp only [Matrix.map_mul, map_rSite, map_evalHom_genericUnit] at hk
  exact hk

/-- The quasi-`R`-matrices for `v` and for `v⁻¹` are inverse to each other. -/
theorem thetaSite_mul_thetaSite_inv {i j : ι} (hij : i ≠ j) :
    thetaSite v n i j * thetaSite v⁻¹ n i j = 1 := by
  have hF := thetaSite_mul_thetaSite_inv_field fieldUnit n qFactorial_fieldUnit_ne_zero hij
  have hL : thetaSite genericUnit n i j * thetaSite genericUnit⁻¹ n i j = 1 := by
    apply Matrix.map_injective
      (IsFractionRing.injective (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ)))
    simp only [Matrix.map_mul, map_thetaSite, map_inv]
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
    exact hF
  have hk := congrArg (fun M => M.map (evalHom v)) hL
  simp only [Matrix.map_mul, map_thetaSite, map_inv, map_evalHom_genericUnit] at hk
  rw [Matrix.map_one _ (map_zero _) (map_one _)] at hk
  exact hk

/-- The `R`-matrix times its inverse is `1`. -/
theorem rSite_mul_rSiteInv {i j : ι} (hij : i ≠ j) : rSite v n i j * rSiteInv v n i j = 1 := by
  unfold rSite rSiteInv
  rw [mul_assoc, ← mul_assoc (cartan v n i j), cartan_mul_cartan_inv, one_mul,
    thetaSite_mul_thetaSite_inv v n hij]

end YangBaxter

end Sl2RMatrix

end QuantumGroup


end
