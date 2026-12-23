import Canon.Lemmas.Skein.QuantumTorus
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Algebra.Order.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# Monomials without negative exponents in a quantum torus of finite rank

Let `E` be a finite type and `ω` a biadditive integer form on the lattice `E → ℤ` of integer
weights on `E`.  The basis vectors `e k` of the quantum torus of `ω` with `0 ≤ k` are, up to
units of the ground ring, the monomials without negative exponents in the basis vectors of the
basis weights.

## Main results

* `Skein.QuantumTorus.e_add`: the basis vector of a sum as a multiple of a product.
* `Skein.QuantumTorus.e_mem_of_nonneg`: a subalgebra that contains the basis vectors of the basis
  weights contains the basis vector of every weight without negative entries.
* `Skein.QuantumTorus.exists_smul_mem_closure_of_nonneg`: the basis vector of a weight without
  negative entries is a unit of the ground ring times a product of basis vectors of basis
  weights.
* `Skein.QuantumTorus.exists_forall_le_mul_e_mem`: for such a subalgebra and an element `t` of
  the quantum torus there is a weight `k` without negative entries such that `t * e l` lies in
  the subalgebra for every weight `l` above `k`.
-/

namespace Skein

namespace QuantumTorus

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- The basis vector of a sum of two weights is a multiple of the product of their basis
vectors: `e (a + b) = q ^ (-ω a b) • (e a * e b)`. -/
theorem e_add {Λ : Type*} [AddCommGroup Λ] (ω : Λ →+ Λ →+ ℤ) (a b : Λ) :
    e q ω (a + b) = ((q ^ (-ω a b) : Rˣ) : R) • (e q ω a * e q ω b) := by
  rw [e_mul_e, zpow_smul_zpow_smul, neg_add_cancel, zpow_zero, Units.val_one, one_smul]

variable {E : Type*} [Fintype E] [DecidableEq E] (ω : (E → ℤ) →+ (E → ℤ) →+ ℤ)

/-- An additive submonoid of the lattice of weights that contains the basis weights contains
every weight without negative entries. -/
theorem mem_of_single_mem_of_nonneg (M : AddSubmonoid (E → ℤ))
    (hM : ∀ i, (Pi.single i 1 : E → ℤ) ∈ M) {k : E → ℤ} (hk : 0 ≤ k) : k ∈ M := by
  have hk' : k = ∑ i, (k i).toNat • (Pi.single i 1 : E → ℤ) := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · rw [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, Int.toNat_of_nonneg (hk j)]
    · intro i _ hij
      rw [Pi.smul_apply, Pi.single_eq_of_ne' hij, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  rw [hk']
  exact sum_mem fun i _ => nsmul_mem (hM i) _

/-- A subalgebra of the quantum torus that contains the basis vectors of the basis weights
contains the basis vector of every weight without negative entries. -/
theorem e_mem_of_nonneg (B : Subalgebra R (QuantumTorus R q ω))
    (hB : ∀ i, e q ω (Pi.single i 1) ∈ B) {k : E → ℤ} (hk : 0 ≤ k) : e q ω k ∈ B := by
  let M : AddSubmonoid (E → ℤ) :=
    { carrier := {a | e q ω a ∈ B}
      zero_mem' := by
        change e q ω 0 ∈ B
        rw [e_zero]
        exact one_mem B
      add_mem' := fun {a b} ha hb => by
        change e q ω (a + b) ∈ B
        rw [e_add]
        exact B.smul_mem (B.mul_mem ha hb) _ }
  exact mem_of_single_mem_of_nonneg M hB hk

/-- The basis vector of a weight without negative entries is a unit of the ground ring times a
product of basis vectors of basis weights. -/
theorem exists_smul_mem_closure_of_nonneg {k : E → ℤ} (hk : 0 ≤ k) :
    ∃ c : Rˣ, ∃ y ∈ Submonoid.closure (Set.range fun i => e q ω (Pi.single i 1)),
      e q ω k = (c : R) • y := by
  let M : AddSubmonoid (E → ℤ) :=
    { carrier := {a | ∃ c : Rˣ,
        ∃ y ∈ Submonoid.closure (Set.range fun i => e q ω (Pi.single i 1)),
          e q ω a = (c : R) • y}
      zero_mem' := ⟨1, 1, one_mem _, by rw [e_zero, Units.val_one, one_smul]⟩
      add_mem' := by
        rintro a b ⟨c, y, hy, hay⟩ ⟨d, z, hz, hbz⟩
        refine ⟨q ^ (-ω a b) * (c * d), y * z, mul_mem hy hz, ?_⟩
        rw [e_add, hay, hbz, smul_mul_smul_comm, smul_smul, Units.val_mul, Units.val_mul] }
  exact mem_of_single_mem_of_nonneg M
    (fun i => ⟨1, _, Submonoid.subset_closure ⟨i, rfl⟩, by rw [Units.val_one, one_smul]⟩) hk

/-- For a subalgebra that contains the basis vectors of the basis weights, every element `t` of
the quantum torus has a weight `k` without negative entries such that `t * e l` lies in the
subalgebra for every weight `l` above `k`: the monomials without negative exponents clear the
denominators of `t`. -/
theorem exists_forall_le_mul_e_mem (B : Subalgebra R (QuantumTorus R q ω))
    (hB : ∀ i, e q ω (Pi.single i 1) ∈ B) (t : QuantumTorus R q ω) :
    ∃ k : E → ℤ, 0 ≤ k ∧ ∀ l, k ≤ l → t * e q ω l ∈ B := by
  have ht : t ∈ Submodule.span R (Set.range (e q ω : (E → ℤ) → QuantumTorus R q ω)) := by
    rw [span_e]
    exact Submodule.mem_top
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨a, rfl⟩ := ht
    refine ⟨a⁻, negPart_nonneg a, fun l hl => ?_⟩
    rw [e_mul_e]
    refine B.smul_mem (e_mem_of_nonneg q ω B hB fun i => ?_) _
    have h1 : a⁻ i ≤ l i := hl i
    have h2 : -a i ≤ a⁻ i := by
      rw [Pi.negPart_apply]
      exact neg_le_negPart (a i)
    have h3 : (0 : ℤ) ≤ a i + l i := by omega
    exact h3
  | zero => exact ⟨0, le_rfl, fun l _ => by rw [zero_mul]; exact zero_mem B⟩
  | add t u _ _ ht hu =>
    obtain ⟨k, hk, hkt⟩ := ht
    obtain ⟨k', -, hku⟩ := hu
    refine ⟨k ⊔ k', hk.trans le_sup_left, fun l hl => ?_⟩
    rw [add_mul]
    exact B.add_mem (hkt l (le_sup_left.trans hl)) (hku l (le_sup_right.trans hl))
  | smul c t _ ht =>
    obtain ⟨k, hk, hkt⟩ := ht
    refine ⟨k, hk, fun l hl => ?_⟩
    rw [smul_mul_assoc]
    exact B.smul_mem (hkt l hl) c

end QuantumTorus

end Skein
