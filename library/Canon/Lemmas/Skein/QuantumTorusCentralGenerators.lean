import Canon.Lemmas.Skein.QuantumTorus
import Canon.Lemmas.Skein.TwistedCenter
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# The centre of a quantum torus

Two generators `e a`, `e b` of `Skein.QuantumTorus R q ω` commute exactly when
`q ^ (ω a b - ω b a) = 1`. Over a domain the centre is spanned by the generators `e a` that
commute with every generator; for a skew-symmetric form and `N` the order of `q ^ 2` these are
the `e a` with `N ∣ ω a b` for all `b`.

## Main results

* `Skein.QuantumTorus.commute_e_iff`
* `Skein.QuantumTorus.e_mem_center_iff`
* `Skein.QuantumTorus.center_toSubmodule`, `Skein.QuantumTorus.center_toSubmodule_of_skew`
-/

namespace Skein

namespace QuantumTorus

variable {R : Type*} [CommRing R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}

/-- If a scalar multiple `c • e a` of a generator vanishes, so does the scalar. -/
theorem eq_zero_of_smul_e_eq_zero {c : R} {a : Λ} (h : c • e q ω a = 0) : c = 0 := by
  have h1 := congrArg (fun x => (basis q ω).repr x a) h
  simpa [repr_e] using h1

/-- Two generators commute exactly when `q ^ (ω a b - ω b a) = 1`. -/
theorem commute_e_iff (a b : Λ) :
    Commute (e q ω a) (e q ω b) ↔ q ^ (ω a b - ω b a) = 1 := by
  constructor
  · intro h
    have h1 : e q ω a * e q ω b = e q ω b * e q ω a := h
    rw [e_mul_e, e_mul_e, add_comm b a] at h1
    have h2 := congrArg (fun x => (basis q ω).repr x (a + b)) h1
    simp only [map_smul, repr_e, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
      mul_one] at h2
    rw [zpow_sub, Units.ext h2, mul_inv_cancel]
  · intro h
    show e q ω a * e q ω b = e q ω b * e q ω a
    rw [e_mul_e_comm, h, Units.val_one, one_smul]

/-- A generator `e a` is central exactly when it commutes with every generator, that is, when
`q ^ (ω a b - ω b a) = 1` for all `b`. -/
theorem e_mem_center_iff (a : Λ) :
    e q ω a ∈ Subalgebra.center R (QuantumTorus R q ω) ↔ ∀ b, q ^ (ω a b - ω b a) = 1 := by
  rw [Subalgebra.mem_center_iff]
  constructor
  · intro h b
    exact (commute_e_iff a b).mp (h (e q ω b)).symm
  · intro h x
    have key : LinearMap.mulRight R (e q ω a) = LinearMap.mulLeft R (e q ω a) :=
      linearMap_ext fun b => by
        simp only [LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
        exact ((commute_e_iff a b).mpr (h b)).symm
    exact congrArg (fun f => f x) key

/-- Over a domain the centre of the quantum torus is spanned by its central generators. -/
theorem center_toSubmodule [NoZeroDivisors R] :
    Subalgebra.toSubmodule (Subalgebra.center R (QuantumTorus R q ω)) =
      Submodule.span R (e q ω '' {a | ∀ b, q ^ (ω a b - ω b a) = 1}) := by
  have hmul : ∀ a b, basis q ω a * basis q ω b = ((q ^ ω a b : Rˣ) : R) • basis q ω (a + b) := by
    intro a b
    rw [basis_apply, basis_apply, basis_apply, e_mul_e]
  apply le_antisymm
  · intro x hx
    rw [Subalgebra.mem_toSubmodule, Subalgebra.mem_center_iff] at hx
    have hsupp : ∀ a ∈ ((basis q ω).repr x).support, ∀ b, q ^ (ω a b - ω b a) = 1 := by
      intro a ha b
      have h1 : (basis q ω).repr (basis q ω b * x) (a + b) =
          (basis q ω).repr (x * basis q ω b) (a + b) := by rw [hx]
      rw [TwistedCenter.repr_basis_mul (basis q ω) q ω hmul,
        TwistedCenter.repr_mul_basis (basis q ω) q ω hmul, add_sub_cancel_right] at h1
      have h2 : (((q ^ ω b a : Rˣ) : R) - ((q ^ ω a b : Rˣ) : R)) * (basis q ω).repr x a = 0 := by
        rw [sub_mul, h1, sub_self]
      rcases mul_eq_zero.mp h2 with h3 | h3
      · rw [zpow_sub, ← Units.ext (sub_eq_zero.mp h3), mul_inv_cancel]
      · exact absurd h3 (Finsupp.mem_support_iff.mp ha)
    refine Submodule.span_mono ?_ ((basis q ω).mem_span_repr_support x)
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, hsupp a ha, (basis_apply a).symm⟩
  · rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    exact (e_mem_center_iff a).mpr ha

/-- Over a domain, for a skew-symmetric form and `N` the order of `q ^ 2` (with `N = 0` when no
power of `q ^ 2` is `1`), the centre of the quantum torus is spanned by the generators `e a`
with `N ∣ ω a b` for all `b`. -/
theorem center_toSubmodule_of_skew [NoZeroDivisors R] (hω : ∀ a b, ω b a = -ω a b) :
    Subalgebra.toSubmodule (Subalgebra.center R (QuantumTorus R q ω)) =
      Submodule.span R (e q ω '' {a | ∀ b, (orderOf (q ^ 2) : ℤ) ∣ ω a b}) := by
  rw [center_toSubmodule]
  congr 2
  ext a
  refine forall_congr' fun b => ?_
  rw [orderOf_dvd_iff_zpow_eq_one, hω a b, sub_neg_eq_add, ← two_mul, zpow_mul, zpow_ofNat]

end QuantumTorus

end Skein
