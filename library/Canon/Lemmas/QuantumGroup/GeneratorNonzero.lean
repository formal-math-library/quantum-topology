/-
The Serre generators of a quantum group are not zero when the commutator relation is not
degenerate.
-/
import Canon.Lemmas.QuantumGroup.CartanIndependent
import Canon.Lemmas.QuantumGroup.Presentation

/-!
# The Serre generators of `U_q(𝔤)` are not zero

Let `R` be lattice data of a Cartan datum, over a field `k` with a unit `q`.  If
`q_i - q_i⁻¹ ≠ 0` for `q_i = q ^ d i`, and the element `root i` of the lattice is not equal to
its negative, then the commutator `E_i F_i - F_i E_i = (K_i - K_i⁻¹) / (q_i - q_i⁻¹)` is not
zero, because the group-like generators are linearly independent.  Hence `E_i` and `F_i` are
not zero and do not commute, and the products `E_i K_μ`, `F_i K_μ` are not zero.  No
representation is needed, and the lattice data are arbitrary.
-/

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable (k : Type*) [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The commutator of `E_i` and `F_i` is not zero when `q_i - q_i⁻¹ ≠ 0` and `root i` is not its
own negative. -/
theorem E_mul_F_sub_ne_zero (i : I)
    (hq : ((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ) ≠ 0) (hR : R.root i ≠ -R.root i) :
    E k q R i * F k q R i - F k q R i * E k q R i ≠ 0 := by
  rw [E_mul_F_sub]
  intro h
  rcases smul_eq_zero.mp h with h | h
  · exact inv_ne_zero hq h
  · exact hR (K_injective k q R (sub_eq_zero.mp h))

/-- `E_i` and `F_i` do not commute when `q_i - q_i⁻¹ ≠ 0` and `root i` is not its own
negative. -/
theorem E_mul_F_ne (i : I)
    (hq : ((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ) ≠ 0) (hR : R.root i ≠ -R.root i) :
    E k q R i * F k q R i ≠ F k q R i * E k q R i := fun h =>
  E_mul_F_sub_ne_zero k q R i hq hR (sub_eq_zero.mpr h)

/-- `E_i` is not zero when `q_i - q_i⁻¹ ≠ 0` and `root i` is not its own negative. -/
theorem E_ne_zero_of_root_ne_neg (i : I)
    (hq : ((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ) ≠ 0) (hR : R.root i ≠ -R.root i) :
    E k q R i ≠ 0 := fun h =>
  E_mul_F_sub_ne_zero k q R i hq hR (by rw [h, zero_mul, mul_zero, sub_zero])

/-- `F_i` is not zero when `q_i - q_i⁻¹ ≠ 0` and `root i` is not its own negative. -/
theorem F_ne_zero_of_root_ne_neg (i : I)
    (hq : ((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ) ≠ 0) (hR : R.root i ≠ -R.root i) :
    F k q R i ≠ 0 := fun h =>
  E_mul_F_sub_ne_zero k q R i hq hR (by rw [h, zero_mul, mul_zero, sub_zero])

/-- `E_i K_μ` is not zero when `q_i - q_i⁻¹ ≠ 0` and `root i` is not its own negative. -/
theorem E_mul_K_ne_zero (i : I) (μ : Λ)
    (hq : ((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ) ≠ 0) (hR : R.root i ≠ -R.root i) :
    E k q R i * K k q R μ ≠ 0 := fun h =>
  E_ne_zero_of_root_ne_neg k q R i hq hR (by
    have h1 := congrArg (· * K k q R (-μ)) h
    simpa [mul_assoc] using h1)

/-- `F_i K_μ` is not zero when `q_i - q_i⁻¹ ≠ 0` and `root i` is not its own negative. -/
theorem F_mul_K_ne_zero (i : I) (μ : Λ)
    (hq : ((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ) ≠ 0) (hR : R.root i ≠ -R.root i) :
    F k q R i * K k q R μ ≠ 0 := fun h =>
  F_ne_zero_of_root_ne_neg k q R i hq hR (by
    have h1 := congrArg (· * K k q R (-μ)) h
    simpa [mul_assoc] using h1)

/-- If `K_μ E_i` is also `c` times `E_i K_μ`, then `c` is the scalar `q ^ ⟨μ, α_i⟩` of the
defining relation, when `q_i - q_i⁻¹ ≠ 0` and `root i` is not its own negative. -/
theorem eq_of_K_mul_E_eq_smul (i : I) (μ : Λ) (c : k)
    (hq : ((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ) ≠ 0) (hR : R.root i ≠ -R.root i)
    (h : K k q R μ * E k q R i = c • (E k q R i * K k q R μ)) :
    c = ((q ^ R.pairing i μ : kˣ) : k) := by
  rw [K_mul_E] at h
  have h1 : (((q ^ R.pairing i μ : kˣ) : k) - c) • (E k q R i * K k q R μ) = 0 := by
    rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.mp h1 with h2 | h2
  · exact (sub_eq_zero.mp h2).symm
  · exact absurd h2 (E_mul_K_ne_zero k q R i μ hq hR)

/-- If `K_μ F_i` is also `c` times `F_i K_μ`, then `c` is the scalar `q ^ (-⟨μ, α_i⟩)` of the
defining relation, when `q_i - q_i⁻¹ ≠ 0` and `root i` is not its own negative. -/
theorem eq_of_K_mul_F_eq_smul (i : I) (μ : Λ) (c : k)
    (hq : ((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ) ≠ 0) (hR : R.root i ≠ -R.root i)
    (h : K k q R μ * F k q R i = c • (F k q R i * K k q R μ)) :
    c = ((q ^ (-R.pairing i μ) : kˣ) : k) := by
  rw [K_mul_F] at h
  have h1 : (((q ^ (-R.pairing i μ) : kˣ) : k) - c) • (F k q R i * K k q R μ) = 0 := by
    rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.mp h1 with h2 | h2
  · exact (sub_eq_zero.mp h2).symm
  · exact absurd h2 (F_mul_K_ne_zero k q R i μ hq hR)

end Uq

end QuantumGroup
