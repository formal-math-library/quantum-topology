/-
Chevalley families: the classical limit of the generators of a quantized enveloping algebra.
-/
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Canon.QuantumGroup.Basic
import Canon.QuantumGroup.CartanDatum

/-!
# Chevalley families

Three families `e i`, `f i`, `h i` of elements of an algebra over a commutative ring form a
Chevalley family for a Cartan datum when they satisfy the relations of the
enveloping algebra of the Kac-Moody algebra of the datum: the relations of a quantized
enveloping algebra at `q = 1`, with `K_i` replaced by `1` and `(K_i - K_i⁻¹) / (q_i - q_i⁻¹)`
by `h i`.  The images of the generators of the `h`-adic quantized enveloping algebra modulo
`h` are such a family.
-/

namespace QuantumGroup

namespace Classical

variable {I : Type*} (k : Type*) [CommRing k] {B : Type*} [Ring B] [Algebra k B]

/-- The families `e`, `f`, `h` of elements of a `k`-algebra satisfy the Chevalley-Serre
relations of a Cartan datum: the `h i` commute, `[h i, e j] = a i j • e j`,
`[h i, f j] = -a i j • f j`, `[e i, f j] = δ_ij h i`, and the Serre relations
`∑ₗ (-1)^l (n choose l) e_i^(n-l) e_j e_i^l = 0` with `n = 1 - a i j` hold for `i ≠ j`, in the
`e`s and in the `f`s. -/
structure IsChevalleyFamily (C : CartanDatum I) (e f h : I → B) : Prop where
  /-- The `h i` commute. -/
  h_mul_h : ∀ i j, h i * h j = h j * h i
  /-- `[h i, e j] = a i j • e j`. -/
  h_mul_e : ∀ i j, h i * e j - e j * h i = C.cartan i j • e j
  /-- `[h i, f j] = -a i j • f j`. -/
  h_mul_f : ∀ i j, h i * f j - f j * h i = -(C.cartan i j • f j)
  /-- `[e i, f i] = h i`. -/
  e_mul_f : ∀ i, e i * f i - f i * e i = h i
  /-- `[e i, f j] = 0` for `i ≠ j`. -/
  e_mul_f_of_ne : ∀ i j, i ≠ j → e i * f j = f j * e i
  /-- The Serre relations in the `e`s. -/
  serre_e : ∀ i j, i ≠ j → qSerre k (1 : kˣ) (C.serreExp i j) (e i) (e j) = 0
  /-- The Serre relations in the `f`s. -/
  serre_f : ∀ i j, i ≠ j → qSerre k (1 : kˣ) (C.serreExp i j) (f i) (f j) = 0

omit [Algebra k B] in
/-- The monomial `∏ j, (d_j • h j) ^ n j` in pairwise commuting elements `h j`, for a family
`n` of exponents with finite support. -/
noncomputable def cartanMonomial (C : CartanDatum I) (h : I → B)
    (hh : ∀ i j, h i * h j = h j * h i) (n : I →₀ ℕ) : B :=
  n.support.noncommProd (fun j => (C.d j • h j) ^ n j) fun i _ j _ _ =>
    (Commute.smul_left (Commute.smul_right (hh i j) _) _).pow_pow _ _

end Classical

end QuantumGroup
