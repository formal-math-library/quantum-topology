/-
The values of the Elementary Cases of the quantum trace on the arcs around a corner of a
triangle, written in the generators of the two sides of the corner.
-/
import Canon.QuantumTrace.Trace
import Canon.Lemmas.Skein.ChekhovFock
import Canon.Lemmas.Surface.EdgeForm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The corner values in the generators of the two sides

In the Chekhov–Fock algebra of one triangle with three different edges, the generators `Z₁` and
`Z₂` of the sides `k + 1` and `k` satisfy `Z₁ Z₂ = w² Z₂ Z₁`, and the Weyl ordered monomial
`IsQuantumTrace.cornerValue w side f k ε₁ ε₂` of an arc around the corner between them is
`w ^ (-ε₁ ε₂) Z₁ ^ ε₁ Z₂ ^ ε₂`.

## Main results

* `Surface.edgeForm_single_succ_single`, `Surface.edgeForm_single_add_single_corner`: the edge
  form on weights supported at the sides `k + 1` and `k`.
* `Skein.ChekhovFock.smul_gen_zpow_mul_gen_zpow_eq_monomial`,
  `Skein.ChekhovFock.smul_gen_zpow_mul_gen_zpow_eq_monomial'`: `w ^ (-(m n)) Z₁ ^ m Z₂ ^ n` and
  `w ^ (m n) Z₂ ^ n Z₁ ^ m` are the Weyl ordered monomial.
* `Skein.ChekhovFock.monomial_corner_mul_monomial_corner`: the product of two such monomials.
* `Skein.ChekhovFock.smul_monomial_injective`, `Skein.ChekhovFock.nontrivial`,
  `Skein.ChekhovFock.smul_gen_zpow_mul_gen_zpow_ne_zero`: multiples of monomials.
* `Skein.IsQuantumTrace.cornerValue_eq_smul_gen_zpow`: the corner value in the generators.
-/

open Classical in
/-- In a single triangle with three different edges, the edge form of the weights `m` at the
side `k + 1` and `n` at the side `k` is `m * n`. -/
theorem Surface.edgeForm_single_succ_single {F E : Type*} [Fintype F] [Subsingleton F]
    (side : F → Fin 3 → E) (f : F) (hside : Function.Injective (side f)) (k : Fin 3) (m n : ℤ) :
    Surface.edgeForm side (Pi.single (side f (k + 1)) m) (Pi.single (side f k) n) = m * n := by
  rw [Surface.edgeForm_apply, Fintype.sum_subsingleton _ f, Fin.sum_univ_three]
  fin_cases k <;> simp [hside.eq_iff]

open Classical in
/-- The edge form of two weights supported at the sides `k + 1` and `k` of a single triangle with
three different edges: `σ (m, n) (m', n') = m n' - n m'`. -/
theorem Surface.edgeForm_single_add_single_corner {F E : Type*} [Fintype F] [Subsingleton F]
    (side : F → Fin 3 → E) (f : F) (hside : Function.Injective (side f)) (k : Fin 3)
    (m n m' n' : ℤ) :
    Surface.edgeForm side (Pi.single (side f (k + 1)) m + Pi.single (side f k) n)
        (Pi.single (side f (k + 1)) m' + Pi.single (side f k) n') = m * n' - n * m' := by
  rw [Surface.edgeForm_apply, Fintype.sum_subsingleton _ f, Fin.sum_univ_three]
  fin_cases k <;> simp [hside.eq_iff]

namespace Skein.ChekhovFock

variable {F E : Type*} [Fintype F] {R : Type*} [CommRing R] (q : Rˣ) (side : F → Fin 3 → E)

/-- Over a nontrivial ring the Chekhov–Fock algebra is nontrivial. -/
theorem nontrivial [Nontrivial R] : Nontrivial (ChekhovFock R q side) :=
  ⟨⟨1, 0, fun h => monomial_ne_zero q side 0 (by rw [monomial_zero]; exact h)⟩⟩

/-- Two multiples of one monomial are equal only if the scalars are. -/
theorem smul_monomial_injective (k : E → ℤ) :
    Function.Injective fun c : R => c • monomial q side k := by
  intro a b h
  have h2 := congrArg (fun x => QuantumTorus.coeff _ _ x k) h
  simpa [monomial_eq_e, QuantumTorus.coeff_e] using h2

open Classical in
/-- A unit multiple of a product of two powers of generators is not zero. -/
theorem smul_gen_zpow_mul_gen_zpow_ne_zero [Nontrivial R] (c : Rˣ) (i j : E) (m n : ℤ) :
    (c : R) • (((gen q side i ^ m : (ChekhovFock R q side)ˣ) : ChekhovFock R q side) *
      ((gen q side j ^ n : (ChekhovFock R q side)ˣ) : ChekhovFock R q side)) ≠ 0 := by
  rw [coe_gen_zpow, coe_gen_zpow, monomial_mul_monomial, smul_smul, ← Units.val_mul]
  intro h
  have h2 := smul_monomial_injective q side _ (h.trans (zero_smul R _).symm)
  exact Units.ne_zero _ h2

open Classical in
/-- In a single triangle with three different edges, with `Z₁`, `Z₂` the generators of the sides
`k + 1` and `k`, the element `q ^ (-(m n)) Z₁ ^ m Z₂ ^ n` is the Weyl ordered monomial with the
exponents `m` and `n` at the two sides. -/
theorem smul_gen_zpow_mul_gen_zpow_eq_monomial [Subsingleton F] (f : F)
    (hside : Function.Injective (side f)) (k : Fin 3) (m n : ℤ) :
    ((q ^ (-(m * n)) : Rˣ) : R) •
        (((gen q side (side f (k + 1)) ^ m : (ChekhovFock R q side)ˣ) : ChekhovFock R q side) *
          ((gen q side (side f k) ^ n : (ChekhovFock R q side)ˣ) : ChekhovFock R q side)) =
      monomial q side (Pi.single (side f (k + 1)) m + Pi.single (side f k) n) := by
  rw [monomial_single_add_single, Surface.edgeForm_single_succ_single side f hside k 1 1]
  norm_num

open Classical in
/-- The same with the two generators in the other order: `q ^ (m n) Z₂ ^ n Z₁ ^ m` is the Weyl
ordered monomial with the exponents `m` at the side `k + 1` and `n` at the side `k`. -/
theorem smul_gen_zpow_mul_gen_zpow_eq_monomial' [Subsingleton F] (f : F)
    (hside : Function.Injective (side f)) (k : Fin 3) (m n : ℤ) :
    ((q ^ (m * n) : Rˣ) : R) •
        (((gen q side (side f k) ^ n : (ChekhovFock R q side)ˣ) : ChekhovFock R q side) *
          ((gen q side (side f (k + 1)) ^ m : (ChekhovFock R q side)ˣ) : ChekhovFock R q side)) =
      monomial q side (Pi.single (side f (k + 1)) m + Pi.single (side f k) n) := by
  have h := monomial_single_add_single (R := R) q side (side f k) (side f (k + 1)) n m
  rw [Surface.edgeForm_antisymm side (Pi.single (side f k) 1),
    Surface.edgeForm_single_succ_single side f hside k 1 1, add_comm] at h
  rw [h]
  congr 3
  ring

open Classical in
/-- The product of two monomials with exponents at the sides `k + 1` and `k` of a single triangle
with three different edges. -/
theorem monomial_corner_mul_monomial_corner [Subsingleton F] (f : F)
    (hside : Function.Injective (side f)) (k : Fin 3) (m n m' n' : ℤ) :
    monomial (R := R) q side (Pi.single (side f (k + 1)) m + Pi.single (side f k) n) *
        monomial q side (Pi.single (side f (k + 1)) m' + Pi.single (side f k) n') =
      ((q ^ (m * n' - n * m') : Rˣ) : R) •
        monomial q side (Pi.single (side f (k + 1)) (m + m') + Pi.single (side f k) (n + n')) := by
  rw [monomial_mul_monomial, Surface.edgeForm_single_add_single_corner side f hside]
  congr 2
  rw [Pi.single_add, Pi.single_add]
  abel

end Skein.ChekhovFock

namespace Skein.IsQuantumTrace

open Classical in
/-- The value of the Elementary Cases on an arc around a corner of a triangle with three
different edges, in the generators: for states other than `(-, +)` it is
`w ^ (-ε₁ ε₂) Z₁ ^ ε₁ Z₂ ^ ε₂`, where `Z₁` is the generator of the side `k + 1`, at which the
state is `ε₁`, and `Z₂` that of the side `k`. -/
theorem cornerValue_eq_smul_gen_zpow {F E : Type*} [Fintype F] [Subsingleton F] {R : Type*}
    [CommRing R] (w : Rˣ) (side : F → Fin 3 → E) (f : F) (hside : Function.Injective (side f))
    (k : Fin 3) (ε₁ ε₂ : ℤˣ) (h : ¬ (ε₁ = -1 ∧ ε₂ = 1)) :
    cornerValue w side f k ε₁ ε₂ =
      ((w ^ (-((ε₁ : ℤ) * (ε₂ : ℤ))) : Rˣ) : R) •
        (((ChekhovFock.gen w side (side f (k + 1)) ^ (ε₁ : ℤ) : (ChekhovFock R w side)ˣ) :
            ChekhovFock R w side) *
          ((ChekhovFock.gen w side (side f k) ^ (ε₂ : ℤ) : (ChekhovFock R w side)ˣ) :
            ChekhovFock R w side)) := by
  rw [cornerValue, if_neg h, ChekhovFock.monomial_single_add_single,
    Surface.edgeForm_single_succ_single side f hside k 1 1]
  norm_num

end Skein.IsQuantumTrace
