import Canon.CategoryTheory.Monoidal.Fusion.SixJSymbol
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.LinearCombination

/-!
# The Fibonacci 6j-symbols

The symbols on the fusion rule `τ ⊗ τ = 1 ⊕ τ` whose only non-trivial matrix is the two by two
matrix `[[u, v], [v, -u]]` at four outer labels `τ`. They are unitary and satisfy the pentagon
relation when `u² + u = 1` and `v² = u`, with `u, v` self-adjoint.

## Main results

* `FusionRule.Fibonacci.fibSixj_isUnitaryAssociativity`
-/

namespace FusionRule.Fibonacci

/-- The Fibonacci fusion rule, `N^c_{a,b} = 0` exactly when one of `a, b, c` is `τ`. -/
def fibN : Bool → Bool → Bool → ℕ
  | false, false, false => 1 | false, false, true => 0 | false, true, false => 0
  | false, true, true => 1 | true, false, false => 0 | true, false, true => 1
  | true, true, false => 1 | true, true, true => 1

/-- The Fibonacci multiplicity spaces have dimension at most `1`. -/
instance fibN.subsingleton (c a b : Bool) : Subsingleton (Fin (fibN c a b)) :=
  ⟨fun x y => Fin.ext (by
    have := x.2; have := y.2
    cases c <;> cases a <;> cases b <;> simp only [fibN] at * <;> omega)⟩

/-- The entry of a Fibonacci 6j-symbol in the intermediate sectors `(n, m)`, `t` saying
whether all four outer sectors are `τ`: `[[u, v], [v, -u]]` if so, `1` otherwise. -/
def fibEntry {R : Type*} [Ring R] (u v : R) : Bool → Bool → Bool → R
  | true, false, false => u
  | true, false, true => v
  | true, true, false => v
  | true, true, true => -u
  | false, _, _ => 1

/-- The Fibonacci 6j-symbols with `F^{τττ}_τ = [[u, v], [v, -u]]`. -/
def fibSixj {R : Type*} [Ring R] (u v : R) (a b c d : Bool) :
    Matrix (LeftLabel fibN a b c d) (RightLabel fibN a b c d) R :=
  Matrix.of fun x y => fibEntry u v (a && b && c && d) x.1 y.1

/-- The Fibonacci symbols satisfy the pentagon when `u² + u = 1` and `v² = u`. -/
theorem fibSixj_pentagon {R : Type*} [CommRing R] (u v : R) (hu : u * u + u = 1)
    (hv : v * v = u) (a b c d p e f g h : Bool) (X : Fin (fibN p e d)) (Y : Fin (fibN e f c))
    (Z : Fin (fibN f a b)) (C' : Fin (fibN p a h)) (D' : Fin (fibN h b g))
    (D : Fin (fibN g c d)) :
    ∑ Cm : Fin (fibN p f g), fibSixj u v f c d p ⟨e, X, Y⟩ ⟨g, Cm, D⟩ *
        fibSixj u v a b g p ⟨f, Cm, Z⟩ ⟨h, C', D'⟩ =
      ∑ q : Bool, ∑ U : Fin (fibN e a q), ∑ V : Fin (fibN q b c), ∑ R : Fin (fibN h q d),
        fibSixj u v a b c e ⟨f, Y, Z⟩ ⟨q, U, V⟩ *
          fibSixj u v a q d p ⟨e, X, U⟩ ⟨h, C', R⟩ *
          fibSixj u v b c d h ⟨q, R, V⟩ ⟨g, D', D⟩ := by
  simp only [fibSixj, Matrix.of_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Fintype.sum_bool]
  have h1 := X.pos; have h2 := Y.pos; have h3 := Z.pos; have h4 := C'.pos; have h5 := D'.pos
  have h6 := D.pos
  clear X Y Z C' D' D
  subst hv
  have e4 : v ^ 4 = 1 - v ^ 2 := by linear_combination hu
  have e5 : v ^ 5 = v - v ^ 3 := by linear_combination v * hu
  have e6 : v ^ 6 = 2 * v ^ 2 - 1 := by linear_combination (v ^ 2 - 1) * hu
  cases p <;> cases e <;> cases d <;> simp only [fibN, lt_self_iff_false] at h1 <;>
    cases f <;> cases c <;> simp only [fibN, lt_self_iff_false] at h2 <;>
    cases a <;> cases b <;> simp only [fibN, lt_self_iff_false] at h3 <;>
    cases h <;> simp only [fibN, lt_self_iff_false] at h4 <;>
    cases g <;> simp only [fibN, lt_self_iff_false] at h5 h6 <;>
    simp only [fibN, fibEntry, Bool.and_true, Bool.and_false, Nat.cast_zero, Nat.cast_one,
      zero_mul, one_mul, mul_zero, mul_one, add_zero, zero_add] <;>
    first
    | rfl
    | ring1
    | (ring_nf; simp only [e4, e5, e6]; ring_nf)

/-- Two labels of a Fibonacci recoupling basis agree when their intermediate sectors
do. -/
theorem fib_sigma_eq_iff {a b c d : Bool} {n n' : Bool} (A : Fin (fibN d n c))
    (B : Fin (fibN n a b)) (A' : Fin (fibN d n' c)) (B' : Fin (fibN n' a b)) :
    (⟨n, A, B⟩ : LeftLabel fibN a b c d) = ⟨n', A', B'⟩ ↔ n = n' := by
  refine ⟨fun h => congrArg Sigma.fst h, fun h => ?_⟩
  subst h
  rw [Subsingleton.elim A A', Subsingleton.elim B B']

/-- The right-label version of `fib_sigma_eq_iff`. -/
theorem fib_sigma_eq_iff' {a b c d : Bool} {m m' : Bool} (C : Fin (fibN d a m))
    (D : Fin (fibN m b c)) (C' : Fin (fibN d a m')) (D' : Fin (fibN m' b c)) :
    (⟨m, C, D⟩ : RightLabel fibN a b c d) = ⟨m', C', D'⟩ ↔ m = m' := by
  refine ⟨fun h => congrArg Sigma.fst h, fun h => ?_⟩
  subst h
  rw [Subsingleton.elim C C', Subsingleton.elim D D']

/-- The Fibonacci symbols are unitary when `u, v` are self-adjoint, `u² + u = 1` and
`v² = u`. -/
theorem fibSixj_isUnitaryAssociativity {R : Type*} [CommRing R] [StarRing R] (u v : R)
    (hu : u * u + u = 1) (hv : v * v = u) (hus : star u = u) (hvs : star v = v) :
    IsUnitaryAssociativity fibN (fibSixj u v) := by
  refine ⟨fun a b c d => ?_, fun a b c d => ?_, ?_⟩
  · ext ⟨n, A, B⟩ ⟨n', A', B'⟩
    simp only [Matrix.one_apply, fib_sigma_eq_iff]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fibSixj, Matrix.of_apply,
      Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, Fintype.sum_bool]
    have h1 := A.pos; have h2 := B.pos; have h3 := A'.pos; have h4 := B'.pos
    clear A B A' B'
    revert h1 h2 h3 h4
    subst hv
    cases a <;> cases b <;> cases c <;> cases d <;> cases n <;> cases n' <;>
      simp only [fibN, fibEntry, Bool.and_true, Bool.and_false, Nat.cast_zero, Nat.cast_one,
        one_mul, mul_zero, mul_one, add_zero, zero_add, lt_self_iff_false,
        zero_lt_one, IsEmpty.forall_iff, forall_const, star_one, star_neg, hus, hvs,
        ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;>
      first
      | rfl
      | ring1
      | linear_combination hu
  · ext ⟨m, C, D⟩ ⟨m', C', D'⟩
    simp only [Matrix.one_apply, fib_sigma_eq_iff']
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fibSixj, Matrix.of_apply,
      Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, Fintype.sum_bool]
    have h1 := C.pos; have h2 := D.pos; have h3 := C'.pos; have h4 := D'.pos
    clear C D C' D'
    revert h1 h2 h3 h4
    subst hv
    cases a <;> cases b <;> cases c <;> cases d <;> cases m <;> cases m' <;>
      simp only [fibN, fibEntry, Bool.and_true, Bool.and_false, Nat.cast_zero, Nat.cast_one,
        one_mul, mul_zero, mul_one, add_zero, zero_add, lt_self_iff_false,
        zero_lt_one, IsEmpty.forall_iff, forall_const, star_one, star_neg, hus, hvs,
        ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;>
      first
      | rfl
      | ring1
      | linear_combination hu
  · exact fibSixj_pentagon u v hu hv

/-- `φ⁻¹² + φ⁻¹ = 1`. -/
theorem inv_goldenRatio_mul_add : Real.goldenRatio⁻¹ * Real.goldenRatio⁻¹ +
    Real.goldenRatio⁻¹ = 1 := by
  rw [Real.inv_goldenRatio]
  linear_combination Real.goldenConj_sq

end FusionRule.Fibonacci
