/-
Tests of the Kauffman multi-bracket.
-/
import Canon.LinkPoly.MultiBracket
import Canon.Lemmas.LinkPoly.CableBracket
import Canon.Lemmas.LinkPoly.ChebyshevLoop
import Canon.Lemmas.LinkPoly.Iso
import Canon.Lemmas.LinkPoly.PolynomialExpansion
import Canon.Lemmas.Diagram.Cable
import Canon.LinkPoly.Witnesses.CableStateSums
import Canon.LinkPoly.Witnesses.Cables
import Canon.Diagram.Witnesses.Standard
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring

/-!
# Tests of the Kauffman multi-bracket

* The two properties that determine it: on monomials it is the Kauffman bracket of the cable, and
  it is additive and homogeneous in the polynomial of each component.  It is a multilinear map,
  the only one with these values on monomials, and the sum that gives it may run over any finite
  sets of exponents that contain the supports of the polynomials.
* General values: constant polynomials give the product of the constants, the variable on every
  component gives the Kauffman bracket of the diagram, for a diagram with one component the
  multi-bracket is the combination of the brackets of the cables with `k` copies, and on a diagram
  without crossings it is the product of the values of the polynomials at
  `δ = -A ^ 2 - A ^ (-2)`; in particular on the round circle it is evaluation at `δ`, which sends
  the Chebyshev polynomial `S_n` to `(-1) ^ n * (A ^ (2 * n) + A ^ (2 * n - 4) + ⋯ + A ^ (-2 * n))`.
* Values on diagrams with crossings: the circle with one curl, with the variable, with its
  square and with `S_2 = z ^ 2 - 1`, on which the curl acts by the factors `-A ^ 3` for `S_1` and
  `A ^ 8` for `S_2`; the Hopf link diagram with different polynomials on its two components,
  among them the Chebyshev polynomials `S_2` and `S_1`, and with `S_2` on both components.
* What it is not: it is not an invariant of the link, a curl changes it; it is not the value of
  the polynomial at the bracket of the diagram; it is linear in each polynomial and not in the
  family.
-/

namespace LinkPoly

namespace MultiBracketSanity

open Diagram LaurentPolynomial Polynomial

/-- The inverse of the variable, as a unit of the ring of Laurent polynomials. -/
theorem inv_unit_T :
    (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
  rw [Units.inv_eq_of_mul_eq_one_right]
  rw [IsUnit.unit_spec, ← T_add]
  simp

/-- The value of a circle at the variable of the Laurent polynomials. -/
theorem delta_unit_T :
    -(((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 -
        ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 = -T 2 - T (-2) := by
  rw [inv_unit_T, IsUnit.unit_spec, T_pow, T_pow]
  norm_num

/-! ### The defining properties -/

/-- On monomials the multi-bracket is the Kauffman bracket of a cable: the component `i` is
replaced by `k i` parallel copies. -/
theorem multiBracket_monomial (D : PD) (k : D.Component → ℕ) :
    multiBracket D (fun i => (X : ℤ[T;T⁻¹][X]) ^ k i) = kauffmanBracket (D.cable k) :=
  sum_piFinset_prod_coeff_mul_monomial k fun m => bracketAt (isUnit_T (R := ℤ) 1).unit (D.cable m)

/-- The multi-bracket is additive in the polynomial of each component. -/
theorem multiBracket_update_add (D : PD) (p : D.Component → ℤ[T;T⁻¹][X]) (j : D.Component)
    (a b : ℤ[T;T⁻¹][X]) :
    multiBracket D (Function.update p j (a + b)) =
      multiBracket D (Function.update p j a) + multiBracket D (Function.update p j b) :=
  sum_piFinset_prod_coeff_mul_update_add p _ j a b

/-- The multi-bracket is homogeneous in the polynomial of each component, over the Laurent
polynomials. -/
theorem multiBracket_update_smul (D : PD) (p : D.Component → ℤ[T;T⁻¹][X]) (j : D.Component)
    (c : ℤ[T;T⁻¹]) (a : ℤ[T;T⁻¹][X]) :
    multiBracket D (Function.update p j (c • a)) = c * multiBracket D (Function.update p j a) :=
  sum_piFinset_prod_coeff_mul_update_smul p _ j c a

/-- A component that carries the zero polynomial makes the multi-bracket vanish. -/
theorem multiBracket_update_zero (D : PD) (p : D.Component → ℤ[T;T⁻¹][X]) (j : D.Component) :
    multiBracket D (Function.update p j 0) = 0 := by
  have h := multiBracket_update_smul D p j 0 0
  rwa [zero_smul, zero_mul] at h

/-! ### The multilinear extension -/

/-- The multi-bracket of a diagram is a multilinear map over the Laurent polynomials, from one
copy of the polynomials in `z` for each component. -/
theorem exists_multilinearMap_eq_multiBracket (D : PD) :
    ∃ M : MultilinearMap ℤ[T;T⁻¹] (fun _ : D.Component => ℤ[T;T⁻¹][X]) ℤ[T;T⁻¹],
      ∀ p, M p = multiBracket D p := by
  refine ⟨⟨multiBracket D, ?_, ?_⟩, fun p => rfl⟩
  · intro inst p j a b
    rw [Subsingleton.elim inst (Classical.decEq _)]
    convert multiBracket_update_add D p j a b
  · intro inst p j c a
    rw [Subsingleton.elim inst (Classical.decEq _), smul_eq_mul]
    convert multiBracket_update_smul D p j c a

/-- It is the only one: a multilinear map that sends every family of monomials `z ^ (k i)` to
the Kauffman bracket of the cable with `k i` copies of the component `i` is the multi-bracket. -/
theorem eq_multiBracket_of_monomial (D : PD)
    (M : MultilinearMap ℤ[T;T⁻¹] (fun _ : D.Component => ℤ[T;T⁻¹][X]) ℤ[T;T⁻¹])
    (h : ∀ k : D.Component → ℕ,
      M (fun i => (X : ℤ[T;T⁻¹][X]) ^ k i) = kauffmanBracket (D.cable k))
    (p : D.Component → ℤ[T;T⁻¹][X]) :
    M p = multiBracket D p := by
  have hp : p = fun i => ∑ k ∈ (p i).support, (p i).coeff k • (X : ℤ[T;T⁻¹][X]) ^ k := by
    funext i
    conv_lhs => rw [(p i).as_sum_support_C_mul_X_pow]
    exact Finset.sum_congr rfl fun k _ => (Polynomial.smul_eq_C_mul _).symm
  conv_lhs => rw [hp]
  rw [MultilinearMap.map_sum_finset]
  unfold multiBracket multiBracketAt
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MultilinearMap.map_smul_univ, h, smul_eq_mul]
  rfl

/-- The formula for the multilinear extension: the exponents may run over any finite sets that
contain the supports of the polynomials, for instance over `0, …, d` for polynomials of degree
at most `d`. -/
theorem sum_eq_multiBracket (D : PD) (p : D.Component → ℤ[T;T⁻¹][X])
    (s : D.Component → Finset ℕ) (hs : ∀ i, (p i).support ⊆ s i) :
    ∑ m ∈ Fintype.piFinset s, (∏ i, (p i).coeff (m i)) * kauffmanBracket (D.cable m) =
      multiBracket D p :=
  sum_piFinset_prod_coeff_mul_of_subset p
    (fun m => bracketAt (isUnit_T (R := ℤ) 1).unit (D.cable m)) s hs

/-! ### General values -/

/-- With the constant polynomial `1` on every component the multi-bracket is `1`: every
component is removed. -/
theorem multiBracket_one (D : PD) : multiBracket D (fun _ => 1) = 1 :=
  sum_piFinset_prod_coeff_mul_bracketAt_cable_one _ D

/-- Constant polynomials: every component is removed, the empty diagram has the bracket `1`, and
the constants are multiplied. -/
theorem multiBracket_C (D : PD) (a : D.Component → ℤ[T;T⁻¹]) :
    multiBracket D (fun i => C (a i)) = ∏ i, a i := by
  unfold multiBracket multiBracketAt
  rw [← sum_piFinset_prod_coeff_mul_of_subset (R := ℤ[T;T⁻¹]) (fun i => C (a i))
    (fun m => bracketAt (isUnit_T (R := ℤ) 1).unit (D.cable m)) (fun _ => {0})
    (fun i => support_C_subset (a i))]
  have hpi : (Fintype.piFinset fun _ : D.Component => ({0} : Finset ℕ)) = {fun _ => 0} := by
    ext m
    simp [funext_iff]
  rw [hpi, Finset.sum_singleton, bracketAt_cable_zero, mul_one]
  simp

/-- With the variable on every component the multi-bracket is the Kauffman bracket of the
diagram. -/
theorem multiBracket_X (D : PD) : multiBracket D (fun _ => X) = kauffmanBracket D :=
  (sum_piFinset_prod_coeff_mul_bracketAt_cable_X _ D).trans
    (kauffmanBracket_eq_of_iso D.cable_one_iso)

/-- For a diagram with one component the multi-bracket of a polynomial is the combination of the
Kauffman brackets of the cables with `k` copies of the diagram, with the coefficients of the
polynomial. -/
theorem multiBracket_of_card_component_eq_one (D : PD) (h : Fintype.card D.Component = 1)
    (p : ℤ[T;T⁻¹][X]) :
    multiBracket D (fun _ => p) =
      ∑ k ∈ p.support, p.coeff k * kauffmanBracket (D.cable fun _ => k) := by
  obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.1 h
  let _ : Unique D.Component := ⟨⟨i₀⟩, hi₀⟩
  unfold multiBracket multiBracketAt kauffmanBracket
  exact sum_piFinset_prod_coeff_mul_of_unique (R := ℤ[T;T⁻¹]) (fun _ => p)
    fun m => bracketAt (isUnit_T (R := ℤ) 1).unit (D.cable m)

/-- For a diagram with one component the multi-bracket of a difference is the difference of
the multi-brackets. -/
theorem multiBracket_knot_sub (D : PD) (h : Fintype.card D.Component = 1)
    (a b : ℤ[T;T⁻¹][X]) :
    multiBracket D (fun _ => a - b) =
      multiBracket D (fun _ => a) - multiBracket D (fun _ => b) := by
  obtain ⟨hU⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 h
  have key : ∀ q : ℤ[T;T⁻¹][X],
      Function.update (fun _ : D.Component => (0 : ℤ[T;T⁻¹][X])) default q = fun _ => q :=
    fun q => funext fun i => by rw [Subsingleton.elim i default, Function.update_self]
  have h1 := multiBracket_update_add D (fun _ => 0) default a ((-1 : ℤ[T;T⁻¹]) • b)
  have h2 := multiBracket_update_smul D (fun _ => 0) default (-1) b
  rw [key, key, key] at h1
  rw [key, key] at h2
  rw [sub_eq_add_neg, ← neg_one_smul ℤ[T;T⁻¹] b, h1, h2]
  ring

/-- On a diagram without crossings the multi-bracket is the product of the values of the
polynomials at `δ = -A ^ 2 - A ^ (-2)`. -/
theorem multiBracket_of_numCrossings_eq_zero (D : PD) (h : D.numCrossings = 0)
    (p : D.Component → ℤ[T;T⁻¹][X]) :
    multiBracket D p = ∏ i, (p i).eval (-T 2 - T (-2)) := by
  rw [← delta_unit_T]
  exact sum_piFinset_prod_coeff_mul_bracketAt_cable_of_numCrossings_eq_zero _ D h p

/-- The multi-bracket of the empty diagram is `1`. -/
theorem multiBracket_empty (p : Example.empty.Component → ℤ[T;T⁻¹][X]) :
    multiBracket Example.empty p = 1 := by
  have : IsEmpty Example.empty.Component :=
    ⟨fun i => Sum.elim (fun q => q.inductionOn fun d => d.1.elim0) (fun j => j.elim0) i⟩
  rw [multiBracket_of_numCrossings_eq_zero _ rfl]
  exact Finset.prod_of_isEmpty _

/-- On the round circle the multi-bracket of a polynomial is its value at
`δ = -A ^ 2 - A ^ (-2)`. -/
theorem multiBracket_unknot (p : ℤ[T;T⁻¹][X]) :
    multiBracket Example.unknot (fun _ => p) = p.eval (-T 2 - T (-2)) := by
  rw [multiBracket_of_numCrossings_eq_zero _ rfl, Finset.prod_const, Finset.card_univ,
    Example.unknot.card_component_of_numCrossings_eq_zero rfl]
  exact pow_one _

/-- The round circle with the variable: the bracket `δ` of a circle. -/
theorem multiBracket_unknot_X :
    multiBracket Example.unknot (fun _ => X) = -T 2 - T (-2) := by
  rw [multiBracket_unknot, eval_X]

/-- On the round circle the Chebyshev polynomial `S_n` has the multi-bracket
`(-1) ^ n * (A ^ (2 * n) + A ^ (2 * n - 4) + ⋯ + A ^ (-2 * n))`. -/
theorem multiBracket_unknot_chebyshev (n : ℕ) :
    multiBracket Example.unknot (fun _ => Chebyshev.S ℤ[T;T⁻¹] (n : ℤ)) =
      (-1) ^ n * ∑ j ∈ Finset.range (n + 1), T (2 * (n : ℤ) - 4 * (j : ℤ)) := by
  rw [multiBracket_unknot, ← aeval_chebyshevS_loop, ← Polynomial.Chebyshev.map_S
    (Int.castRingHom ℤ[T;T⁻¹]), Polynomial.eval_map, Polynomial.aeval_def]
  congr 1

/-- The round circle with `z ^ 2 - 1`: the value `A ^ 4 + 1 + A ^ (-4)`. -/
theorem multiBracket_unknot_sq_sub_one :
    multiBracket Example.unknot (fun _ => X ^ 2 - 1) = T 4 + 1 + T (-4) := by
  have h1 : (T 4 : ℤ[T;T⁻¹]) = T 2 * T 2 := by rw [← T_add]; norm_num
  have h2 : (T (-4) : ℤ[T;T⁻¹]) = T (-2) * T (-2) := by rw [← T_add]; norm_num
  have h3 : (T 2 : ℤ[T;T⁻¹]) * T (-2) = 1 := by rw [← T_add]; norm_num
  rw [multiBracket_unknot, eval_sub, eval_pow, eval_X, eval_one, h1, h2]
  linear_combination 2 * h3

/-! ### Values on diagrams with crossings -/

/-- The circle with one positive curl and the variable: `-A ^ 3` times the bracket of the round
circle. -/
theorem multiBracket_kink_X :
    multiBracket Example.kink (fun _ => X) = -T 3 * (-T 2 - T (-2)) := by
  have h := multiBracket_monomial Example.kink fun _ => 1
  simp only [pow_one] at h
  rw [h, CableWitness.kauffmanBracket_kink_cable_one]

/-- The circle with one positive curl and the square of the variable: the bracket
`A ^ 12 + A ^ 8 + A ^ 4 + 1` of two parallel copies, which make a full twist. -/
theorem multiBracket_kink_sq :
    multiBracket Example.kink (fun _ => X ^ 2) = T 12 + T 8 + T 4 + 1 :=
  (multiBracket_monomial Example.kink fun _ => 2).trans
    CableWitness.kauffmanBracket_kink_cable_two

/-- On the circle with one positive curl, `z ^ 2 - 1` gives `A ^ 8` times its value
`A ^ 4 + 1 + A ^ (-4)` on the round circle: the curl acts on the Chebyshev polynomial `S_2` by
the factor `A ^ 8`, as it acts on `S_1 = z` by the factor `-A ^ 3`. -/
theorem multiBracket_kink_sq_sub_one :
    multiBracket Example.kink (fun _ => X ^ 2 - 1) = T 8 * (T 4 + 1 + T (-4)) := by
  rw [multiBracket_knot_sub _ CableWitness.card_component_values.1, multiBracket_kink_sq,
    multiBracket_one, mul_add, mul_add, ← T_add, ← T_add, mul_one]
  norm_num

/-- The Hopf link diagram with `z ^ 2` on one component and `1` on the other: the second
component is removed and two parallel circles without crossings remain, with bracket `δ ^ 2`. -/
theorem multiBracket_hopf_two_zero :
    multiBracket Example.hopf (fun i => X ^ CableWitness.hopfCopies 2 0 i) =
      (-T 2 - T (-2)) ^ 2 :=
  (multiBracket_monomial _ _).trans CableWitness.kauffmanBracket_hopf_cable_two_zero

/-- The Hopf link diagram with `z ^ 2` on one component and `z` on the other: two parallel
circles linked with a third one. -/
theorem multiBracket_hopf_two_one :
    multiBracket Example.hopf (fun i => X ^ CableWitness.hopfCopies 2 1 i) =
      -(T 10 + T 6 + T 2 + T (-2) + T (-6) + T (-10)) - (T 2 + T (-2)) :=
  (multiBracket_monomial _ _).trans CableWitness.kauffmanBracket_hopf_cable_two_one

/-- The Hopf link diagram with the Chebyshev polynomials `S_2 = z ^ 2 - 1` on one component and
`S_1 = z` on the other: `-(A ^ 10 + A ^ 6 + A ^ 2 + A ^ (-2) + A ^ (-6) + A ^ (-10))`, the
negative of the sum of six powers of `A` that belongs to the product `3 * 2` of the two
colours. -/
theorem multiBracket_hopf_chebyshev :
    multiBracket Example.hopf
        (fun i => if i = Example.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) then X ^ 2 - 1
          else X) =
      -(T 10 + T 6 + T 2 + T (-2) + T (-6) + T (-10)) := by
  have e1 : (fun i => if i = Example.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))
        then (X : ℤ[T;T⁻¹][X]) ^ 2 - 1 else X) =
      Function.update (fun i => (X : ℤ[T;T⁻¹][X]) ^ CableWitness.hopfCopies 2 1 i)
        (Example.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)))
        (X ^ 2 + (-1 : ℤ[T;T⁻¹]) • 1) := by
    funext i
    by_cases h : i = Example.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))
    · subst h
      simp [sub_eq_add_neg]
    · simp [CableWitness.hopfCopies, h]
  have e2 : Function.update (fun i => (X : ℤ[T;T⁻¹][X]) ^ CableWitness.hopfCopies 2 1 i)
        (Example.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))) (X ^ 2) =
      fun i => X ^ CableWitness.hopfCopies 2 1 i := by
    funext i
    by_cases h : i = Example.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))
    · subst h
      simp [CableWitness.hopfCopies]
    · simp [Function.update_of_ne h]
  have e3 : Function.update (fun i => (X : ℤ[T;T⁻¹][X]) ^ CableWitness.hopfCopies 2 1 i)
        (Example.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))) 1 =
      fun i => X ^ CableWitness.hopfCopies 0 1 i := by
    funext i
    by_cases h : i = Example.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))
    · subst h
      simp [CableWitness.hopfCopies]
    · simp [CableWitness.hopfCopies, h]
  rw [e1, multiBracket_update_add, multiBracket_update_smul, e2, e3, multiBracket_monomial,
    multiBracket_monomial, CableWitness.kauffmanBracket_hopf_cable_two_one,
    CableWitness.kauffmanBracket_hopf_cable_zero_one]
  ring

/-- The Hopf link diagram with the Chebyshev polynomial `S_2 = z ^ 2 - 1` on both components:
`A ^ 16 + A ^ 12 + ⋯ + A ^ (-16)`, the sum of nine powers of `A` that belongs to the product
`3 * 3` of the two colours.  The four cables that enter have two copies or no copy of each
component. -/
theorem multiBracket_hopf_chebyshev_two :
    multiBracket Example.hopf (fun _ => X ^ 2 - 1) =
      T 16 + T 12 + T 8 + T 4 + 1 + T (-4) + T (-8) + T (-12) + T (-16) := by
  have hc : ∀ i : Example.hopf.Component,
      i = Example.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) ∨
        i = Example.hopf.componentOf ((0 : Fin 2), (1 : ZMod 4)) := by
    decide
  have hne : Example.hopf.componentOf ((0 : Fin 2), (1 : ZMod 4)) ≠
      Example.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) := by
    decide
  have e1 : (fun _ : Example.hopf.Component => (X : ℤ[T;T⁻¹][X]) ^ 2 - 1) =
      Function.update (fun i => if i = Example.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))
          then (X : ℤ[T;T⁻¹][X]) ^ 2 else X ^ 2 - 1)
        (Example.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)))
        (X ^ 2 + (-1 : ℤ[T;T⁻¹]) • 1) := by
    funext i
    rcases hc i with rfl | rfl
    · simp [sub_eq_add_neg]
    · simp [hne]
  have e2 : Function.update (fun i => if i = Example.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))
          then (X : ℤ[T;T⁻¹][X]) ^ 2 else X ^ 2 - 1)
        (Example.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))) (X ^ 2) =
      Function.update (fun i => (X : ℤ[T;T⁻¹][X]) ^ CableWitness.hopfCopies 2 2 i)
        (Example.hopf.componentOf ((0 : Fin 2), (1 : ZMod 4)))
        (X ^ 2 + (-1 : ℤ[T;T⁻¹]) • 1) := by
    funext i
    rcases hc i with rfl | rfl
    · simp [CableWitness.hopfCopies, hne.symm]
    · simp [CableWitness.hopfCopies, hne, sub_eq_add_neg]
  have e3 : Function.update (fun i => if i = Example.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))
          then (X : ℤ[T;T⁻¹][X]) ^ 2 else X ^ 2 - 1)
        (Example.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))) 1 =
      Function.update (fun i => (X : ℤ[T;T⁻¹][X]) ^ CableWitness.hopfCopies 0 2 i)
        (Example.hopf.componentOf ((0 : Fin 2), (1 : ZMod 4)))
        (X ^ 2 + (-1 : ℤ[T;T⁻¹]) • 1) := by
    funext i
    rcases hc i with rfl | rfl
    · simp [CableWitness.hopfCopies, hne.symm]
    · simp [CableWitness.hopfCopies, hne, sub_eq_add_neg]
  have e4 : Function.update (fun i => (X : ℤ[T;T⁻¹][X]) ^ CableWitness.hopfCopies 2 2 i)
        (Example.hopf.componentOf ((0 : Fin 2), (1 : ZMod 4))) (X ^ 2) =
      fun i => X ^ (fun _ => 2 : Example.hopf.Component → ℕ) i := by
    funext i
    rcases hc i with rfl | rfl
    · simp [CableWitness.hopfCopies, hne.symm]
    · simp
  have e5 : Function.update (fun i => (X : ℤ[T;T⁻¹][X]) ^ CableWitness.hopfCopies 2 2 i)
        (Example.hopf.componentOf ((0 : Fin 2), (1 : ZMod 4))) 1 =
      fun i => X ^ CableWitness.hopfCopies 2 0 i := by
    funext i
    rcases hc i with rfl | rfl
    · simp [CableWitness.hopfCopies, hne.symm]
    · simp [CableWitness.hopfCopies, hne]
  have e6 : Function.update (fun i => (X : ℤ[T;T⁻¹][X]) ^ CableWitness.hopfCopies 0 2 i)
        (Example.hopf.componentOf ((0 : Fin 2), (1 : ZMod 4))) (X ^ 2) =
      fun i => X ^ CableWitness.hopfCopies 0 2 i := by
    funext i
    rcases hc i with rfl | rfl
    · simp [CableWitness.hopfCopies, hne.symm]
    · simp [CableWitness.hopfCopies, hne]
  have e7 : Function.update (fun i => (X : ℤ[T;T⁻¹][X]) ^ CableWitness.hopfCopies 0 2 i)
        (Example.hopf.componentOf ((0 : Fin 2), (1 : ZMod 4))) 1 =
      fun _ => 1 := by
    funext i
    rcases hc i with rfl | rfl
    · simp [CableWitness.hopfCopies, hne.symm]
    · simp
  have h22 : kauffmanBracket (Example.hopf.cable fun _ => 2) =
      T (-16) + T (-12) + T (-8) + 3 * T (-4) + 4 + 3 * T 4 + T 8 + T 12 + T 16 :=
    bracketSum_hopf_cable_two
  rw [e1, multiBracket_update_add, multiBracket_update_smul, e2, e3, multiBracket_update_add,
    multiBracket_update_smul, multiBracket_update_add, multiBracket_update_smul, e4, e5, e6, e7,
    multiBracket_monomial, multiBracket_monomial, multiBracket_monomial, multiBracket_one, h22,
    CableWitness.kauffmanBracket_hopf_cable_two_zero,
    CableWitness.kauffmanBracket_hopf_cable_zero_two]
  simp only [sq, mul_add, mul_sub, sub_mul, neg_mul, mul_neg, ← T_add, mul_one, one_mul]
  norm_num only [T_zero]
  ring

/-! ### What the multi-bracket is not -/

/-- The unit `2` of `ZMod 101`, with inverse `51`. -/
def two : (ZMod 101)ˣ := ⟨2, 51, by decide, by decide⟩

/-- The multi-bracket is not the value of the polynomial at the bracket of the diagram: on the
circle with one positive curl, `z ^ 2` does not give the square of what `z` gives. -/
theorem multiBracket_kink_sq_ne :
    multiBracket Example.kink (fun _ => X ^ 2) ≠ multiBracket Example.kink (fun _ => X) ^ 2 := by
  rw [multiBracket_kink_sq, multiBracket_kink_X]
  intro h
  have h2 := congrArg (fun p => LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 101)) two p) h
  simp only [map_neg, map_sub, map_mul, map_add, map_one, map_pow, LaurentPolynomial.eval₂_T]
    at h2
  revert h2
  decide

/-- The multi-bracket depends on the framing, that is on the diagram and not only on the link: a
curl changes the value on the circle. -/
theorem multiBracket_kink_X_ne_unknot_X :
    multiBracket Example.kink (fun _ => X) ≠ multiBracket Example.unknot (fun _ => X) := by
  rw [multiBracket_kink_X, multiBracket_unknot_X]
  intro h
  have h2 := congrArg (fun p => LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 101)) two p) h
  simp only [map_sub, map_mul, map_neg, LaurentPolynomial.eval₂_T] at h2
  revert h2
  decide

/-- The multi-bracket is linear in each polynomial separately and not in the family: on two
disjoint circles the family with `z + z` on both has four times, not twice, the value of the
family with `z` on both. -/
theorem multiBracket_unlink_two_add_ne :
    multiBracket (Example.unlink 2) (fun _ => X + X) ≠
      multiBracket (Example.unlink 2) (fun _ => X) +
        multiBracket (Example.unlink 2) fun _ => X := by
  rw [multiBracket_of_numCrossings_eq_zero _ rfl, multiBracket_of_numCrossings_eq_zero _ rfl,
    Finset.prod_const, Finset.prod_const, Finset.card_univ,
    (Example.unlink 2).card_component_of_numCrossings_eq_zero rfl]
  intro h
  have h2 := congrArg (fun p => LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 101)) two p) h
  simp only [eval_add, eval_X, map_sub, map_neg, map_add, map_pow, LaurentPolynomial.eval₂_T]
    at h2
  revert h2
  decide

end MultiBracketSanity

end LinkPoly
