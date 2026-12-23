/-
Tests of Kauffman's regular isotopy polynomial.
-/
import Canon.LinkPoly.KauffmanRegularIsotopy
import Canon.LinkPoly.Kauffman.Sanity
import Canon.Lemmas.LinkPoly.KauffmanExistence
import Canon.Lemmas.LinkPoly.KauffmanUnique
import Canon.Lemmas.LinkPoly.KauffmanWitness

/-!
# Tests of Kauffman's regular isotopy polynomial

* The polynomial exists, and two functions with its properties agree on every diagram of a link.
* Its values: `1` on a circle, `a` and `a⁻¹` on the two diagrams of the unknot with one crossing,
  which it tells apart, `(a + a⁻¹) z⁻¹ - 1` on two circles, and the polynomials of the standard
  diagrams of the Hopf link and of the left-handed trefoil.
* A constant is not the polynomial.
* The notion is `LinkPoly.IsKauffmanLambda` at the two variables, and the polynomial gives, by
  substitution, a function with the properties of Kauffman's invariant for every pair of units
  of every commutative ring.
-/

namespace LinkPoly

namespace KauffmanRegularIsotopySanity

open Diagram LaurentPolynomial KauffmanWitness

variable {Λ Λ' : PD → ℤ[T;T⁻¹][T;T⁻¹]}

/-- The variable `a`, as a unit of the ring of Laurent polynomials in two variables. -/
noncomputable def varA : (ℤ[T;T⁻¹][T;T⁻¹])ˣ :=
  ⟨C (T 1), C (T (-1)), by rw [← map_mul, ← T_add]; simp, by rw [← map_mul, ← T_add]; simp⟩

/-- The substitution of the rational numbers `2` for `a` and `3` for `z`. -/
noncomputable def evalTwoThree : ℤ[T;T⁻¹][T;T⁻¹] →+* ℚ :=
  eval₂ (eval₂ (Int.castRingHom ℚ) (Units.mk0 2 two_ne_zero)) (Units.mk0 3 three_ne_zero)

/-! ### Existence and uniqueness -/

/-- The notion is `LinkPoly.IsKauffmanLambda` for the parameters `a` and `z` equal to the two
variables. -/
theorem isKauffmanRegularIsotopyPolynomial_iff (a : (ℤ[T;T⁻¹][T;T⁻¹])ˣ)
    (ha : (a : ℤ[T;T⁻¹][T;T⁻¹]) = C (T 1)) :
    IsKauffmanRegularIsotopyPolynomial Λ ↔ IsKauffmanLambda a (T 1) Λ := by
  constructor
  · rintro ⟨a', ha', h⟩
    obtain rfl : a' = a := Units.ext (ha'.trans ha.symm)
    exact h
  · exact fun h => ⟨a, ha, h⟩

/-- Kauffman's regular isotopy polynomial exists. -/
theorem exists_isKauffmanRegularIsotopyPolynomial :
    ∃ Λ, IsKauffmanRegularIsotopyPolynomial Λ := by
  have h : (T 1 : ℤ[T;T⁻¹][T;T⁻¹]) * (C (T 1 + T (-1)) * T (-1) - 1 + 1) =
      (varA : ℤ[T;T⁻¹][T;T⁻¹]) + ((varA⁻¹ : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) := by
    have h1 : (T 1 : ℤ[T;T⁻¹][T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; simp
    change _ = C (T 1) + C (T (-1))
    rw [map_add]
    linear_combination (C (T 1) + C (T (-1))) * h1
  obtain ⟨Λ, hΛ⟩ := exists_isKauffmanLambda varA (T 1) _ h
  exact ⟨Λ, varA, rfl, hΛ⟩

/-- Kauffman's regular isotopy polynomial is unique: two functions with its properties take the
same value on every diagram of a link. -/
theorem IsKauffmanRegularIsotopyPolynomial.eq (h : IsKauffmanRegularIsotopyPolynomial Λ)
    (h' : IsKauffmanRegularIsotopyPolynomial Λ') (D : PD)
    (hne : 0 < D.numCrossings + D.loops) : Λ D = Λ' D := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨a', ha', h'⟩ := h'
  obtain rfl : a' = a := Units.ext (ha'.trans ha.symm)
  exact h.eq_of_isPlanar (isUnit_T 1).isRegular.left h' D D.isPlanar hne

/-! ### Values -/

/-- The polynomial of a circle without crossings is `1`. -/
theorem unknot_eq (h : IsKauffmanRegularIsotopyPolynomial Λ) : Λ unknot = 1 := by
  obtain ⟨a, -, h⟩ := h
  exact h.2.1 unknot rfl rfl

/-- The polynomial of the diagram of the unknot with one positive crossing is `a`, that of the
diagram with one negative crossing is `a⁻¹`. -/
theorem kink_eq (h : IsKauffmanRegularIsotopyPolynomial Λ) :
    Λ kink = C (T 1) ∧ Λ kinkNeg = C (T (-1)) := by
  obtain ⟨a, ha, h⟩ := h
  have hinv : ((a⁻¹ : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) = C (T (-1)) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [ha, ← map_mul, ← T_add]
    simp
  have h := isKauffmanLambda_iff.1 h
  have key := skein_values Λ a ((a⁻¹ : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) (T 1) 1
    (fun D D' _ _ => h.1 D D') h.2.1 (fun D D' _ _ => h.2.2.1 D D')
    (fun D D' _ _ => h.2.2.2.1 D D')
    (fun Dp Dm D0 Di _ _ _ _ => by simpa only [one_mul] using h.2.2.2.2 Dp Dm D0 Di)
  exact ⟨key.1.trans ha, key.2.1.trans hinv⟩

/-- The polynomial tells the two diagrams of the unknot with one crossing apart: it is an
invariant of regular isotopy, not of isotopy. -/
theorem kink_ne_kinkNeg (h : IsKauffmanRegularIsotopyPolynomial Λ) : Λ kink ≠ Λ kinkNeg := by
  rw [(kink_eq h).1, (kink_eq h).2]
  intro h1
  have h2 := congrArg evalTwoThree h1
  simp [evalTwoThree] at h2
  norm_num at h2

/-- The polynomials of two circles, of the standard diagram of the Hopf link and of the standard
diagram of the left-handed trefoil: `(a + a⁻¹) z⁻¹ - 1`, `(a + a⁻¹) (z - z⁻¹) + 1` and
`(a + a⁻¹) z ^ 2 + (1 + a ^ 2) z - a - 2 a⁻¹`. -/
theorem unlink_hopf_trefoilLeft_eq (h : IsKauffmanRegularIsotopyPolynomial Λ) :
    Λ (unlink 2) = (C (T 1) + C (T (-1))) * T (-1) - 1 ∧
      Λ hopf = (C (T 1) + C (T (-1))) * (T 1 - T (-1)) + 1 ∧
      Λ trefoilLeft =
        (C (T 1) + C (T (-1))) * T 2 + (1 + C (T 2)) * T 1 - C (T 1) - 2 * C (T (-1)) := by
  obtain ⟨a, ha, h⟩ := h
  have hinv : ((a⁻¹ : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) = C (T (-1)) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [ha, ← map_mul, ← T_add]
    simp
  have h := isKauffmanLambda_iff.1 h
  have key := skein_values Λ a ((a⁻¹ : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) (T 1) 1
    (fun D D' _ _ => h.1 D D') h.2.1 (fun D D' _ _ => h.2.2.1 D D')
    (fun D D' _ _ => h.2.2.2.1 D D')
    (fun Dp Dm D0 Di _ _ _ _ => by simpa only [one_mul] using h.2.2.2.2 Dp Dm D0 Di)
  rw [ha, hinv] at key
  obtain ⟨-, -, k1, k2, k3⟩ := key
  have hz : (T 1 : ℤ[T;T⁻¹][T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; simp
  have hz2 : (T 2 : ℤ[T;T⁻¹][T;T⁻¹]) = T 1 * T 1 := by rw [← T_add]; rfl
  have ha2 : (C (T 2) : ℤ[T;T⁻¹][T;T⁻¹]) = C (T 1) * C (T 1) := by
    rw [← map_mul, ← T_add]; rfl
  have e1 : Λ (unlink 2) = (C (T 1) + C (T (-1))) * T (-1) - 1 := by
    linear_combination T (-1) * k1 + (-Λ (unlink 2) - 1) * hz
  have e2 : Λ hopf = (C (T 1) + C (T (-1))) * (T 1 - T (-1)) + 1 := by
    linear_combination k2 - e1
  refine ⟨e1, e2, ?_⟩
  rw [hz2, ha2]
  linear_combination k3 + T 1 * e2 - (C (T 1) + C (T (-1))) * hz

/-! ### Functions that are not the polynomial -/

/-- A constant is not Kauffman's regular isotopy polynomial. -/
theorem not_isKauffmanRegularIsotopyPolynomial_const (p : ℤ[T;T⁻¹][T;T⁻¹]) :
    ¬ IsKauffmanRegularIsotopyPolynomial fun _ => p := fun h =>
  kink_ne_kinkNeg h rfl

/-! ### Substitution -/

/-- Substituting units `a'` and `z'` of a commutative ring for the two variables in Kauffman's
regular isotopy polynomial gives a function with the properties of Kauffman's invariant of regular
isotopy for the parameters `a'` and `z'`. -/
theorem IsKauffmanRegularIsotopyPolynomial.isKauffmanLambda_eval₂ {R : Type*} [CommRing R]
    (h : IsKauffmanRegularIsotopyPolynomial Λ) (a' z' : Rˣ) :
    IsKauffmanLambda a' (z' : R) fun D => eval₂ (eval₂ (Int.castRingHom R) a') z' (Λ D) := by
  obtain ⟨a, ha, h⟩ := h
  have key := KauffmanSanity.isKauffmanLambda_map (eval₂ (eval₂ (Int.castRingHom R) a') z') h
  have e1 : Units.map ((eval₂ (eval₂ (Int.castRingHom R) a') z' :
      ℤ[T;T⁻¹][T;T⁻¹] →+* R) : ℤ[T;T⁻¹][T;T⁻¹] →* R) a = a' := by
    refine Units.ext ?_
    change eval₂ (eval₂ (Int.castRingHom R) a') z' (a : ℤ[T;T⁻¹][T;T⁻¹]) = a'
    rw [ha, eval₂_C, eval₂_T, zpow_one]
  have e2 : eval₂ (eval₂ (Int.castRingHom R) a') z' (T 1 : ℤ[T;T⁻¹][T;T⁻¹]) = z' := by
    rw [eval₂_T, zpow_one]
  rw [e1, e2] at key
  exact key

end KauffmanRegularIsotopySanity

end LinkPoly
