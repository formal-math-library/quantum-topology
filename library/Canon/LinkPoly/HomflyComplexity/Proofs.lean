import Canon.LinkPoly.HomflyComplexity.Statements
import Canon.Lemmas.HomflyComplexity.EightValues
import Canon.Lemmas.HomflyComplexity.PaddedFP
import Canon.Lemmas.HomflyComplexity.PaddedHardness
import Canon.Lemmas.HomflyComplexity.WholePolynomial
import Canon.Lemmas.JonesCounting.ReductionRoot
import Canon.Lemmas.JonesDichotomy.ReductionGeneric

/-!
# The complexity of computing the HOMFLY-PT polynomial

The proof of the statement of `Canon/LinkPoly/HomflyComplexity/Statements.lean` from the lemmas
of `Canon/Lemmas/HomflyComplexity`, `Canon/Lemmas/JonesCounting` and
`Canon/Lemmas/JonesDichotomy`: at the points `(a₀, z₀) = (t⁻¹, t ^ (1 / 2) - t ^ (-1 / 2))` the
HOMFLY-PT polynomial takes the values of the Jones polynomial, whose evaluation is computed in
polynomial time at the eight numbers of the statement and is #P-hard at every other number.
-/

/- The statement is read with the complex numbers as a normed field, as in the file of the
statements: the lemmas below import C⋆-algebras, whose structure would be found first. -/
attribute [local instance 50] CStarAlgebra.toNormedRing CommCStarAlgebra.toNormedCommRing

namespace LinkPoly

open IntermediateField

/-- Burton, §1: computing the HOMFLY-PT polynomial of an oriented link diagram is #P-hard, and
so is evaluating it at a fixed point `(a₀, z₀) = (t⁻¹, t ^ (1 / 2) - t ^ (-1 / 2))` of a number
field, unless `t` is one of the eight numbers `±1`, `±i`, `±e ^ (2 π i / 3)`,
`±e ^ (4 π i / 3)`; at these the evaluation is computed in polynomial time, and at `t = 1` the
value is that of the Jones polynomial at `t ^ (1 / 2) = ±1`. The inputs are the record words of
the oriented diagrams with a component, numbered as a planar-diagram code numbers them; a value
at a point is written in a basis of the field, every numeral padded to a width that is a
polynomial in the length of the input.

Route: the source gives no proof: it cites Jaeger, Vertigan and Welsh, and Welsh, whose proof
reduces from the Tutte polynomial of planar graphs by Vertigan's theorem. The proof here goes
through the Jones polynomial and does not use the Tutte polynomial. Specialisation: every code is a
diagram on the sphere, and the HOMFLY-PT polynomial is the only invariant with its skein relation,
so at `(a₀, z₀)` its value on a diagram with a component is the value of the Jones polynomial at
`t ^ (1 / 2) = σ`, where `σ = (a₀⁻¹ - 1) z₀⁻¹` is a unit of the field with complex value
`t ^ (1 / 2)` (`LinkPoly.exists_unit_eval₂_homflyPT_eq_eval₂_jones`); the eight numbers are the
numbers with a power `2`, `3`, `4` or `6` equal to one (`LinkPoly.mem_eightValues_iff`). Widths: the
numerators and denominators of the coordinates of a value are below `2 ^ p₀(ℓ)` for a polynomial
`p₀` (`LinkPoly.exists_polynomial_coordinates_eval₂_jones_lt`), and the other clauses hold for every
polynomial. Polynomial time (`LinkPoly.inFP_paddedCoordinateCode_jones_of_pow_eq_one`): the value is
an integer combination of powers of `σ` whose coefficients are computed from the numbers of the
record word (`JonesCounting.exists_polyTime_eval₂_jones_of_root`: the number of components at the
sixth roots of unity, a determinant of the Tait graph by the matrix-tree theorem at `σ ^ 2 = -1`,
Gauss sums modulo `4` and `3` of its Laplacian at `σ ^ 4 = -1` and `σ ^ 4 - σ ^ 2 + 1 = 0`), and the
coordinates in lowest terms are written padded (`Complexity.PolyTime.map_coordinateList_sum_zsmul`,
`Complexity.inFP_of_polyTime_word`). Hardness: every function in #P is computed in polynomial time
from the answers to a list of questions (`Complexity.QueryReducible`) about the value of the Jones
polynomial of alternating diagrams at any other point: at a root of unity by one question, the plat
closure of the braid word of a quantum circuit, read with exponential accuracy
(`JonesCounting.queryReducible_jones_alternating_of_root`), and at a point that is no root of unity
by exact interpolation in the numbers of twists of a network of gadgets in the Temperley-Lieb path
model that counts the satisfying assignments of a formula
(`JonesDichotomy.queryReducible_jones_alternating_of_not_root`). Such a reduction is carried to the
record words and the padded coordinates in the basis of the field: the questions are cut at their
last comma and are the words of diagrams numbered as the statement asks
(`Diagram.PD.exists_normalised_recordCode_eq`, `JonesCounting.jones_eq_of_recordCode_eq`), the
answers are read in a basis of `ℚ(t ^ (1 / 2))` whose coordinates are among those of the basis of
the field (`Complexity.QueryReducible.transfer`,
`LinkPoly.sharpPHard_padded_jones_of_queryReducible`). The whole polynomial: its list of monomials
gives its value at `(a, z) = (1 / 4, 3 / 2)`, the value of the Jones polynomial at
`t ^ (1 / 2) = 2`, in polynomial time, the exponents being bounded by the size of the diagram
(`LinkPoly.sharpPHard_monomialCode_homflyPT_of_jones`, `LinkPoly.monomialBounded_homflyPT`,
`Complexity.exists_polyTime_repr_eval₂_monomialCode`).

Departures: no Tutte polynomial and no graph on the side of hardness; the questions are plat
closures of braid words only; the polynomial-time clauses compute with the Tait graph of the
diagram. -/
theorem homflyPT_complexity_proved {F : Subfield ℂ} [NumberField F] {m : ℕ}
    (β : Module.Basis (Fin m) ℚ F) :
    let Input : Type := {x : Σ D : Diagram.PD, D.Orientation // 0 < x.1.numComponentsB ∧
      (∀ c, x.1.isOver ((c, 0) : Fin x.1.numCrossings × ZMod 4) = false ∧
        x.2.out ((c, 0) : Fin x.1.numCrossings × ZMod 4) = false) ∧
      ∀ i, x.2.loopDir i = true}
    let enc : Input → List Computability.Γ' := fun x => x.1.1.recordCode x.1.2
    Complexity.SharpPHard enc Complexity.monomialCode (fun x => homflyPT x.1.1 x.1.2) ∧
    (∀ (a₀ z₀ : Fˣ) (t s : ℂ), t ≠ 0 → s ^ 2 = t → ((a₀ : F) : ℂ) = t⁻¹ →
        ((z₀ : F) : ℂ) = s - s⁻¹ →
      (t ∉ ({1, -1, Complex.I, -Complex.I, Complex.exp (2 * Real.pi * Complex.I / 3),
          -Complex.exp (2 * Real.pi * Complex.I / 3), Complex.exp (4 * Real.pi * Complex.I / 3),
          -Complex.exp (4 * Real.pi * Complex.I / 3)} : Set ℂ) →
        ∃ p : Polynomial ℕ,
          (∀ (x : Input) (i : Fin m),
            (β.repr (LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (Int.castRingHom F) a₀) z₀
              (homflyPT x.1.1 x.1.2)) i).num.natAbs < 2 ^ p.eval (enc x).length ∧
            (β.repr (LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (Int.castRingHom F) a₀) z₀
              (homflyPT x.1.1 x.1.2)) i).den < 2 ^ p.eval (enc x).length) ∧
          Complexity.SharpPHard enc (fun u : List Computability.Γ' => u)
            (fun x => Complexity.paddedCoordinateCode β (p.eval (enc x).length)
              (LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (Int.castRingHom F) a₀) z₀
                (homflyPT x.1.1 x.1.2)))) ∧
      (t ∈ ({1, -1, Complex.I, -Complex.I, Complex.exp (2 * Real.pi * Complex.I / 3),
          -Complex.exp (2 * Real.pi * Complex.I / 3), Complex.exp (4 * Real.pi * Complex.I / 3),
          -Complex.exp (4 * Real.pi * Complex.I / 3)} : Set ℂ) →
        ∃ p : Polynomial ℕ,
          (∀ (x : Input) (i : Fin m),
            (β.repr (LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (Int.castRingHom F) a₀) z₀
              (homflyPT x.1.1 x.1.2)) i).num.natAbs < 2 ^ p.eval (enc x).length ∧
            (β.repr (LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (Int.castRingHom F) a₀) z₀
              (homflyPT x.1.1 x.1.2)) i).den < 2 ^ p.eval (enc x).length) ∧
          Complexity.InFP enc (fun u : List Computability.Γ' => u)
            (fun x => Complexity.paddedCoordinateCode β (p.eval (enc x).length)
              (LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (Int.castRingHom F) a₀) z₀
                (homflyPT x.1.1 x.1.2))))) ∧
    (∀ s : Fˣ, s ^ 2 = 1 →
      ∃ p : Polynomial ℕ,
        (∀ (x : Input) (i : Fin m),
          (β.repr (LaurentPolynomial.eval₂ (Int.castRingHom F) s
            (jones x.1.1 x.1.2)) i).num.natAbs < 2 ^ p.eval (enc x).length ∧
          (β.repr (LaurentPolynomial.eval₂ (Int.castRingHom F) s (jones x.1.1 x.1.2)) i).den <
              2 ^ p.eval (enc x).length) ∧
        Complexity.InFP enc (fun u : List Computability.Γ' => u)
          (fun x => Complexity.paddedCoordinateCode β (p.eval (enc x).length)
            (LaurentPolynomial.eval₂ (Int.castRingHom F) s (jones x.1.1 x.1.2)))) := by
  intro Input enc
  refine ⟨sharpPHard_monomialCode_homflyPT_of_jones fun s hs b g hg =>
      JonesDichotomy.queryReducible_jones_alternating_of_not_root (ω := 4) (by norm_num)
        (fun ⟨m, hm, h⟩ => by
          have h' : (4 : ℝ) ^ m = 1 := by exact_mod_cast h
          exact absurd h' (ne_of_gt (one_lt_pow₀ (by norm_num) hm.ne'))) s hs b hg,
    fun a₀ z₀ t s ht hs ha hz => ?_, fun s hs => ?_⟩
  · obtain ⟨σ, hσ, hval⟩ := exists_unit_eval₂_homflyPT_eq_eval₂_jones a₀ z₀ t s ht hs ha hz
    obtain ⟨p₀, hp₀⟩ := exists_polynomial_coordinates_eval₂_jones_lt β σ
    have e : ∀ x : Input,
        LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (Int.castRingHom F) a₀) z₀
          (homflyPT x.1.1 x.1.2) =
        LaurentPolynomial.eval₂ (Int.castRingHom F) σ (jones x.1.1 x.1.2) :=
      fun x => hval _ _ x.2.1
    have ht' : ((σ : F) : ℂ) ^ 2 = t := by rw [hσ, hs]
    simp only [e]
    refine ⟨fun hnot => ⟨p₀, fun x i => hp₀ p₀ (fun _ => le_rfl) x.1.1 x.1.2 i, ?_⟩,
      fun hmem => ⟨p₀, fun x i => hp₀ p₀ (fun _ => le_rfl) x.1.1 x.1.2 i, ?_⟩⟩
    · have hnot' : ¬ ∃ k ∈ ({2, 3, 4, 6} : Finset ℕ), t ^ k = 1 :=
        fun hk => hnot ((mem_eightValues_iff t).2 hk)
      have hs0 : (⟨s, mem_adjoin_simple_self ℚ s⟩ : ℚ⟮s⟯) ≠ 0 := by
        intro h0
        have hs' : s = 0 := congrArg Subtype.val h0
        exact ht (by rw [← hs, hs']; simp)
      refine sharpPHard_padded_jones_of_queryReducible β σ hσ (Units.mk0 _ hs0) rfl
        (fun b g hg => ?_) p₀
      by_cases hroot : ∃ m : ℕ, 0 < m ∧ t ^ m = 1
      · exact JonesCounting.queryReducible_jones_alternating_of_root hs hroot hnot' _ rfl b hg
      · exact JonesDichotomy.queryReducible_jones_alternating_of_not_root hs hroot _ rfl b hg
    · obtain ⟨k, hk₁, hk₂⟩ := (mem_eightValues_iff t).1 hmem
      rw [← ht'] at hk₂
      exact inFP_paddedCoordinateCode_jones_of_pow_eq_one β σ
        ⟨k, hk₁, Subtype.ext (by simpa using hk₂)⟩ p₀
  · obtain ⟨p₀, hp₀⟩ := exists_polynomial_coordinates_eval₂_jones_lt β s
    refine ⟨p₀, fun x i => hp₀ p₀ (fun _ => le_rfl) x.1.1 x.1.2 i, ?_⟩
    have h1 : (s : F) ^ 2 = 1 := by
      have := congrArg Units.val hs
      simpa using this
    exact inFP_paddedCoordinateCode_jones_of_pow_eq_one β s
      ⟨2, by simp, by rw [h1, one_pow]⟩ p₀

end LinkPoly
