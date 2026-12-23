import Canon.Complexity.Counting
import Canon.Complexity.Encoding
import Canon.Diagram.RecordCode
import Canon.LinkPoly.HomflyPolynomial
import Canon.LinkPoly.Jones
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.NumberTheory.NumberField.Basic

/-!
# The complexity of computing the HOMFLY-PT polynomial

The input is an oriented link diagram with at least one component, presented as its planar-diagram
code presents it (the ends at each crossing numbered from the one where the under strand enters,
every component without crossings with the direction `true`) and written as the word
`Diagram.PD.recordCode`.  The word is injective on these diagrams
(`Diagram.PD.recordCode_injective`), and no diagram is lost: renumbering the ends at the crossings
and redirecting the components without crossings carries every oriented diagram onto one of
them, with the same word (`Diagram.PD.exists_recordCode_eq`); both are proved in
`Canon/Diagram/RecordCode/Sanity.lean`.  The output is either the whole
polynomial `LinkPoly.homflyPT`, written as the list of its monomials (`Complexity.monomialCode`), or
its value at a fixed point `(a₀, z₀)` of a number field, written by the numerators and denominators
of its coordinates in a fixed basis, padded to a width that is polynomial in the length of the
input (`Complexity.paddedCoordinateCode`).
-/

namespace LinkPoly

/-- Computing the HOMFLY-PT polynomial of an oriented link diagram is #P-hard, and so is
evaluating it at a fixed point `(a₀, z₀) = (t⁻¹, t ^ (1 / 2) - t ^ (-1 / 2))` of a number field
unless `t` is one of the eight numbers `±1`, `±i`, `±e ^ (2 π i / 3)`, `±e ^ (4 π i / 3)`; at these
eight points the evaluation is computed in polynomial time.  An input (`Input`) is an oriented
diagram with at least one component, presented as its planar-diagram code presents it, and `enc`
writes it as the word `Diagram.PD.recordCode`.

* The problem that sends the word of a diagram to the list of monomials of its polynomial is
  #P-hard.
* Let `F` be a number field with a basis `β` over `ℚ`, and let `a₀ = t⁻¹` and `z₀ = s - s⁻¹` be
  points of `F`, for complex numbers `s` and `t` with `s ^ 2 = t ≠ 0`.  Values are written in the
  basis `β` with every numerator and denominator padded to `p (ℓ)` binary digits, for a polynomial
  `p` in the length `ℓ` of the input word that leaves room for all of them.  If `t` is not one of
  the eight numbers, then for some such `p` the evaluation at `(a₀, z₀)` is #P-hard.
* If `t` is one of the eight numbers and `t ≠ 1`, then for some such `p` the evaluation at
  `(a₀, z₀)` is computed in time polynomial in `ℓ`.  For `t = 1`, where `z₀ = 0`, the same holds
  for the value at `t = 1` of the Jones polynomial, with `s = ±1` as the value of `t ^ (1 / 2)`.

Catalogue: qt-thm-computing-the-homfly-pt-polynomial-is-sharp-p-hard
Convention: a valid non-empty code is a diagram with a component, each crossing numbered from the end where the under strand enters, free circles with direction true; a₀, z₀ are units, as for t ≠ 0, 1; at t = 1 the output is the Jones value at s = ±1; p fits when numerators and denominators are below 2 ^ p(ℓ).
First proved or stated (we believe): Jaeger, Vertigan, Welsh (1990), On the computational complexity of the Jones and Tutte polynomials; Vertigan (1991), On the computational complexity of Tutte, Jones, Homfly and Kauffman invariants [thesis]; Vertigan (2005), The computational complexity of Tutte invariants for planar graphs. -/
theorem homflyPT_complexity {F : Subfield ℂ} [NumberField F] {m : ℕ}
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
            (LaurentPolynomial.eval₂ (Int.castRingHom F) s (jones x.1.1 x.1.2)))) := sorry

end LinkPoly
