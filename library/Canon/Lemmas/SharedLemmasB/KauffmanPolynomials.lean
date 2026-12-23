/-
The Kauffman polynomial of oriented diagrams from the regular isotopy polynomial.
-/
import Canon.LinkPoly.KauffmanRegularIsotopy

/-!
# The Kauffman polynomial and the regular isotopy polynomial

The two-variable Kauffman polynomial `F` of oriented link diagrams (`LinkPoly.IsKauffmanF`) is
`a ^ (-w)` times the regular isotopy polynomial `Λ` of unoriented diagrams
(`LinkPoly.IsKauffmanRegularIsotopyPolynomial`), where `w` is the writhe.

## Main results

* `SharedLemmasB.KauffmanPolynomials.isKauffmanF_iff`
-/

open Diagram LaurentPolynomial LinkPoly

namespace SharedLemmasB.KauffmanPolynomials

/-- With the two variables as parameters, `F` is the Kauffman polynomial exactly when it is the
regular isotopy polynomial corrected by the writhe. -/
theorem isKauffmanF_iff (a : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) (ha : (a : ℤ[T;T⁻¹][T;T⁻¹]) = C (T 1))
    (F : (Σ D : PD, D.Orientation) → ℤ[T;T⁻¹][T;T⁻¹]) :
    IsKauffmanF a (T 1) F ↔ ∃ Λ, IsKauffmanRegularIsotopyPolynomial Λ ∧
      ∀ (D : PD) (o : D.Orientation), IsPlanarPairing D.edge →
        F ⟨D, o⟩ = ((a ^ (-D.writhe o) : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) * Λ D := by
  refine exists_congr fun Λ => and_congr_left fun _ => ⟨fun h => ⟨a, ha, h⟩, ?_⟩
  rintro ⟨a', ha', h⟩
  rwa [← Units.ext (ha'.trans ha.symm)]

end SharedLemmasB.KauffmanPolynomials
