/-
The polynomial ring with the Chebyshev polynomials as a representation ring of quantum `sl₂`
whose scalars are all the elements of the ring of values.
-/
import Canon.Lemmas.Chebyshev.SMulS
import Canon.RepresentationTheory.QuantumGroup.SlTwo.RepresentationRing
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# The Chebyshev model of the representation ring, with all scalars

The coloured Jones polynomial on the representation ring takes its scalars in a subring of the
ring `B` of values.  When every element of `B` is a scalar, the subring is `⊤`, and the polynomial
ring `B[X]` with the Chebyshev polynomials `S_n` as the classes `V_n` is a model of the
representation ring over it.
-/

open Polynomial

namespace QuantumSl2

/-- The polynomial ring `B[X]`, as an algebra over the subring `⊤` of all elements of `B`, with
the Chebyshev polynomials `S_n` as the classes `V_n`, is the representation ring of quantum
`sl₂` with scalars in `B`: here `V₁ = X`. -/
theorem IsRepresentationRing.chebyshev_top (B : Type*) [CommRing B] :
    IsRepresentationRing (⊤ : Subring B) fun n : ℕ => Chebyshev.S B n where
  linearIndependent :=
    (Chebyshev.linearIndependent_S B).restrict_scalars (R := (⊤ : Subring B))
      fun a b h => Subtype.ext (by simpa [Subring.smul_def] using h)
  span_range := by
    rw [← Submodule.restrictScalars_span (⊤ : Subring B) B
      (fun b => ⟨⟨b, Subring.mem_top b⟩, rfl⟩), Chebyshev.span_range_S B,
      Submodule.restrictScalars_top]
  mul := fun m n => Chebyshev.S_mul_S B m n

end QuantumSl2
