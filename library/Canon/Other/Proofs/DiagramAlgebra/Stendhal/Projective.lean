import Canon.Other.Proofs.Category.GradedProjective.Shift
import Canon.Other.Proofs.DiagramAlgebra.Stendhal.Grading
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DirectSum.Module

/-!
# Projective modules of Webster's tensor product algebras and their Grothendieck group

`K₀(T^lam)` is the direct sum over the colour contents `ν` of the Grothendieck groups of finitely
generated graded projective modules over the parts of `T^lam`, and each Stendhal triple gives a
projective module.

## Main definitions

* `Canon.TensorProductAlgebra.K0 P lam`: the Grothendieck group `K₀(T^lam)`.
* `Canon.TensorProductAlgebra.K0.of`: the class of a projective module.
* `Canon.TensorProductAlgebra.projective P lam w`: the projective module of a triple.
-/

noncomputable section

namespace Canon.TensorProductAlgebra

universe u v

variable {I : Type u} {k : Type v} [CommRing k] {D : CartanDatum I} (P : KLRParameters D k)
  {ℓ : ℕ} (lam : Fin ℓ → I → ℕ)

/-- The Grothendieck group of finitely generated graded projective modules over `T^lam`, as the
sum over the colour contents `ν` of the black strands, each cut out by a central idempotent. It is
a `ℤ[q, q⁻¹]`-module by grading shift, with `q ^ i [A] = [A(i)]` on right modules, where
`A(i)_n = A_{i + n}`.




-/
abbrev K0 : Type (max 1 u v) :=
  ModuleCat.of (LaurentPolynomial ℤ)
    (DirectSum (I →₀ ℕ) fun ν => GradedProjective.K0 (degreePiece P lam ν))

open scoped Classical in
/-- The class `[M]` in `K₀(T^lam)` of a finitely generated graded projective module over the part
of colour content `ν`.



-/
def K0.of {ν : I →₀ ℕ} (M : GradedProjective (degreePiece P lam ν)) : K0 P lam :=
  DirectSum.lof (LaurentPolynomial ℤ) _ _ ν (GradedProjective.K0.of M)

/-- The graded projective module `P_κ^i = T^lam e(i, κ)` of a Stendhal triple, cut out by its
idempotent `e(i, κ)`, the crossingless diagram without dots, and not shifted.



-/
def projective {ν : I →₀ ℕ} (w : Stendhal.Triple ν ℓ) :
    GradedProjective (degreePiece P lam ν) :=
  GradedProjective.ofIdempotent 0 (e P lam w) (e_mem_degreePiece P lam w) (e_mul_self P lam w)

end Canon.TensorProductAlgebra

end
