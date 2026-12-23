import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-!
# The contraction of a third exterior power by a form

A bilinear form on a module `M` contracts two of the three entries of an element of `Λ³M` and
leaves an element of `M`.  For the intersection form of a surface this is the map through which
the Johnson homomorphism gives a crossed homomorphism with values in the first homology.

## Main definitions

* `exteriorPower.tripleContraction Q`: the map `Λ³M → M`.
-/

noncomputable section

namespace exteriorPower

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The alternating map
`(a, b, c) ↦ (Q(a,b) - Q(b,a)) c + (Q(b,c) - Q(c,b)) a + (Q(c,a) - Q(a,c)) b`. -/
def tripleContractionMap (Q : LinearMap.BilinForm R M) : M [⋀^Fin 3]→ₗ[R] M where
  toFun v := (Q (v 0) (v 1) - Q (v 1) (v 0)) • v 2 + (Q (v 1) (v 2) - Q (v 2) (v 1)) • v 0 +
    (Q (v 2) (v 0) - Q (v 0) (v 2)) • v 1
  map_update_add' {inst} v i x y := by
    obtain rfl : inst = instDecidableEqFin 3 := Subsingleton.elim _ _
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals (simp [Function.update_of_ne]; module)
  map_update_smul' {inst} v i r x := by
    obtain rfl : inst = instDecidableEqFin 3 := Subsingleton.elim _ _
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals (simp [Function.update_of_ne]; module)
  map_eq_zero_of_eq' v i j h hij := by
    fin_cases i <;> fin_cases j <;> simp_all <;> module

/-- The **contraction** `Λ³M → M` by the bilinear form `Q`:
`a ∧ b ∧ c ↦ (Q(a,b) - Q(b,a)) c + (Q(b,c) - Q(c,b)) a + (Q(c,a) - Q(a,c)) b`.
For an alternating form, with `a·b = Q(a,b)`, this is
`a ∧ b ∧ c ↦ 2((a·b) c + (b·c) a + (c·a) b)`.

See more: Morita, Families of Jacobian manifolds and characteristic classes of surface bundles I (1989)
Convention: Morita's map with its factor two, `C(a∧b∧c) = 2((a·b)c + (b·c)a + (c·a)b)`, so that his crossed homomorphism is `C ∘ τ₁` on the Torelli group; written antisymmetrised, which defines it for every bilinear form and agrees with this for an alternating one. -/
def tripleContraction (Q : LinearMap.BilinForm R M) : ⋀[R]^3 M →ₗ[R] M :=
  alternatingMapLinearEquiv (tripleContractionMap Q)

end exteriorPower
