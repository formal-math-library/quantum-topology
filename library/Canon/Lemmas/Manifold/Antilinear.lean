/-
The component of type `(0, k)` of a real alternating form on a complex vector space.
-/
import Canon.Manifold.Dolbeault

/-!
# Conjugate linear alternating forms

A form of type `(0, k)` is conjugate homogeneous in every argument; that
`Manifold.antilinearPart` is a projection onto these forms is in
`Canon/Lemmas/Manifold/Dolbeault/AntilinearPart.lean`.
-/

open Complex (I)
open scoped ComplexConjugate

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {k : ℕ}

/-- A form of type `(0, k)` is conjugate homogeneous in every argument. -/
theorem IsAntilinearForm.map_update_smul {η : E [⋀^Fin k]→L[ℝ] V} (hη : IsAntilinearForm η)
    (v : Fin k → E) (j : Fin k) (c : ℂ) :
    η (Function.update v j (c • v j)) = conj c • η v := by
  have hc : c • v j = c.re • v j + c.im • (I • v j) := by
    conv_lhs => rw [← Complex.re_add_im c, add_smul, mul_smul]
    simp [Complex.coe_smul]
  rw [hc, η.map_update_add, η.map_update_smul, η.map_update_smul, Function.update_eq_self,
    hη v j, ← Complex.coe_smul c.re, ← Complex.coe_smul c.im, smul_neg, smul_smul, ← neg_smul,
    ← add_smul]
  congr 1
  apply Complex.ext <;> simp

end Manifold

end
