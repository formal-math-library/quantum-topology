import Canon.LinearAlgebra.BilinearForm.Discriminant
import Canon.LinearAlgebra.BilinearForm.Discriminant.Sanity

namespace NT.Witnesses.LinearAlgebra.BilinearForm.Discriminant

/-- The hyperbolic plane `(ℚ², ψ)`, `ψ(x, y) = x₀ y₁ - x₁ y₀`: the standard symplectic space of
dimension `2` over `ℚ` (Gram matrix `!![0, 1; -1, 0]`, determinant `1`).
Catalogue: nt-def-symplectic-vector-space. -/
noncomputable def h2 : SymplecticSpace ℚ (Fin 2 → ℚ) where
  form := discSanityStdSymplecticForm ℚ
  isAlt := by
    intro x
    rw [discSanityStdSymplecticForm_apply]
    ring
  nondegenerate := by
    rw [discSanityStdSymplecticForm, LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero,
      Matrix.det_fin_two_of]
    norm_num
  finiteDimensional := inferInstance

/-- The form of `h2` is the standard one: `ψ(e₀, e₁) = 1`. -/
theorem h2_form_e0_e1 : h2.form ![1, 0] ![0, 1] = 1 := by
  rw [h2, discSanityStdSymplecticForm_apply]
  simp

end NT.Witnesses.LinearAlgebra.BilinearForm.Discriminant

