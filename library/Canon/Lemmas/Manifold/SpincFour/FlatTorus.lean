/-
The flat four-torus with its product spin-c structure.
-/
import Canon.Lemmas.Manifold.SpincFour.FlatTorusStructure
import Canon.Manifold.SpincFour.Connection

/-!
# The product spin-c structure of the flat four-torus

With one frame the matrices `Manifold.SpincStructureFour.flatMatrix` are a spin-c structure on
the torus `ℝ⁴ / ℤ⁴` for the flat metric and the standard orientation.

## Main definitions

* `Manifold.SpincStructureFour.flatTorusConnection θ hθ`: the connection of a smooth real one-form
  on the trivial determinant line.
-/

open Matrix Module Set
open Complex (I)
open scoped Manifold ContDiff Matrix

noncomputable section

namespace Manifold.SpincStructureFour

/-- A smooth real one-form on the torus as a connection on the trivial determinant line. -/
def flatTorusConnection
    (θ : (q : FlatTorus 4) → TangentSpace (𝓡 4) q [⋀^Fin 1]→L[ℝ] ℝ)
    (hθ : IsSmoothForm (𝓡 4) θ) : DeterminantConnection flatTorus where
  form _ := θ
  contDiffOn_form _ x₀ := (hθ x₀).mono inter_subset_left
  mfderiv_det_coordPlus _ _ x _ v := by
    change (mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (fun _ : FlatTorus 4 => (1 : Matrix (Fin 2) (Fin 2) ℂ).det) x v
      : ℂ) = _
    simp [mfderiv_const]
    rfl

/-- A constant one-form on the torus is smooth. -/
theorem isSmoothForm_const (α : EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ) :
    IsSmoothForm (𝓡 4) (fun _ : FlatTorus 4 => α) :=
  (FlatTorus.isSmoothForm_iff _).2 contDiff_const

/-- Every smooth map to two-spinors is a smooth positive spinor of the product structure. -/
theorem mem_plusSections_flatTorus {ψ : FlatTorus 4 → Fin 2 → ℂ}
    (hψ : ContMDiff (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) ∞ ψ) : ψ ∈ flatTorus.plusSections := fun _ =>
  hψ.contMDiffOn.congr fun x _ => one_mulVec (ψ x)

/-- Constant spinors are smooth sections. -/
theorem const_mem_plusSections (c : Fin 2 → ℂ) :
    (fun _ => c) ∈ flatTorus.plusSections :=
  mem_plusSections_flatTorus contMDiff_const

end Manifold.SpincStructureFour
