/-
The product spin-c structure of the flat four-torus read in two frames.
-/
import Canon.Lemmas.Manifold.SpincFour.FlatTorusConnection
import Canon.Lemmas.Manifold.SpincFour.FlatTorusFrames

/-!
# Two frames for the product structure of the flat torus

The product spin-c structure of `ℝ⁴ / ℤ⁴` is read in the standard frame and in the frame of `S⁺`
twisted by `diag(χ, 1)`, where `χ` winds once round the first coordinate.  The transition
determinant is `χ`, so the forms of a connection on the determinant line differ by `2π dx₀`.  In
the twisted frame the spin connection of the connection with form `α` has the matrices
`i β diag(1, 0) + i (α - β) / 2` and `i (α - β) / 2`, with `β = 2π dx₀`.

## Main definitions

* `Manifold.SpincStructureFour.twoFrameConnection α`: the connection with the constant form `α` in
  the twisted frame.
-/

open Matrix Module Set
open Complex (I)
open scoped Manifold ContDiff Matrix Real

noncomputable section

namespace Manifold.SpincStructureFour

/-- The connection on the determinant line with the constant form `α` in the twisted frame. -/
def twoFrameConnection (α : EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ) :
    DeterminantConnection twoFrameTorus where
  form b _ := twoFrameForm α b
  contDiffOn_form b x₀ := (isSmoothForm_const (twoFrameForm α b) x₀).mono inter_subset_left
  mfderiv_det_coordPlus i j x _ v := mfderiv_det_coordPlus_twoFrameTorus α i j x v

/-- The spin connection in the twisted frame. -/
theorem isSpinConnectionAt_twoFrameTorus (α : EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ)
    (x : FlatTorus 4) :
    (twoFrameConnection α).IsSpinConnectionAt true x (twistedSpinPlus α)
      (flatSpinForm (α - (2 * π) • coordForm 0)) := by
  refine ⟨fun (v : EuclideanSpace ℝ (Fin 4)) => ⟨?_, ?_, ?_⟩,
    fun Y hY (v : EuclideanSpace ℝ (Fin 4)) a b => ?_⟩
  · change (flatSpinForm (α - (2 * π) • coordForm 0) v +
      Matrix.diagonal ![2 * (π : ℂ) * I * (v 0 : ℂ), 0])ᴴ = -(_ + _)
    rw [flatSpinForm_apply]
    ext r s
    fin_cases r <;> fin_cases s <;> simp <;> ring
  · change (flatSpinForm (α - (2 * π) • coordForm 0) v)ᴴ = -(flatSpinForm _ v)
    rw [flatSpinForm_apply]
    simp [neg_smul, neg_div]
  · change (flatSpinForm (α - (2 * π) • coordForm 0) v +
      Matrix.diagonal ![2 * (π : ℂ) * I * (v 0 : ℂ), 0]).trace = I * (α ![v] : ℂ)
    rw [flatSpinForm_apply]
    simp [coordForm_apply]
    ring
  · have hY' : ContMDiffAt (𝓡 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
        (fun q => (Y q : EuclideanSpace ℝ (Fin 4))) x :=
      (FlatTorus.contMDiff_tangentBundle_snd (d := 4)).contMDiffAt.comp x hY
    have hd := hY'.mdifferentiableAt (by norm_num)
    change (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ)
          (fun y => (flatMatrix (Y y) * frameTwist true y) a b) x v) +
        (flatSpinForm (α - (2 * π) • coordForm 0) v * (flatMatrix (Y x) * frameTwist true x) -
          flatMatrix (Y x) * frameTwist true x *
            (flatSpinForm (α - (2 * π) • coordForm 0) v +
              Matrix.diagonal ![2 * (π : ℂ) * I * (v 0 : ℂ), 0])) a b =
      (flatMatrix (leviCivita (FlatTorus.metric 4) Y x v) * frameTwist true x) a b
    erw [mfderiv_twisted_clifford hd v a b, FlatTorus.leviCivita_metric Y x hd v,
      flatSpinForm_apply]
    simp only [Matrix.mul_add, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.add_apply, Matrix.sub_apply]
    ring_nf

end Manifold.SpincStructureFour
