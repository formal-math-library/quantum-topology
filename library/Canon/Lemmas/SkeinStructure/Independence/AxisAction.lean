/-
The action of the longitude on the Schur elements of the skein of the solid torus.
-/
import Canon.Homfly.SolidTorusSkein
import Canon.Lemmas.SkeinStructure.Independence.Pieri
import Canon.Lemmas.SkeinStructure.Interface.SlopePowerSum
import Canon.Lemmas.SkeinStructure.SlopeRelations.PowerSumTwo
import Canon.Lemmas.SkeinStructure.SolidTorus.BoundaryAxis
import Canon.Lemmas.Homfly.FramedSkein.BoundaryAction

/-!
# The longitude adds one cell

The element `P_(1,0)`, glued into the collar of the boundary, multiplies by the core.  When a
homomorphism from the symmetric functions to the skein of the solid torus takes `h₁` to the core,
`P_(1,0)` takes the image of `s_μ` to the sum of those of `s_ν` over the covers `ν` of `μ`.

## Main results

* `SkeinStructure.isSlopePowerSum_decorate_one`: the element `P_(1,0)`.
* `SkeinStructure.boundaryAction_longitude`: it multiplies by the core.
* `SkeinStructure.boundaryAction_longitude_schur`: it adds one cell.
-/

noncomputable section

namespace SkeinStructure

open Homfly Homfly.FramedAnnulus SymmetricFunction

variable {K : Type*} [Field K] (v s : Kˣ)

/-- The first axis decorated by `P_1` is `P_(1,0)`. -/
theorem isSlopePowerSum_decorate_one (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1) :
    TorusAlgebra.IsSlopePowerSum v s (1, 0) (TorusAlgebra.decorate _ _ _ 1 (powerSum v s 1)) :=
  isSlopePowerSum_decorate v s 1 Nat.one_pos (by simp) fun j hj _ => pow_two_mul_ne_one hs j hj

/-- Glued into the collar, `P_(1,0)` multiplies by the core. -/
theorem boundaryAction_longitude (c : AnnulusAlgebra v s) :
    boundaryAction v s (TorusAlgebra.decorate _ _ _ 1 (powerSum v s 1)) c =
      closure _ _ _ (n := 1) [] * c := by
  rw [← powerSum_one, boundaryAction_eq_collarAction]
  exact collarAction_decorate_one _ _ _ _ c

/-- Glued into the collar, `P_(1,0)` takes the element of `s_μ` to the sum of the elements of the
diagrams with one cell more. -/
theorem boundaryAction_longitude_schur (ι : MvPolynomial ℕ K →ₐ[K] AnnulusAlgebra v s)
    (h : ι (complete K 1) = closure _ _ _ (n := 1) []) (μ : YoungDiagram) :
    boundaryAction v s (TorusAlgebra.decorate _ _ _ 1 (powerSum v s 1)) (ι (schur K μ)) =
      ∑ ν ∈ μ.upperCovers, ι (schur K ν) := by
  rw [boundaryAction_longitude, ← h, ← map_mul, complete_one_mul_schur, map_sum]

end SkeinStructure
