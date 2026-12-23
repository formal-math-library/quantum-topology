/-
The local homology of a cell at its centre is free of rank one in the dimension of the cell.
-/
import Canon.Lemmas.SingularHomology.LocalHomology

/-!
# The local homology of a cell in its dimension

Let `Ψ` be a continuous map from the closed unit ball of `ℝⁿ` into a space, injective and open
on the open unit ball, and let `P` be the image of the open ball.  The relative homology of `P`
modulo `P` minus the centre `Ψ 0` vanishes outside degree `n`
(`AlgebraicTopology.relativeHomology.isZero_cell_diff_zero`).  In degree `n` it is free of rank
one over the ring of coefficients.

## Main results

* `AlgebraicTopology.relativeHomology.nonempty_linearEquiv_cell_diff_zero`: the local homology of
  a cell at its centre, in the dimension of the cell, is isomorphic to the ring of coefficients.
-/
open CategoryTheory Limits Set Metric

namespace AlgebraicTopology

universe u v

variable (R : Type v) [CommRing R] {Y : Type u} [TopologicalSpace Y] {n : ℕ}
  (Ψ : C(closedBall (0 : Fin n → ℝ) 1, Y))

/-- **The local homology of a cell is free of rank one in its dimension.**  Let `Ψ` be a
continuous map from the closed unit ball of `ℝⁿ` which is injective and open on the open unit
ball.  The relative homology in degree `n` of the image of the open ball modulo the image of the
open ball with the origin removed is isomorphic to the ring of coefficients. -/
theorem relativeHomology.nonempty_linearEquiv_cell_diff_zero
    (hinj : ∀ x y : closedBall (0 : Fin n → ℝ) 1, ‖(x : Fin n → ℝ)‖ < 1 →
      ‖(y : Fin n → ℝ)‖ < 1 → Ψ x = Ψ y → x = y)
    (hopen : ∀ U : Set (closedBall (0 : Fin n → ℝ) 1), IsOpen U →
      (∀ x ∈ U, ‖(x : Fin n → ℝ)‖ < 1) → IsOpen (Ψ '' U))
    (h' : Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 \ {0}} ⊆
      Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1}) :
    Nonempty (R ≃ₗ[R] relativeHomology R (Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1})
      (Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 \ {0}}) h' n) := by
  obtain ⟨η, hη⟩ := exists_continuousMap_closedBall_half n
  have h : Ψ '' {x | (x : Fin n → ℝ) ∈ {y : Fin n → ℝ | 2⁻¹ ≤ ‖y‖ ∧ ‖y‖ < 1}} ⊆
      Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1} :=
    image_mono fun x hx => mem_ball_zero_iff.2 hx.2
  have hB : Set.MapsTo (ContinuousMap.id Y)
      (Ψ '' {x | (x : Fin n → ℝ) ∈ {y : Fin n → ℝ | 2⁻¹ ≤ ‖y‖ ∧ ‖y‖ < 1}})
      (Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 \ {0}}) :=
    image_mono fun x hx => ⟨mem_ball_zero_iff.2 hx.2,
      norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) hx.1)⟩
  have := relativeHomology.isIso_map_cell_diff_zero R Ψ hinj hopen n h h' (mapsTo_id _) hB
  have hbij := (relativeHomology.cell R Ψ hinj hopen η hη h).2
  exact ⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ _) hbij).trans
    (asIso (relativeHomology.map R (ContinuousMap.id Y) h h' (mapsTo_id _) hB n)).toLinearEquiv⟩

end AlgebraicTopology
