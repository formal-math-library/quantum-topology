/-
A smooth factor that is zero while a piece of a cobordism is in progress.
-/
import Canon.Lemmas.InstantonFloer.PieceBumps

/-!
# Switching perturbations off on the pieces of a cobordism

## Main definition

* `RefinedNotions.InstantonFloer.offPieces`: a smooth function of the translations of the pieces and the
  time that is zero while a piece is in progress and one away from all pieces.
-/

open SingularInstanton
open scoped ContDiff

noncomputable section

namespace RefinedNotions.InstantonFloer

variable {N : ℕ} {I : Finset (Fin N)} {τ τ' : Fin N → ℝ} {t c : ℝ}

/-- The factor at the time `t` for the pieces of `I` that start at the times `τ i` and last for one
unit of time. -/
def offPieces (I : Finset (Fin N)) (τ : Fin N → ℝ) (t : ℝ) : ℝ :=
  ∏ i ∈ I, awayFromPiece (t - τ i)

/-- The factor is smooth in the translations and the time together. -/
theorem contDiff_offPieces (I : Finset (Fin N)) :
    ContDiff ℝ ∞ fun q : (Fin N → ℝ) × ℝ => offPieces I q.1 q.2 := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  refine contDiff_prod fun i _ => ?_
  have h : ContDiff ℝ ∞ fun q : (Fin N → ℝ) × ℝ => q.2 - q.1 i :=
    contDiff_snd.sub ((contDiff_apply ℝ ℝ i).comp contDiff_fst)
  exact (hs.comp (contDiff_const.mul h).neg).add
    (hs.comp (contDiff_const.mul (h.sub contDiff_const)))

/-- The factor is zero while a piece is in progress. -/
theorem offPieces_eq_zero {i : Fin N} (hi : i ∈ I) (h0 : τ i ≤ t) (h1 : t ≤ τ i + 1) :
    offPieces I τ t = 0 :=
  Finset.prod_eq_zero hi (awayFromPiece_eq_zero (by linarith) (by linarith))

/-- The factor is one where all pieces are one unit of time away. -/
theorem offPieces_eq_one (h : ∀ i ∈ I, t + 1 ≤ τ i ∨ τ i + 2 ≤ t) : offPieces I τ t = 1 :=
  Finset.prod_eq_one fun i hi => awayFromPiece_eq_one
    ((h i hi).imp (fun h => by linarith) fun h => by linarith)

/-- The factor moves with the pieces. -/
theorem offPieces_add (h : ∀ i ∈ I, τ' i = τ i + c) : offPieces I τ' (t + c) = offPieces I τ t :=
  Finset.prod_congr rfl fun i hi => by rw [h i hi, add_sub_add_right_eq_sub]

end RefinedNotions.InstantonFloer
