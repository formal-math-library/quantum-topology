/-
The maps to the circle dual to the seams.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CutDatum.Cut
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The maps to the circle dual to seams

The map dual to a seam turns once across the middle of its collar and is one elsewhere.  The
degree of a field against it is the flux of the direction of the field through the seam, so it
depends only on the structure, and it is zero for fields horizontal on the collar.

## Main definitions

* `SeibergWitten.TorsionSide.TorusCut.seamTurn`: the map.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.contMDiff_seamTurn`,
  `SeibergWitten.TorsionSide.TorusCut.norm_seamTurn`: smooth of modulus one.
* `SeibergWitten.TorsionSide.TorusCut.seamTurn_seamCollar`: its values on the collar.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Module Manifold

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut

open Cylinder

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} (C : TorusCut M P)
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} (d : ∀ a, (P a).Data (b a))

/-- The profile of a seam: one off `|y 2| < 1 / 8`, one turn across. -/
private def turnProfile (y : Fin 3 → ℝ) : ℂ :=
  Complex.exp (((2 * π * Real.smoothTransition (4 * y 2 + 1 / 2) : ℝ) : ℂ) * Complex.I)

private theorem contDiff_turnProfile : ContDiff ℝ ∞ turnProfile :=
  ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_apply ℝ ℝ 2)).add contDiff_const)))).mul contDiff_const).cexp

private theorem turnProfile_eq_one {y : Fin 3 → ℝ} (hy : 1 / 8 ≤ |y 2|) : turnProfile y = 1 := by
  rcases le_abs.1 hy with h | h
  · rw [turnProfile, Real.smoothTransition.one_of_one_le (by linarith), mul_one]
    push_cast
    exact Complex.exp_two_pi_mul_I
  · rw [turnProfile, Real.smoothTransition.zero_of_nonpos (by linarith)]
    simp

/-- **The map dual to a seam**: it turns once across the middle of the collar and is one
elsewhere. -/
def seamTurn (k : Fin C.numSeams) : M.carrier → ℂ :=
  collarExtend (C.seamCollar d k) 1 (fun _ => 1) fun y =>
    Complex.exp (((2 * π * Real.smoothTransition (4 * y 2 + 1 / 2) : ℝ) : ℂ) * Complex.I)

/-- Its values on the collar. -/
theorem seamTurn_seamCollar (k : Fin C.numSeams) {y : Fin 3 → ℝ} (hy : y ∈ slab 1) :
    C.seamTurn d k (C.seamCollar d k y) =
      Complex.exp (((2 * π * Real.smoothTransition (4 * y 2 + 1 / 2) : ℝ) : ℂ) * Complex.I) :=
  (IsMatched.isTorusCollar_seamCollar k 1).collarExtend_apply
    (fun z _ l hl => by
      simp [(IsMatched.isTorusCollar_seamCollar (C := C) (d := d) k 1).horizontal l hl]) hy

/-- It is smooth. -/
theorem contMDiff_seamTurn (k : Fin C.numSeams) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (C.seamTurn d k) :=
  (IsMatched.isTorusCollar_seamCollar k 1).contMDiff_collarExtend contMDiff_const
    (fun z _ l hl => by
      simp [(IsMatched.isTorusCollar_seamCollar (C := C) (d := d) k 1).horizontal l hl])
    (fun _ _ => contDiff_turnProfile.contDiffAt) (show (1 / 8 : ℝ) < 1 by norm_num)
    fun _ _ hy => turnProfile_eq_one hy.le

/-- Its modulus is one. -/
theorem norm_seamTurn (k : Fin C.numSeams) (x : M.carrier) : ‖C.seamTurn d k x‖ = 1 := by
  by_cases hx : x ∈ C.seamCollar d k '' slab 1
  · obtain ⟨y, hy, rfl⟩ := hx
    rw [seamTurn_seamCollar C d k hy, Complex.norm_exp_ofReal_mul_I]
  · rw [seamTurn, collarExtend_of_notMem _ _ hx, norm_one]

end SeibergWitten.TorsionSide.TorusCut

end
