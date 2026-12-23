import Canon.Models.PantsTrace.Header
import Mathlib.Analysis.Real.Pi.Bounds

open Set Function Metric Topology Module Manifold PlaneCircles
open scoped Manifold ContDiff

noncomputable section

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E1" => EuclideanSpace ℝ (Fin 1)

namespace PantsTrace

/-- The inner product of `ℝ²` in coordinates. -/
theorem inner_coords (v w : E2) : inner ℝ v w = v 0 * w 0 + v 1 * w 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  ring

/-- The first coordinate of the quarter turn `perp v`. -/
@[simp] theorem perp_zero (v : E2) : perp v 0 = -v 1 := pt_zero _ _

/-- The second coordinate of the quarter turn `perp v`. -/
@[simp] theorem perp_one (v : E2) : perp v 1 = v 0 := pt_one _ _

/-- The coordinate `v ↦ v₀` of `ℝ¹` is smooth (as in `Canon/Models/Annulus/Manifold.lean`). -/
theorem contDiff_coord : ContDiff ℝ ∞ fun v : E1 => v 0 :=
  (contDiff_piLp 2).1 contDiff_id 0

/-- The coordinate of `single 0 x` in `ℝ¹`. -/
@[simp] theorem single0_apply (x : ℝ) : EuclideanSpace.single (0 : Fin 1) x 0 = x := by
  simp only [PiLp.single_apply, if_true]

/-- `single 0 : ℝ → ℝ¹` is a scalar multiple of a fixed vector. -/
theorem single_eq_smul (x : ℝ) :
    EuclideanSpace.single (0 : Fin 1) x = x • EuclideanSpace.single 0 1 := by
  ext i; fin_cases i
  show EuclideanSpace.single (0 : Fin 1) x 0 = (x • EuclideanSpace.single (0 : Fin 1) 1) 0
  rw [PiLp.smul_apply, single0_apply, single0_apply, smul_eq_mul, mul_one]

/-- `x ↦ single 0 (f x)` is smooth when `f` is. -/
theorem contDiff_single0 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun x => EuclideanSpace.single (0 : Fin 1) (f x) := by
  rw [show (fun x => EuclideanSpace.single (0 : Fin 1) (f x)) =
    fun x => f x • EuclideanSpace.single 0 1 from funext fun x => single_eq_smul _]
  exact hf.smul contDiff_const

/-- The first coordinate `y ↦ y₁ 0` of `ℝ¹ × ℝ¹` is smooth. -/
theorem contDiff_fst0 : ContDiff ℝ ∞ fun y : E1 × E1 => y.1 0 :=
  contDiff_coord.comp contDiff_fst

/-- The second coordinate `y ↦ y₂ 0` of `ℝ¹ × ℝ¹` is smooth. -/
theorem contDiff_snd0 : ContDiff ℝ ∞ fun y : E1 × E1 => y.2 0 :=
  contDiff_coord.comp contDiff_snd

/-- `sin 1` is positive. -/
theorem sin_one_pos : 0 < Real.sin 1 :=
  Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])

end PantsTrace
