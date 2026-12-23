/-
The solid torus less its core as the circle times the punctured disc.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.Band.DistinctChart
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Pants.Turns

/-!
# The base of a solid torus less its core

The direction about the core and the point of the disc identify the solid torus less its core
with the circle times the punctured open unit disc.

## Main definitions

* `SeibergWitten.TorsionSide.BallCut.discFibre`: the point over a point of the punctured disc.
* `SeibergWitten.TorsionSide.BallCut.discChart`: the identification.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

attribute [local instance] finrank_real_complex_fact'

/-- The point of the solid torus in direction `p.1` about the core over the point `p.2` of the
punctured disc. -/
def discFibre (p : Circle × ℂ) : Circle × ℂ :=
  (Pants.direction p.2, ((1 - ‖p.2‖ ^ 2) / (2 * ‖p.2‖)) • (p.1 : ℂ))

theorem coreRadius_sub_norm_pos (v : ℂ) : 0 < coreRadius v - ‖v‖ := by
  nlinarith [coreRadius_sq v, one_le_coreRadius v, norm_nonneg v]

theorem norm_discPoint (q : Circle × ℂ) : ‖discPoint q‖ = coreRadius q.2 - ‖q.2‖ := by
  rw [discPoint, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (coreRadius_sub_norm_pos q.2).le]

theorem discPoint_ne_zero (q : Circle × ℂ) : discPoint q ≠ 0 := fun h => by
  have := coreRadius_sub_norm_pos q.2
  rw [← norm_discPoint, h, norm_zero] at this
  exact lt_irrefl _ this

theorem norm_discPoint_lt_one {q : Circle × ℂ} (hq : q.2 ≠ 0) : ‖discPoint q‖ < 1 := by
  rw [norm_discPoint]
  nlinarith [coreRadius_sq q.2, norm_pos_iff.2 hq, one_le_coreRadius q.2]

theorem direction_discPoint (q : Circle × ℂ) : Pants.direction (discPoint q) = q.1 := by
  rw [discPoint, ← Complex.real_smul]
  exact Pants.direction_smul (coreRadius_sub_norm_pos q.2) _

private theorem contMDiff_circleCoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun a : Circle => (a : ℂ) :=
  contMDiff_coe_sphere

/-- **The solid torus less its core is the circle times the punctured disc.** -/
def discChart :
    PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) (Circle × ℂ) ∞ where
  toFun := discFibre
  invFun q := (Pants.direction q.2, discPoint q)
  source := {p | p.2 ≠ 0 ∧ ‖p.2‖ < 1}
  target := {q | q.2 ≠ 0}
  map_source' p hp := by
    have h : 0 < 1 - ‖p.2‖ ^ 2 := by nlinarith [norm_nonneg p.2, hp.2]
    have h' := norm_pos_iff.2 hp.1
    exact smul_ne_zero (div_pos h (by positivity)).ne' (Circle.coe_ne_zero _)
  map_target' q hq := ⟨discPoint_ne_zero q, norm_discPoint_lt_one hq⟩
  left_inv' := by
    rintro ⟨b, u⟩ ⟨(hu : u ≠ 0), (hu1 : ‖u‖ < 1)⟩
    have hn := norm_pos_iff.2 hu
    have hr : 0 < (1 - ‖u‖ ^ 2) / (2 * ‖u‖) := div_pos (by nlinarith) (by positivity)
    refine Prod.ext (Pants.direction_smul hr b) ?_
    show ((coreRadius (_ • (b : ℂ)) - ‖_ • (b : ℂ)‖ : ℝ) : ℂ) * (Pants.direction u : ℂ) = u
    rw [coreRadius, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le,
      show 1 + ((1 - ‖u‖ ^ 2) / (2 * ‖u‖)) ^ 2 = ((1 + ‖u‖ ^ 2) / (2 * ‖u‖)) ^ 2 by
        field_simp; ring,
      Real.sqrt_sq (by positivity),
      show (1 + ‖u‖ ^ 2) / (2 * ‖u‖) - (1 - ‖u‖ ^ 2) / (2 * ‖u‖) = ‖u‖ by field_simp; ring,
      ← Complex.real_smul]
    exact Pants.norm_smul_direction u
  right_inv' := by
    rintro ⟨a, v⟩ (hv : v ≠ 0)
    refine Prod.ext (direction_discPoint (a, v)) ?_
    show ((1 - ‖discPoint (a, v)‖ ^ 2) / (2 * ‖discPoint (a, v)‖)) • (Pants.direction v : ℂ) = v
    rw [show (1 - ‖discPoint (a, v)‖ ^ 2) / (2 * ‖discPoint (a, v)‖) = ‖v‖ by
      rw [norm_discPoint, div_eq_iff (by linarith [coreRadius_sub_norm_pos v])]
      linear_combination -(coreRadius_sq v)]
    exact Pants.norm_smul_direction v
  open_source := (isOpen_ne_fun continuous_snd continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)
  open_target := isOpen_ne_fun continuous_snd continuous_const
  contMDiffOn_toFun p hp := by
    refine ((Pants.contMDiffAt_direction hp.1).comp p contMDiffAt_snd).prodMk ?_
      |>.contMDiffWithinAt
    have h : ContDiffAt ℝ ∞ (fun x : ℂ × ℂ => ((1 - ‖x.2‖ ^ 2) / (2 * ‖x.2‖)) • x.1)
        ((p.1 : ℂ), p.2) := by
      refine (ContDiffAt.div (contDiffAt_const.sub (contDiffAt_snd.norm_sq ℝ))
        (contDiffAt_const.mul (contDiffAt_snd.norm ℝ
          (show ((p.1 : ℂ), p.2).2 ≠ 0 from hp.1))) ?_).smul contDiffAt_fst
      show 2 * ‖p.2‖ ≠ 0
      have := norm_pos_iff.2 hp.1
      positivity
    exact h.contMDiffAt.comp p (f := fun p : Circle × ℂ => ((p.1 : ℂ), p.2))
      ((contMDiff_circleCoe.contMDiffAt.comp p contMDiffAt_fst).prodMk_space contMDiffAt_snd)
  contMDiffOn_invFun q hq := by
    refine ((Pants.contMDiffAt_direction hq).comp q contMDiffAt_snd).prodMk ?_
      |>.contMDiffWithinAt
    have h : ContDiffAt ℝ ∞ (fun x : ℂ × ℂ => ((coreRadius x.2 - ‖x.2‖ : ℝ) : ℂ) * x.1)
        ((q.1 : ℂ), q.2) :=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp _
        ((contDiff_coreRadius.contDiffAt.comp _ contDiffAt_snd).sub
          (contDiffAt_snd.norm ℝ (show ((q.1 : ℂ), q.2).2 ≠ 0 from hq)))).mul contDiffAt_fst
    exact h.contMDiffAt.comp q (f := fun q : Circle × ℂ => ((q.1 : ℂ), q.2))
      ((contMDiff_circleCoe.contMDiffAt.comp q contMDiffAt_fst).prodMk_space contMDiffAt_snd)

theorem discChart_apply (p : Circle × ℂ) : discChart p = discFibre p :=
  rfl

theorem discChart_symm_apply (q : Circle × ℂ) :
    discChart.symm q = (Pants.direction q.2, discPoint q) :=
  rfl

theorem discFibre_discPoint {q : Circle × ℂ} (hq : q.2 ≠ 0) :
    discFibre (Pants.direction q.2, discPoint q) = q :=
  discChart.right_inv (show q ∈ discChart.target from hq)

end SeibergWitten.TorsionSide.BallCut

end
