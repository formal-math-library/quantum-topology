/-
The tube of the round circle with framing one.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Surgery
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.RingBlowDown

/-!
# The twisted ring

The round circle whose framing turns once, seen in the cube, has the tube of framing one round the
ring of the cube.

## Main results

* `StatementNotions.areTubesOf_twistedRing_one`.
-/

open FiniteTypeFoundations Metric Set Topology
open scoped Real ContDiff

noncomputable section

namespace StatementNotions

/-- The tube of the ring whose framing turns once. -/
theorem areTubesOf_twistedRing_one (K : ArcIndex 0 0 → ℝ × ℂ → Space) :
    AreTubesOf (g := 0) (f := 0) (FramedTangleB.twistedRing 1) K fun _ => ringTwistTube := by
  have hn {w : ℂ} (t : ℝ) (hw : ‖w‖ ≤ 2) : ‖(Circle.exp (2 * π * t) : ℂ) * w‖ ≤ 2 := by
    rwa [norm_mul, Circle.norm_coe, one_mul]
  have hc : ContDiff ℝ ∞ ringTwistTube := by
    refine contDiff_ringTube.comp (contDiff_fst.prodMk ?_)
    simp only [Circle.coe_exp]
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).mul
      contDiff_const).cexp.mul contDiff_snd
  have hW : (FramedTangleB.twistedRing 1).width = 2 := rfl
  have hH : (FramedTangleB.twistedRing 1).height = 2 := rfl
  refine ⟨fun a => isEmptyElim a, fun j => ⟨hc, fun t _ => ⟨?_, 1 / 12, 0, by norm_num, ?_⟩⟩,
    fun a => isEmptyElim a, fun a => isEmptyElim a,
    fun j t w hw => ⟨ringTube_interior t (hn t hw), ?_⟩, fun p => isEmptyElim p.1,
    ?_, fun a => isEmptyElim a⟩
  · dsimp only
    rw [ringTwistTube_core]
    refine PiLp.ext fun k => ?_
    fin_cases k <;> simp [ringCore, boxToCube, hW, hH] <;> ring
  · dsimp only
    rw [← (hc.differentiable (by simp) _).lineDeriv_eq_fderiv, lineDeriv]
    set d : Space := (1 / 12 : ℝ) • boxToCubeLinear (g := 0) (f := 0)
      (FramedTangleB.twistedRing 1).toTangleB
      ((FramedTangleB.twistedRing 1).circleFrame j t) with hd
    have e : (fun s : ℝ => ringTwistTube ((t, 0) + s • (0, (1 : ℂ)))) =
        fun s => ringTube (t, 0) + s • d := by
      funext s
      have hre : ∀ x : ℝ, (Circle.exp x : ℂ).re = Real.cos x := fun x => by
        simp [Complex.exp_ofReal_mul_I_re]
      have him : ∀ x : ℝ, (Circle.exp x : ℂ).im = Real.sin x := fun x => by
        simp [Complex.exp_ofReal_mul_I_im]
      refine PiLp.ext fun k => ?_
      fin_cases k <;> simp [ringTwistTube, ringTube, d, boxToCubeLinear, hW, hH, hre, him,
        -Circle.coe_exp] <;> ring
    rw [e]
    refine (((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add _).deriv.trans ?_
    simp [hd]
  · show ringTube (t + 1, (Circle.exp (2 * π * (t + 1)) : ℂ) * w) = _
    rw [ringTube_periodic, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
    rfl
  · rintro ⟨j, p⟩ hp ⟨j', p'⟩ hp' e
    exact Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (ringTwistTube_injOn hp hp' e)

end StatementNotions

end
