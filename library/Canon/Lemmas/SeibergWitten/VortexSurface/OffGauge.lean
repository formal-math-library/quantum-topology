/-
The linearised equations without their gauge component.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.NearSolutions
import Canon.Lemmas.SeibergWitten.VortexSurface.NoObstruction
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombVariation

/-!
# The linearised equations without their gauge component

On a closed framed three-manifold the linearised Seiberg-Witten equations at a path of pairs have a
gauge component.  The others are determined by the linearised equations of evolution.  This gives
them for the difference of two solutions and for infinitesimal gauge transformations.

## Main definition

* `SeibergWitten.VortexSurface.offGauge`: the value without its gauge component.

## Main results

* `SeibergWitten.VortexSurface.offGauge_pathHessian_sub`: the difference of two solutions.
* `SeibergWitten.VortexSurface.offGauge_pathHessian_orbitDirection`: gauge directions.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The part of a value of the linearised equations without the gauge component. -/
def offGauge : SpinorPair →L[ℝ] SpinorPair :=
  LinearMap.toContinuousLinearMap
    { toFun := fun S => WithLp.toLp 2 (S.fst.im, S.snd)
      map_add' := fun S T => by simp [← WithLp.toLp_add]
      map_smul' := fun r S => by simp [← WithLp.toLp_smul] }

theorem offGauge_apply (S : SpinorPair) : offGauge S = WithLp.toLp 2 (S.fst.im, S.snd) := rfl

/-- The norm of a value is that of its gauge component and of the rest. -/
theorem norm_offGauge_sq (S : SpinorPair) : ‖S‖ ^ 2 = S.fst.re ^ 2 + ‖offGauge S‖ ^ 2 := by
  rw [offGauge_apply, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  simp only [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', WithLp.toLp_fst,
    WithLp.toLp_snd]
  simp
  ring

/-- The part without the gauge component is smaller. -/
theorem norm_offGauge_le (S : SpinorPair) : ‖offGauge S‖ ≤ ‖S‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  linarith [norm_offGauge_sq S, sq_nonneg S.fst.re]

/-- The gauge component and the rest bound a value. -/
theorem norm_le_add_norm_offGauge (S : SpinorPair) : ‖S‖ ≤ |S.fst.re| + ‖offGauge S‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_offGauge_sq, ← sq_abs S.fst.re]
  nlinarith [mul_nonneg (abs_nonneg S.fst.re) (norm_nonneg (offGauge S))]

/-- The part of a triple without its first component. -/
theorem offGauge_extendedSection {Y : Type*} (w : Extended Y) (y : Y) :
    offGauge (extendedSection w y) = extendedSection (0, w.2) y := by
  rw [offGauge_apply, extendedSection_apply, extendedSection_apply]
  congr 2
  ext <;> simp [imQ_re]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- The linearised equations at the path `x` for the variation `(c, h)`. -/
theorem offGauge_pathHessian {x h : ℝ → MonopoleFloer.Field Y} {c : ℝ → Y → ℝ}
    (hx : IsSmoothFamily x) (hh : IsSmoothFamily h)
    (hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c p.1 p.2) (t : ℝ) (y : Y) :
    offGauge (pathHessian he u 1 (fun t y => imQ ((x t).1 y)) (fun t => (x t).2)
      (fun t => extendedSection (c t, h t)) t y) = extendedSection (0, timeDeriv 1 h t +
        fieldDerivative (MonopoleFloer.gradient he u fun _ => 0) ![h t] (x t) +
          orbitDirection he u (x t) (c t)) y := by
  have hn := SeibergWitten.contMDiff_direction he u hu hu0
  have h1 : HasDerivAt (fun s => c s y) (deriv (fun s => c s y) t) t :=
    ((hc.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp) t).hasDerivAt
  have h2 := hasDerivAt_extendedSection (f := c) (f' := fun y => deriv (fun s => c s y) t) hh h1
  rw [pathHessian_eq_pairHessian hn (isSmoothField_slice hx t) (fun _ => rfl) rfl
    (contMDiff_extendedSection ⟨hc.comp (contMDiff_const.prodMk contMDiff_id),
      isSmoothField_slice hh t⟩), one_smul, LinearEquiv.symm_apply_apply, map_add, h2.deriv,
    offGauge_extendedSection, offGauge_extendedSection]
  exact (congrFun (map_add extendedSection _ _) y).symm.trans (by simp [pairHessian, add_assoc])

/-- The difference of two solutions, one of them in a moving gauge. -/
theorem offGauge_pathHessian_sub {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    {a : Y → Fin 3 → ℝ} {x x' : ℝ → MonopoleFloer.Field Y} {c : ℝ → Y → ℝ}
    (hx : IsSmoothFamily x) (hx' : IsSmoothFamily x')
    (hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c p.1 p.2) {t : ℝ}
    (hxt : timeDeriv 1 x t = -(MonopoleFloer.gradient he u q (x t) + (a, 0)))
    (hxt' : timeDeriv 1 x' t =
      -(MonopoleFloer.gradient he u q (x' t) + (a, 0)) - orbitDirection he u (x' t) (c t)) (y : Y) :
    offGauge (pathHessian he u 1 (fun t y => imQ ((x t).1 y)) (fun t => (x t).2)
      (fun t => extendedSection (c t, x' t - x t)) t y) = -extendedSection (0, q (x' t) - q (x t) +
        quadraticPart he u (x' t - x t) + (0, fun y => c t y •
          spinorSMul (direction he u y) Complex.I ((x' t - x t).2 y))) y := by
  have hh : IsSmoothFamily fun t => x' t - x t := ⟨hx'.1.sub hx.1, hx'.2.sub hx.2⟩
  have h1 : timeDeriv 1 (fun t => x' t - x t) t = timeDeriv 1 x' t - timeDeriv 1 x t := by
    rw [timeDeriv_one]
    exact Prod.ext (funext fun y => ((hasDerivAt_timeDeriv hx' t y).1.sub
      (hasDerivAt_timeDeriv hx t y).1).deriv) (funext fun y => ((hasDerivAt_timeDeriv hx' t y).2.sub
        (hasDerivAt_timeDeriv hx t y).2).deriv)
  have h2 := fieldDerivative_gradient_eq_sub (he := he) (u := u) (isSmoothField_slice hx t)
    (isSmoothField_slice hh t)
  rw [add_sub_cancel] at h2
  rw [offGauge_pathHessian hu hu0 hx hh hc, h1, h2, hxt, hxt']
  have h3 : orbitDirection he u (x' t) (c t) - orbitDirection he u (x t) (c t) =
      (0, fun y => c t y • spinorSMul (direction he u y) Complex.I ((x' t - x t).2 y)) := by
    refine Prod.ext (sub_self _) (funext fun y => ?_)
    simp [orbitDirection, spinorSMul, sub_mul, smul_sub]
    abel
  rw [← h3, gradient_eq_add he u q (x' t), gradient_eq_add he u q (x t)]
  have h4 (v : MonopoleFloer.Field Y) : -extendedSection (0, v) y = extendedSection (0, -v) y := by
    have h4 := congrFun (map_neg extendedSection ((0 : Y → ℝ), v)) y
    rw [Prod.neg_mk, neg_zero] at h4
    exact h4.symm
  rw [h4]
  refine congrArg (fun v => extendedSection (0, v) y) ?_
  abel

variable [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]

/-- Gauge directions nearly solve the linearised equations. -/
theorem offGauge_pathHessian_orbitDirection
    {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hq : IsTame he u q) {a : Y → Fin 3 → ℝ}
    {x : ℝ → MonopoleFloer.Field Y} {f : ℝ → Y → ℝ} (hx : IsSmoothFamily x)
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => f p.1 p.2) {t : ℝ}
    (hxt : timeDeriv 1 x t = -(MonopoleFloer.gradient he u q (x t) + (a, 0))) (y : Y) :
    offGauge (pathHessian he u 1 (fun t y => imQ ((x t).1 y)) (fun t => (x t).2)
      (fun t => extendedSection (fun y => -deriv (fun s => f s y) t,
        orbitDirection he u (x t) (f t))) t y) =
      -extendedSection (0, fieldDerivative q ![orbitDirection he u (x t) (f t)] (x t)) y := by
  obtain ⟨o, e', he'⟩ := FrameHodge.exists_orientedFrame he
  subst he'
  have hn := SeibergWitten.contMDiff_direction he u hu hu0
  have hh := isSmoothFamily_orbitDirection hn hx hf
  have hft : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f t) := hf.comp (contMDiff_const.prodMk contMDiff_id)
  have hfd : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × Y => -deriv (fun s => f s p.2) p.1 :=
    (FarTopology.InstantonClosed.contMDiff_timeDeriv hf).neg
  have h1 := fieldDerivative_gradient_orbitDirection hft hu hu0 hq (isSmoothField_slice hx t)
  rw [fieldDerivative_gradient_eq_add hn hq.smooth (isSmoothField_slice hx t)
    (isSmoothField_slice hh t), ← eq_sub_iff_add_eq] at h1
  have h2 := timeDeriv_orbitDirection (e := e') (u := u) hx hf t
  have h3 (v : MonopoleFloer.Field Y) : -extendedSection (0, v) y = extendedSection (0, -v) y := by
    have h3 := congrFun (map_neg extendedSection ((0 : Y → ℝ), v)) y
    rw [Prod.neg_mk, neg_zero] at h3
    exact h3.symm
  rw [offGauge_pathHessian hu hu0 hx hh hfd, h1, h2, hxt, h3]
  refine congrArg (fun v => extendedSection (0, v) y) ?_
  refine Prod.ext (funext fun z => funext fun k => ?_) (funext fun z => ?_)
  · have h4 : frameDeriv e'.toFun k (fun y => -deriv (fun s => f s y) t) z =
        -frameDeriv e'.toFun k (fun y => deriv (fun s => f s y) t) z := frameDeriv_neg k _ z
    simp [orbitDirection, h4]
  · generalize fieldDerivative q ![orbitDirection he u (x t) (f t)] (x t) = D
    simp [orbitDirection, spinorSMul]
    abel

end SeibergWitten.VortexSurface
