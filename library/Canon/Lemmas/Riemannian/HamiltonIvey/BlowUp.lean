/-
Blow-up limits of pinched metrics have non-negative curvature.
-/
import Canon.Lemmas.Riemannian.ConstantCurvatureTensors
import Canon.Lemmas.Riemannian.Elliptisation.Spherical.DevelopingChart
import Canon.Lemmas.Riemannian.Geometrisation.CurvatureLimit
import Canon.Lemmas.Riemannian.HamiltonIvey.Comparison

/-!
# Blow-up limits of pinched metrics

* `Riemannian.HamiltonIvey.IsPinchedIn.neg_le_sectionalCurvature`: the negative part of the
  sectional curvature of a pinched metric is at most `ε max(R, 0)` up to a constant.
* `Riemannian.HamiltonIvey.sectionalCurvature_nonneg_of_tendsto`: if pinched metrics `g i`,
  rescaled by factors `Q i` that control their scalar curvature, converge at a point with two
  derivatives and `Q i (1 + t i) → ∞` for the times `t i` of the pinching, the limit has
  non-negative sectional curvature there.
-/

open scoped ContDiff Topology
open Filter Set

set_option maxSynthPendingDepth 5

namespace Riemannian.HamiltonIvey

variable {g : Coord.Space 3 → Coord.Space 3 →L[ℝ] Coord.Space 3 →L[ℝ] ℝ}
  {U : Set (Coord.Space 3)} {y u v : Coord.Space 3} {t ε : ℝ}

/-- **Negative sectional curvature of a pinched metric is small against `R`.** -/
theorem IsPinchedIn.neg_le_sectionalCurvature (hp : IsPinchedIn g y t) (ht : 0 ≤ t)
    (hg : IsMetricOn g U) (hy : y ∈ U) (hε : 0 < ε) (huv : LinearIndependent ℝ ![u, v]) :
    -((ε * max (Coord.scal g y) 0 + Real.exp (3 + ε⁻¹) / (1 + t)) / 2) ≤
      sectionalCurvature g y u v := by
  refine (forall_le_sectionalCurvature_iff hg hy).2 (fun w hw => ?_) _ _ huv
  linarith [le_of_bound_le (by linarith) hε (hp.2 w hw)]

variable {ι : Type*} {l : Filter ι} [l.NeBot]
  {gs : ι → Coord.Space 3 → Coord.Space 3 →L[ℝ] Coord.Space 3 →L[ℝ] ℝ}
  {V : ι → Set (Coord.Space 3)} {Q s : ι → ℝ} {C : ℝ}

/-- **Blow-up limits of pinched metrics have non-negative sectional curvature.** -/
theorem sectionalCurvature_nonneg_of_tendsto
    (hgs : ∀ᶠ i in l, IsMetricOn (gs i) (V i) ∧ y ∈ V i)
    (hp : ∀ᶠ i in l, 0 ≤ s i ∧ IsPinchedIn (gs i) y (s i)) (hQ0 : ∀ᶠ i in l, 0 < Q i)
    (hQs : Tendsto (fun i => Q i * (1 + s i)) l atTop)
    (hR : ∀ᶠ i in l, Coord.scal (gs i) y ≤ C * Q i) (hg : IsMetricOn g U) (hy : y ∈ U)
    (h0 : Tendsto (fun i => Q i • gs i y) l (𝓝 (g y)))
    (h1 : Tendsto (fun i => fderiv ℝ (fun z => Q i • gs i z) y) l (𝓝 (fderiv ℝ g y)))
    (h2 : Tendsto (fun i => fderiv ℝ (fderiv ℝ fun z => Q i • gs i z) y) l
      (𝓝 (fderiv ℝ (fderiv ℝ g) y)))
    (huv : LinearIndependent ℝ ![u, v]) : 0 ≤ sectionalCurvature g y u v := by
  have hlim := IsMetricOn.tendsto_sectionalCurvature (G := fun i z => Q i • gs i z) (V := V)
    (by filter_upwards [hgs, hQ0] with i hi hi0 using ⟨hi.1.smul hi0, hi.2⟩) hg hy h0 h1 h2 huv
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := 2 * δ / (|C| + 1) with hε'
  have hε : 0 < ε := by positivity
  have hsmall : Tendsto (fun i => -(ε * |C| / 2) - Real.exp (3 + ε⁻¹) / 2 * (Q i * (1 + s i))⁻¹) l
      (𝓝 (-(ε * |C| / 2))) := by
    simpa using (hQs.inv_tendsto_atTop.const_mul (Real.exp (3 + ε⁻¹) / 2)).const_sub
      (-(ε * |C| / 2))
  have hle : -(ε * |C| / 2) ≤ sectionalCurvature g y u v := by
    refine le_of_tendsto_of_tendsto hsmall hlim ?_
    filter_upwards [hgs, hp, hR, hQ0] with i hi hi' hi'' hi0
    rw [hi.1.sectionalCurvature_smul hi.2 hi0]
    have hK := hi'.2.neg_le_sectionalCurvature hi'.1 hi.1 hi.2 hε huv
    have hmax : max (Coord.scal (gs i) y) 0 ≤ |C| * Q i :=
      max_le (hi''.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hi0.le)) (by positivity)
    have hs1 : (1 + s i) ≠ 0 := by linarith [hi'.1]
    have hb : -(ε * |C| / 2) * Q i - Real.exp (3 + ε⁻¹) / (1 + s i) / 2 ≤
        sectionalCurvature (gs i) y u v :=
      le_trans (by nlinarith [mul_le_mul_of_nonneg_left hmax hε.le]) hK
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hb (inv_pos.2 hi0).le)
    field_simp
  have : ε * |C| / 2 ≤ δ := by
    rw [hε', div_mul_eq_mul_div, div_div, div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg C]
  linarith

end Riemannian.HamiltonIvey
