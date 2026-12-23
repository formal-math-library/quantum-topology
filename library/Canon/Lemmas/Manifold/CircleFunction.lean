/-
Functions on the circle `ℝ / ℤ` induced by periodic functions on the line: critical points,
Hessian and third derivative in the preferred charts.
-/
import Canon.Lemmas.Manifold.TorusFrame
import Canon.Lemmas.Manifold.Morse
import Canon.Manifold.Morse
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Functions on the flat circle

The flat torus of dimension one is the circle `ℝ / ℤ`, and a function `G` on the line of period
one induces the function `Manifold.FlatTorus.ofReal G` on it.  Its preferred charts are local
sections of the projection of the line, so that the critical points of the induced function, its
Hessian and its third derivative in the preferred chart are those of `G` at the coordinate
`Manifold.FlatTorus.coord q` of the point.

## Main definitions

* `Manifold.FlatTorus.coord q`: the coordinate of the point `q` of the circle in its preferred
  chart, a real number which represents `q`.
* `Manifold.FlatTorus.point x`: the point of the circle represented by the real number `x`.
* `Manifold.FlatTorus.ofReal G`: the function on the circle induced by `G`.

## Main results

* `Manifold.FlatTorus.isCriticalPoint_ofReal_iff`,
  `Manifold.FlatTorus.isNondegenerateCriticalPointB_ofReal_iff`: the critical points of the
  induced function are the zeros of `G'`, the non-degenerate ones those with `G'' ≠ 0`.
* `Manifold.FlatTorus.chartHessianB_ofReal`, `Manifold.FlatTorus.ker_chartHessianB_ofReal`: the
  Hessian in the preferred chart and its kernel.
* `Manifold.FlatTorus.iteratedDeriv_chart_ofReal`: the iterated derivatives along a vector.
* `Manifold.FlatTorus.mfderiv_ofReal_apply`: the differential.
* `Manifold.FlatTorus.eq_of_sin_eq_of_cos_eq`: a point of the circle is determined by the sine
  and the cosine of `2 π` times its coordinate.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

namespace FlatTorus

/-- The coordinate of a point of the circle `ℝ / ℤ` in its preferred chart: a real number which
represents the point. -/
def coord (q : FlatTorus 1) : ℝ := extChartAt (𝓡 1) q q 0

/-- The point of the circle `ℝ / ℤ` represented by the real number `x`. -/
def point (x : ℝ) : FlatTorus 1 := proj (EuclideanSpace.single 0 x)

/-- The function on the circle `ℝ / ℤ` induced by a function `G` on the line: the value of `G`
at the representative in `[0, 1)`.  It is meant for functions `G` of period one. -/
def ofReal (G : ℝ → ℝ) (q : FlatTorus 1) : ℝ := G (lift q 0)

variable {G : ℝ → ℝ}

/-- The preferred chart at `q` sends `q` to a representative of `q`. -/
theorem proj_extChartAt_self (q : FlatTorus 1) : proj (extChartAt (𝓡 1) q q) = q :=
  proj_extChartAt q (mem_extChartAt_source q)

/-- The function induced by a function `G` of period one has the value `G (z 0)` at the point
represented by `z`. -/
theorem ofReal_proj (hG : Function.Periodic G 1) (z : EuclideanSpace ℝ (Fin 1)) :
    ofReal G (proj z) = G (z 0) := by
  obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 (proj_lift (proj z)) 0
  have h : lift (proj z) 0 = z 0 - n * 1 := by linarith
  rw [ofReal, h]
  exact hG.sub_int_mul_eq n

/-- The composite of the induced function with the projection of the line. -/
theorem ofReal_comp_proj (hG : Function.Periodic G 1) :
    ofReal G ∘ proj = fun z : EuclideanSpace ℝ (Fin 1) => G (z 0) :=
  funext (ofReal_proj hG)

/-- The function induced by a function `G` of period one has the value `G (coord q)` at `q`. -/
theorem ofReal_eq (hG : Function.Periodic G 1) (q : FlatTorus 1) :
    ofReal G q = G (coord q) := by
  have h := ofReal_proj hG (extChartAt (𝓡 1) q q)
  rwa [proj_extChartAt_self] at h

/-- The function induced by a function of period one has the value `G x` at the point
represented by `x`. -/
theorem ofReal_point (hG : Function.Periodic G 1) (x : ℝ) : ofReal G (point x) = G x := by
  rw [point, ofReal_proj hG]
  simp

/-- A function of period one has the same value at the coordinate of the point represented by
`z` and at `z 0`. -/
theorem apply_coord_proj {α : Type*} {F : ℝ → α} (hF : Function.Periodic F 1)
    (z : EuclideanSpace ℝ (Fin 1)) : F (coord (proj z)) = F (z 0) := by
  obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 (proj_extChartAt_self (proj z)) 0
  have h : coord (proj z) = z 0 - n * 1 := by
    change extChartAt (𝓡 1) (proj z) (proj z) 0 = z 0 - n * 1
    linarith
  rw [h]
  exact hF.sub_int_mul_eq n

/-- A function of period one has the same value at the coordinate of the point represented by
`x` and at `x`. -/
theorem apply_coord_point {α : Type*} {F : ℝ → α} (hF : Function.Periodic F 1) (x : ℝ) :
    F (coord (point x)) = F x := by
  rw [point, apply_coord_proj hF]
  simp

/-- Every point of the circle is represented by its coordinate. -/
theorem point_coord (q : FlatTorus 1) : point (coord q) = q := by
  have h : (EuclideanSpace.single 0 (coord q) : EuclideanSpace ℝ (Fin 1)) =
      extChartAt (𝓡 1) q q := by
    ext i
    rw [Subsingleton.elim i 0]
    simp [coord]
  rw [point, h, proj_extChartAt_self]

/-- Two points of the circle whose coordinates differ by an integer are equal. -/
theorem eq_of_coord_sub_eq_intCast {q q' : FlatTorus 1} {k : ℤ} (h : coord q - coord q' = k) :
    q = q' := by
  rw [← proj_extChartAt_self q, ← proj_extChartAt_self q']
  refine (proj_eq_proj_iff.2 fun i => ⟨k, ?_⟩).symm
  rw [Subsingleton.elim i 0]
  exact h

/-- A point of the circle is determined by the sine and the cosine of `2 π` times its
coordinate. -/
theorem eq_of_sin_eq_of_cos_eq {q q' : FlatTorus 1}
    (hs : Real.sin (2 * Real.pi * coord q) = Real.sin (2 * Real.pi * coord q'))
    (hc : Real.cos (2 * Real.pi * coord q) = Real.cos (2 * Real.pi * coord q')) : q = q' := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  refine eq_of_coord_sub_eq_intCast (k := k) ?_
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h2 : 2 * Real.pi * (coord q - coord q') = 2 * Real.pi * k := by linarith
  exact mul_left_cancel₀ hpi h2

/-- A vector of the line is zero as soon as its coordinate is. -/
theorem eq_zero_of_apply_zero_eq {v : EuclideanSpace ℝ (Fin 1)} (h : v 0 = 0) : v = 0 := by
  ext i
  rw [Subsingleton.elim i 0, h]
  rfl

/-- A vector of the line is not zero exactly when its coordinate is not zero. -/
theorem ne_zero_iff_apply_zero_ne {v : EuclideanSpace ℝ (Fin 1)} : v ≠ 0 ↔ v 0 ≠ 0 :=
  ⟨fun h h0 => h (eq_zero_of_apply_zero_eq h0), fun h h0 => h (by rw [h0]; rfl)⟩

/-- The derivative of a function of the coordinate of the line. -/
theorem hasFDerivAt_comp_apply_zero {G' : ℝ} {z : EuclideanSpace ℝ (Fin 1)}
    (h : HasDerivAt G G' (z 0)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) => G (y 0))
      (G' • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) z := by
  have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) => y 0)
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) z :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
  exact h.comp_hasFDerivAt z hp

/-- The function induced by a smooth function of period one is smooth. -/
theorem contMDiff_ofReal (hG : Function.Periodic G 1) (hs : ContDiff ℝ ∞ G) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (ofReal G) := by
  rw [contMDiff_iff_contDiff_comp_proj, ofReal_comp_proj hG]
  have hp : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 1) => y 0) :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
  exact hs.comp hp

/-- The differential of the function induced by `G`, on a vector `v`, is `G' (coord q) * v 0`. -/
theorem mfderiv_ofReal_apply (hG : Function.Periodic G 1) (hd : Differentiable ℝ G)
    (q : FlatTorus 1) (v : EuclideanSpace ℝ (Fin 1)) :
    @Eq ℝ (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (ofReal G) q v) (deriv G (coord q) * v 0) := by
  have h := mfderiv_proj_eq_fderiv (ofReal G) (extChartAt (𝓡 1) q q)
  rw [proj_extChartAt_self, ofReal_comp_proj hG,
    (hasFDerivAt_comp_apply_zero (hd (extChartAt (𝓡 1) q q 0)).hasDerivAt).fderiv] at h
  rw [h]
  rfl

/-- The critical points of the function induced by `G` are the points at whose coordinate the
derivative of `G` vanishes. -/
theorem isCriticalPoint_ofReal_iff (hG : Function.Periodic G 1) (hd : Differentiable ℝ G)
    (q : FlatTorus 1) : IsCriticalPoint (𝓡 1) (ofReal G) q ↔ deriv G (coord q) = 0 := by
  have hdiff : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) (ofReal G) q := by
    have h := (mdifferentiableAt_proj_iff (ofReal G) (extChartAt (𝓡 1) q q)).2
      (by rw [ofReal_comp_proj hG]
          exact (hasFDerivAt_comp_apply_zero
            (hd (extChartAt (𝓡 1) q q 0)).hasDerivAt).differentiableAt)
    rwa [proj_extChartAt_self] at h
  constructor
  · rintro ⟨-, h0⟩
    have h := mfderiv_ofReal_apply hG hd q (EuclideanSpace.single 0 1)
    have hz : @Eq ℝ (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (ofReal G) q (EuclideanSpace.single 0 1)) 0 := by
      rw [h0]
      rfl
    rw [hz] at h
    have h1 : (0 : ℝ) = deriv G (coord q) * 1 := by simpa using h
    linarith
  · intro h0
    refine ⟨hdiff, ?_⟩
    ext v
    have h := mfderiv_ofReal_apply hG hd q v
    rw [h0, zero_mul] at h
    exact h

/-- The Hessian, in the preferred chart, of the function induced by `G`. -/
theorem chartHessianB_ofReal (hG : Function.Periodic G 1) (hd : Differentiable ℝ G)
    (q : FlatTorus 1) (hd2 : DifferentiableAt ℝ (deriv G) (coord q))
    (u v : EuclideanSpace ℝ (Fin 1)) :
    chartHessianB (𝓡 1) (ofReal G) q u v = deriv (deriv G) (coord q) * u 0 * v 0 := by
  have h1 : ofReal G ∘ (extChartAt (𝓡 1) q).symm =
      fun z : EuclideanSpace ℝ (Fin 1) => G (z 0) := by
    funext z
    rw [Function.comp_apply, extChartAt_symm_apply, ofReal_proj hG]
  have h2 : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) => G (z 0)) =
      fun z => deriv G (z 0) •
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
    funext fun z => (hasFDerivAt_comp_apply_zero (hd (z 0)).hasDerivAt).fderiv
  have h3 := (hasFDerivAt_comp_apply_zero (G := deriv G)
    (z := extChartAt (𝓡 1) q q) hd2.hasDerivAt).smul_const
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
  rw [chartHessianB, modelWithCornersSelf_coe, range_id, h1]
  simp only [fderivWithin_univ]
  rw [h2, h3.fderiv]
  simp [coord]

/-- The non-degenerate critical points of the function induced by `G` are the points at whose
coordinate the derivative of `G` vanishes and its second derivative does not. -/
theorem isNondegenerateCriticalPointB_ofReal_iff (hG : Function.Periodic G 1)
    (hd : Differentiable ℝ G) (q : FlatTorus 1) (hd2 : DifferentiableAt ℝ (deriv G) (coord q)) :
    IsNondegenerateCriticalPointB (𝓡 1) (ofReal G) q ↔
      deriv G (coord q) = 0 ∧ deriv (deriv G) (coord q) ≠ 0 := by
  rw [isNondegenerateCriticalPoint_iff_of_boundaryless, isCriticalPoint_ofReal_iff hG hd]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h u hu => ?_⟩
  · obtain ⟨v, hv⟩ := h (EuclideanSpace.single 0 1) (by
      rw [ne_zero_iff_apply_zero_ne]
      simp)
    rw [chartHessianB_ofReal hG hd q hd2] at hv
    exact fun h0 => hv (by rw [h0]; ring)
  · refine ⟨EuclideanSpace.single 0 1, ?_⟩
    rw [chartHessianB_ofReal hG hd q hd2]
    have hu0 : u 0 ≠ 0 := ne_zero_iff_apply_zero_ne.1 hu
    simpa using mul_ne_zero h hu0

/-- The kernel of the Hessian of the function induced by `G`, at a point at whose coordinate
the second derivative of `G` vanishes, is the whole line, spanned by any non-zero vector. -/
theorem ker_chartHessianB_ofReal (hG : Function.Periodic G 1) (hd : Differentiable ℝ G)
    (q : FlatTorus 1) (hd2 : DifferentiableAt ℝ (deriv G) (coord q))
    (h0 : deriv (deriv G) (coord q) = 0) {v : EuclideanSpace ℝ (Fin 1)} (hv : v ≠ 0) :
    LinearMap.ker (chartHessianB (𝓡 1) (ofReal G) q :
      EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) =
      Submodule.span ℝ {v} := by
  have hv0 : v 0 ≠ 0 := ne_zero_iff_apply_zero_ne.1 hv
  ext u
  constructor
  · intro _
    refine Submodule.mem_span_singleton.2 ⟨u 0 / v 0, ?_⟩
    ext i
    rw [Subsingleton.elim i 0]
    simp [div_mul_cancel₀ _ hv0]
  · intro _
    rw [LinearMap.mem_ker]
    ext w
    change chartHessianB (𝓡 1) (ofReal G) q u w = 0
    rw [chartHessianB_ofReal hG hd q hd2, h0]
    ring

/-- If the kernel of the Hessian of the function induced by `G` contains a non-zero vector, the
second derivative of `G` vanishes at the coordinate of the point. -/
theorem deriv_deriv_eq_zero_of_mem_ker (hG : Function.Periodic G 1) (hd : Differentiable ℝ G)
    (q : FlatTorus 1) (hd2 : DifferentiableAt ℝ (deriv G) (coord q))
    {v : EuclideanSpace ℝ (Fin 1)} (hv : v ≠ 0)
    (hker : v ∈ LinearMap.ker (chartHessianB (𝓡 1) (ofReal G) q :
      EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) :
    deriv (deriv G) (coord q) = 0 := by
  have hv0 : v 0 ≠ 0 := ne_zero_iff_apply_zero_ne.1 hv
  rw [LinearMap.mem_ker] at hker
  have h := congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ => L v) hker
  change chartHessianB (𝓡 1) (ofReal G) q v v = 0 at h
  rw [chartHessianB_ofReal hG hd q hd2] at h
  rcases mul_eq_zero.1 h with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact h
    · exact absurd h hv0
  · exact absurd h hv0

/-- The derivative of order `n` of the function induced by `G`, in the preferred chart and along
the vector `v`, is `v 0 ^ n` times the derivative of order `n` of `G` at the coordinate of the
point. -/
theorem iteratedDeriv_chart_ofReal (hG : Function.Periodic G 1) {n : ℕ} (hn : ContDiff ℝ n G)
    (q : FlatTorus 1) (v : EuclideanSpace ℝ (Fin 1)) :
    iteratedDeriv n (fun r : ℝ =>
      ofReal G ((extChartAt (𝓡 1) q).symm (extChartAt (𝓡 1) q q + r • v))) 0 =
      v 0 ^ n * iteratedDeriv n G (coord q) := by
  have h1 : (fun r : ℝ => ofReal G ((extChartAt (𝓡 1) q).symm (extChartAt (𝓡 1) q q + r • v))) =
      fun r : ℝ => (fun y : ℝ => G (coord q + y)) (v 0 * r) := by
    funext r
    rw [extChartAt_symm_apply, ofReal_proj hG]
    simp [coord, mul_comm]
  have h2 : ContDiff ℝ n (fun y : ℝ => G (coord q + y)) :=
    hn.comp (contDiff_const.add contDiff_id)
  rw [h1, iteratedDeriv_comp_const_mul h2, iteratedDeriv_comp_const_add]
  simp

end FlatTorus

end Manifold
