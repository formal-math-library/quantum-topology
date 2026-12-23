import Canon.Geometry.Manifold.RiemannSurface
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Lemmas.FundamentalGroup.CircleMapDegree
import Canon.Lemmas.HeegaardFloer.AngleTorus
import Canon.Topology.CircleMapDegree

/-!
# Curves that cross the horizontal circle of the torus

A closed curve on the torus `S¹ × S¹` that crosses the circle `S¹ × {1}` transversally changes the
sign of the second angle there, as the sign of the crossing says.

## Main results

* `Published3.DualMap.hasDerivAt_chartAt`: the velocity of a closed curve as a derivative.
* `Published3.DualMap.eventually_im_zpow`: the sign of the powers of the second coordinate near a
  crossing.
* `Published3.DualMap.height`: the map `(x, y) ↦ -y`.
* `Published3.DualMap.mapDegree_eq_degree`: the degree on the fundamental group is that of lifts.
-/

namespace Published3.DualMap

open scoped Manifold ContDiff Topology
open Filter HeegaardFloer

/-- The degree on the fundamental group is that of a lift to the real line. -/
theorem mapDegree_eq_degree (f : C(Circle, Circle)) : Circle.mapDegree f = Circle.degree f := by
  obtain ⟨ι, hι⟩ := Circle.exists_forall_mem_zpowers
  exact (Circle.mulEquivOfPath_map_eq_zpow_iff f hι (PathConnectedSpace.somePath (f 1) 1) _).1
    (Classical.epsilon_spec (p := fun n : ℤ => ∀ ι : FundamentalGroup Circle 1,
      (∀ x, x ∈ Subgroup.zpowers ι) → ∀ a : Path (f 1) 1,
        FundamentalGroup.fundamentalGroupMulEquivOfPath a (FundamentalGroup.map f 1 ι) = ι ^ n)
      ⟨_, fun _ hι a => (Circle.mulEquivOfPath_map_eq_zpow_iff f hι a _).2 rfl⟩ ι hι _)

/-- The velocity of a closed curve of class `C¹`, as the derivative in the chart at its point. -/
theorem hasDerivAt_chartAt {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {δ : Circle → S}
    (hδ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => δ (Circle.exp θ)) (t : ℝ) :
    HasDerivAt (fun θ : ℝ => chartAt ℂ (δ (Circle.exp t)) (δ (Circle.exp θ)))
      (velocity δ (Circle.exp t)) t := by
  have h := (contMDiffAt_iff.1 (hδ t)).2
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    Function.comp_id, modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ, id] at h
  have hd : DifferentiableAt ℝ (fun θ : ℝ => chartAt ℂ (δ (Circle.exp t)) (δ (Circle.exp θ))) t :=
    h.differentiableAt one_ne_zero
  have hv : velocity δ (Circle.exp t) =
      deriv (fun θ : ℝ => chartAt ℂ (δ (Circle.exp t)) (δ (Circle.exp θ))) t := by
    rw [velocity]
    simp_rw [← Circle.exp_add]
    simpa using deriv_comp_const_add
      (fun θ : ℝ => chartAt ℂ (δ (Circle.exp t)) (δ (Circle.exp θ))) t (0 : ℝ)
  rw [hv]
  exact hd.hasDerivAt

/-- The torus of two angles is a Riemann surface. -/
instance : RiemannSurface AngleTorus :=
  { toIsManifold := inferInstance, toT2Space := inferInstance }

/-- The map `(x, y) ↦ -y` from the torus to the circle. -/
noncomputable def height : C(AngleTorus, Circle) := ⟨fun p => -p.2, AngleTorus.continuous_snd.neg⟩

/-- The circle `u ↦ (u, 1)` of the torus has velocity `1`. -/
theorem velocity_horizontal (s : Circle) : velocity (fun u => AngleTorus.mk u 1) s = 1 :=
  AngleTorus.deriv_chartAt_fst 1 s

/-- The circle `u ↦ (1, u)` of the torus has velocity `i`. -/
theorem velocity_vertical (s : Circle) : velocity (fun u => AngleTorus.mk 1 u) s = Complex.I :=
  AngleTorus.deriv_chartAt_snd 1 s

/-- The circle `u ↦ (1, u)` of the torus. -/
noncomputable def vertical : C(Circle, AngleTorus) :=
  ⟨fun u => AngleTorus.mk 1 u, AngleTorus.continuous_mk continuous_const continuous_id⟩

/-- The circle `u ↦ (1, u)` of the torus is of class `C¹`. -/
theorem contMDiff_vertical :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => vertical (Circle.exp θ) :=
  (AngleTorus.contMDiff_snd 1).of_le (by simp)

/-- Near a transverse crossing with the circle `S¹ × {1}` the imaginary part of a positive power of
the second coordinate has the sign of the parameter, times the sign of the crossing. -/
theorem eventually_im_zpow {δ : Circle → AngleTorus}
    (hδ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => δ (Circle.exp θ)) {t : ℝ}
    (h : (δ (Circle.exp t)).2 = 1) (htr : (velocity δ (Circle.exp t)).im ≠ 0) {k : ℤ}
    (hk : 0 < k) :
    ∀ᶠ θ in 𝓝[≠] t, 0 < (velocity δ (Circle.exp t)).im * (θ - t) *
      (((δ (Circle.exp θ)).2 ^ k : Circle) : ℂ).im := by
  set v := velocity δ (Circle.exp t) with hv
  set a : ℝ → ℝ := fun θ => (chartAt ℂ (δ (Circle.exp t)) (δ (Circle.exp θ))).im with ha
  have harg (θ : ℝ) :
      a θ = (((δ (Circle.exp θ)).2 / (δ (Circle.exp t)).2 : Circle) : ℂ).arg := by
    rw [ha]
    exact (congrArg Complex.im (AngleTorus.chart_apply _ _)).trans
      (by simp [AngleTorus.angleChart_apply])
  have hexp (θ : ℝ) : (δ (Circle.exp θ)).2 = Circle.exp (a θ) := by
    rw [harg, h, div_one, Circle.exp_arg]
  have hat : a t = 0 := by
    rw [harg, div_self']
    simp
  have hd : HasDerivAt a v.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_chartAt hδ t)
  have hs : HasDerivAt (fun θ => Real.sin (k * a θ)) (k * v.im) t := by
    have := (hd.const_mul (k : ℝ)).sin
    simpa [hat] using this
  have hpos : 0 < v.im * (k * v.im) := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    have h2 := mul_self_pos.2 htr
    nlinarith
  filter_upwards [((hasDerivAt_iff_tendsto_slope.1 hs).const_mul v.im).eventually
    (eventually_gt_nhds hpos), self_mem_nhdsWithin] with θ hθ (hne : θ ≠ t)
  rw [slope_def_field, hat, mul_zero, Real.sin_zero, sub_zero] at hθ
  have h0 : θ - t ≠ 0 := sub_ne_zero.2 hne
  have h1 := mul_pos hθ (mul_self_pos.2 h0)
  rw [hexp, ← Circle.exp_zsmul, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, zsmul_eq_mul]
  rwa [show v.im * (Real.sin (k * a θ) / (θ - t)) * ((θ - t) * (θ - t)) =
    v.im * (θ - t) * Real.sin (k * a θ) by field_simp] at h1

end Published3.DualMap
