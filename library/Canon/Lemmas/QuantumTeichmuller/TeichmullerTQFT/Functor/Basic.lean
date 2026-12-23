/-
Bounds on the integrand of a partition function.
-/
import Canon.Lemmas.AndersenKashaev.Tempered
import Canon.Lemmas.QuantumTeichmuller.Damping
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Gauge

/-!
# Bounds on the integrand

Let `b + b⁻¹ = Q > 0`.  The integrand of a shaped triangulation is continuous, bounded, and
comparable to the exponential of its piecewise linear rate.  When no sides are glued, the partition
function converges absolutely and is not zero.

## Main results

* `QuantumTeichmuller.OrderedTriangulation.Shape.exists_norm_integrand_bounds`
* `QuantumTeichmuller.OrderedTriangulation.Shape.isAbsolutelyConvergent_of_forall_boundary`
* `QuantumTeichmuller.OrderedTriangulation.Shape.exists_partitionFunction_ne_zero`
-/

noncomputable section

open MeasureTheory Filter Topology Complex Finset
open scoped Real SchwartzMap ComplexConjugate ENNReal NNReal ContDiff

namespace QuantumTeichmuller

namespace OrderedTriangulation

variable {X : OrderedTriangulation}

/-- The difference of the two variables on which the dilogarithm of a tetrahedron depends. -/
def shearVar (X : OrderedTriangulation) (x : X.Face → ℝ) (t : X.Tet) : ℝ :=
  x (X.face t 3) - x (X.face t 2)

/-- The exponent of the modulus of the integrand, up to a bounded term. -/
def Shape.totalRate (α : X.Shape) (Q : ℝ) (x : X.Face → ℝ) : ℝ :=
  ∑ t, weightRate Q (α.angle t 0 / π) (α.angle t 2 / π) (X.shearVar x t)

variable {b : ℂ} {Q : ℝ}

/-- The rate of a shaped tetrahedron is not positive. -/
theorem Shape.weightRate_nonpos (hQ : 0 < Q) (α : X.Shape) (t : X.Tet) (u : ℝ) :
    weightRate Q (α.angle t 0 / π) (α.angle t 2 / π) u ≤ 0 := by
  have h := α.sum_angle t
  rw [Fin.sum_univ_three] at h
  have h2 : 0 < α.angle t 2 / π := div_pos (α.angle_pos t 2) Real.pi_pos
  have h02 : α.angle t 0 / π + α.angle t 2 / π < 1 := by
    rw [← add_div, div_lt_one Real.pi_pos]
    linarith [α.angle_pos t 1]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  rcases le_total u 0 with hu | hu
  · rw [max_eq_right hu]
    nlinarith
  · rw [max_eq_left hu]
    nlinarith

/-- The rate moves by at most a constant times a displacement of its variable. -/
theorem exists_abs_weightRate_add_sub_le (Q a₁ a₃ : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u d : ℝ,
      |weightRate Q a₁ a₃ (u + d) - weightRate Q a₁ a₃ u| ≤ L * |d| := by
  refine ⟨|π * Q| * (|a₃| + |1 - a₁|), by positivity, fun u d => ?_⟩
  have hm : |max (u + d) 0 - max u 0| ≤ |d| := by simpa using abs_max_sub_max_le_abs (u + d) u 0
  have e : weightRate Q a₁ a₃ (u + d) - weightRate Q a₁ a₃ u =
      π * Q * (a₃ * d - (1 - a₁) * (max (u + d) 0 - max u 0)) := by
    simp only [weightRate]; ring
  rw [e, abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc _ ≤ |a₃ * d| + |(1 - a₁) * (max (u + d) 0 - max u 0)| := abs_sub _ _
    _ ≤ |a₃| * |d| + |1 - a₁| * |d| := by
        rw [abs_mul, abs_mul]
        gcongr
    _ = _ := by ring

/-- The modulus of the integrand is the exponential of the total rate, up to constants. -/
theorem Shape.exists_norm_integrand_bounds (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (α : X.Shape) :
    ∃ C : ℝ, ∀ x, Real.exp (α.totalRate Q x - C) ≤ ‖α.integrand b x‖ ∧
      ‖α.integrand b x‖ ≤ Real.exp (α.totalRate Q x + C) := by
  choose C hC using fun t : X.Tet =>
    exists_norm_extWeight_bounds hQ hb (α.angle_div_pi_mem t).1
  have hb' := fun (t : X.Tet) (x : X.Face → ℝ) => hC t (X.sign t) _ (α.angle t 2 / π) le_rfl
    (α.angle_div_pi_mem t).2.le (X.shearVar x t) (x (X.face t 0))
  refine ⟨∑ t, C t, fun x => ?_⟩
  rw [α.integrand_eq_prod hQ hb, norm_prod, Shape.totalRate, ← sum_sub_distrib, ← sum_add_distrib,
    Real.exp_sum, Real.exp_sum]
  exact ⟨prod_le_prod (fun t _ => (Real.exp_pos _).le) fun t _ => (hb' t x).1,
    prod_le_prod (fun t _ => norm_nonneg _) fun t _ => (hb' t x).2⟩

/-- The integrand has no zero. -/
theorem Shape.integrand_ne_zero (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (α : X.Shape)
    (x : X.Face → ℝ) : α.integrand b x ≠ 0 := by
  obtain ⟨C, hC⟩ := α.exists_norm_integrand_bounds hQ hb
  exact norm_pos_iff.1 (lt_of_lt_of_le (Real.exp_pos _) (hC x).1)

/-- The integrand is bounded. -/
theorem Shape.exists_norm_integrand_le (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (α : X.Shape) :
    ∃ M : ℝ, ∀ x, ‖α.integrand b x‖ ≤ M := by
  obtain ⟨C, hC⟩ := α.exists_norm_integrand_bounds hQ hb
  refine ⟨Real.exp C, fun x => (hC x).2.trans (Real.exp_le_exp.2 ?_)⟩
  have : α.totalRate Q x ≤ 0 := sum_nonpos fun t _ => α.weightRate_nonpos hQ t _
  linarith

/-- The values on the boundary depend continuously on the face variables. -/
theorem continuous_boundaryValues : Continuous X.boundaryValues :=
  continuous_pi fun _ => continuous_apply _

/-- The constraint measure is the image of a Haar measure on the common zero set of the forms. -/
theorem exists_map_subtype_eq_constraintMeasure (hX : Function.Surjective X.faceForms) :
    ∃ ν : Measure (LinearMap.ker X.faceForms), ν.IsAddHaarMeasure ∧
      ν.map Subtype.val = X.constraintMeasure := by
  obtain ⟨ν, ⟨hν, hs⟩, -⟩ := AndersenKashaev.existsUnique_kernelMeasure X.faceForms hX
  have hv : Measurable (Subtype.val : LinearMap.ker X.faceForms → X.Face → ℝ) :=
    measurable_subtype_coe
  obtain ⟨s, hs'⟩ := X.faceForms.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hX)
  refine ⟨ν, hν, (IsSliceMeasure.eq_constraintMeasure hX ?_).symm⟩
  refine IsSliceMeasure.of_section ((ae_map_iff hv.aemeasurable (measurableSet_eq_fun
    X.faceForms.continuous_of_finiteDimensional.measurable measurable_const)).2
      (Eventually.of_forall fun x => x.2)) hs' ?_
  have hm : Measurable fun p : (X.Face → ℝ) × (X.Tet → ℝ) => p.1 + s p.2 :=
    measurable_fst.add (s.continuous_of_finiteDimensional.measurable.comp measurable_snd)
  refine ⟨hm, ?_⟩
  rw [← Measure.map_id (μ := (volume : Measure (X.Tet → ℝ))),
    Measure.map_prod_map ν volume hv measurable_id, Measure.map_map hm (hv.prodMap measurable_id)]
  exact hs s hs'

variable (hX : ∀ s, X.partner s = s)
include hX

/-- With no gluings the forms of the delta factors are independent. -/
theorem faceForms_surjective_of_forall_boundary : Function.Surjective X.faceForms := by
  intro u
  refine ⟨fun a => Quot.lift (fun s : X.Tet × Fin 4 => if s.2 = 0 then u s.1 else 0)
    (fun a c (hac : X.partner a = c) => by rw [hX a] at hac; rw [hac]) a, funext fun t => ?_⟩
  show (if (0 : Fin 4) = 0 then u t else 0) - (if (1 : Fin 4) = 0 then u t else 0) +
    (if (2 : Fin 4) = 0 then u t else 0) = u t
  simp

/-- With no gluings the boundary values determine the face variables. -/
theorem boundaryValues_injective_of_forall_boundary : Function.Injective X.boundaryValues := by
  intro x y hxy
  funext a
  induction a using Quot.ind with
  | mk s => exact congrFun hxy ⟨s, hX s⟩

/-- With no gluings the partition function converges absolutely. -/
theorem Shape.isAbsolutelyConvergent_of_forall_boundary (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (α : X.Shape) : α.IsAbsolutelyConvergent b := by
  have hsurj := faceForms_surjective_of_forall_boundary hX
  refine ⟨hsurj, fun φ => ?_, (AndersenKashaev.parameter_cases hQ hb).1, by simp [hb]⟩
  obtain ⟨ν, hν, hmap⟩ := exists_map_subtype_eq_constraintMeasure hsurj
  let B : (X.Face → ℝ) →ₗ[ℝ] X.BoundaryFace → ℝ :=
    LinearMap.pi fun s => LinearMap.proj (X.face s.1.1 s.1.2)
  obtain ⟨M, hM⟩ := α.exists_norm_integrand_le hQ hb
  obtain ⟨T, hT⟩ := AndersenKashaev.exists_clm_eq_integral_comp ν
    (LinearMap.toContinuousLinearMap (B ∘ₗ (LinearMap.ker X.faceForms).subtype))
    (fun x y hxy => Subtype.ext (boundaryValues_injective_of_forall_boundary hX hxy))
    ((α.continuous_integrand hQ hb).comp continuous_subtype_val) (fun x => hM _)
  rw [← hmap, integrable_map_measure]
  · exact (hT φ).1
  · exact ((α.continuous_integrand hQ hb).mul
      (φ.continuous.comp continuous_boundaryValues)).aestronglyMeasurable
  · exact measurable_subtype_coe.aemeasurable

/-- With no gluings the partition function is not zero. -/
theorem Shape.exists_partitionFunction_ne_zero (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (α : X.Shape) : ∃ φ : 𝓢(X.BoundaryFace → ℝ, ℂ), α.partitionFunction b φ ≠ 0 := by
  have hsurj := faceForms_surjective_of_forall_boundary hX
  obtain ⟨ν, hν, hmap⟩ := exists_map_subtype_eq_constraintMeasure hsurj
  set c : ℂ := α.integrand b 0
  have hc : c ≠ 0 := α.integrand_ne_zero hQ hb 0
  set g : LinearMap.ker X.faceForms → ℝ := fun x => (conj c * α.integrand b x.1).re
  have hg : Continuous g :=
    continuous_re.comp (continuous_const.mul ((α.continuous_integrand hQ hb).comp
      continuous_subtype_val))
  have hB : IsClosedEmbedding fun x : LinearMap.ker X.faceForms => X.boundaryValues x.1 :=
    (LinearMap.isClosedEmbedding_of_injective (f :=
      (LinearMap.pi fun s => LinearMap.proj (X.face s.1.1 s.1.2) :
        (X.Face → ℝ) →ₗ[ℝ] X.BoundaryFace → ℝ) ∘ₗ (LinearMap.ker X.faceForms).subtype)
      (LinearMap.ker_eq_bot.2 fun x y hxy =>
        Subtype.ext (boundaryValues_injective_of_forall_boundary hX hxy)))
  have hpos : 0 < g 0 := by
    show 0 < (conj c * c).re
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    exact Complex.normSq_pos.2 hc
  obtain ⟨U, hU, hUg⟩ := (hB.isInducing.isOpen_iff).1
    (isOpen_lt continuous_const hg : IsOpen {x | 0 < g x})
  have h0 : X.boundaryValues 0 ∈ U := by
    have : (0 : LinearMap.ker X.faceForms) ∈ {x | 0 < g x} := hpos
    rw [← hUg] at this
    exact this
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU _ h0
  let χ : ContDiffBump (X.boundaryValues 0) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hχs : ContDiff ℝ ∞ fun y => ((χ y : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hχc : HasCompactSupport fun y => ((χ y : ℝ) : ℂ) :=
    χ.hasCompactSupport.comp_left Complex.ofReal_zero
  refine ⟨hχc.toSchwartzMap hχs, fun hz => ?_⟩
  have hcont : Continuous fun x : X.Face → ℝ =>
      α.integrand b x * ((χ (X.boundaryValues x) : ℝ) : ℂ) :=
    (α.continuous_integrand hQ hb).mul (hχs.continuous.comp continuous_boundaryValues)
  have hint : Integrable
      (fun x => α.integrand b x.1 * ((χ (X.boundaryValues x.1) : ℝ) : ℂ)) ν := by
    have := (α.isAbsolutelyConvergent_of_forall_boundary hX hQ hb).2.1 (hχc.toSchwartzMap hχs)
    rw [← hmap, integrable_map_measure] at this
    · exact this
    · exact hcont.aestronglyMeasurable
    · exact measurable_subtype_coe.aemeasurable
  set F : LinearMap.ker X.faceForms → ℝ := fun x => g x * χ (X.boundaryValues x.1)
  have hF0 : ∀ x, 0 ≤ F x := fun x => by
    by_cases hx : X.boundaryValues x.1 ∈ U
    · exact mul_nonneg (le_of_lt (show x ∈ {x | 0 < g x} from hUg ▸ hx)) χ.nonneg
    · have : χ (X.boundaryValues x.1) = 0 := χ.zero_of_le_dist (not_lt.1 fun h => hx (hball h))
      simp [F, this]
  have hFi : ∫ x, F x ∂ν = 0 := by
    have e : ∀ x : LinearMap.ker X.faceForms, F x =
        (conj c * (α.integrand b x.1 * ((χ (X.boundaryValues x.1) : ℝ) : ℂ))).re := fun x => by
      rw [← mul_assoc, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    simp only [e]
    refine (integral_re (hint.const_mul _)).trans ?_
    rw [integral_const_mul]
    have hz' : ∫ x, α.integrand b x.1 * ((χ (X.boundaryValues x.1) : ℝ) : ℂ) ∂ν = 0 := by
      have e : α.partitionFunction b (fun y => ((χ y : ℝ) : ℂ)) =
          ∫ x, α.integrand b x.1 * ((χ (X.boundaryValues x.1) : ℝ) : ℂ) ∂ν := by
        rw [α.partitionFunction_eq_integral (φ := fun y => ((χ y : ℝ) : ℂ))
          ((α.isAbsolutelyConvergent_of_forall_boundary hX hQ hb).2.1 (hχc.toSchwartzMap hχs)),
          ← hmap, integral_map measurable_subtype_coe.aemeasurable
          hcont.aestronglyMeasurable]
      exact e.symm.trans hz
    rw [hz', mul_zero, map_zero]
  have hFc : Continuous F :=
    hg.mul (χ.continuous.comp (continuous_boundaryValues.comp continuous_subtype_val))
  have hFint : Integrable F ν := by
    refine (hint.const_mul (conj c)).re.congr (Eventually.of_forall fun x => ?_)
    show RCLike.re (_ : ℂ) = _
    rw [← mul_assoc]
    simp [F, g, mul_re]
  refine ((integral_pos_iff_support_of_nonneg hF0 hFint).2
    ((hFc.isOpen_support.measure_pos ν ⟨0, ?_⟩))).ne' hFi
  have h1 : χ (X.boundaryValues 0) = 1 :=
    χ.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le)
  simpa [F, h1] using hpos.ne'

omit hX

end OrderedTriangulation

end QuantumTeichmuller

end
