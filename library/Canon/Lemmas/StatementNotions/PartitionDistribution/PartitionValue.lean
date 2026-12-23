/-
The partition value of a closed triangulation as the value of its partition function.
-/
import Canon.Lemmas.StatementNotions.AdmissibleTriangulation.Damping
import Canon.Lemmas.StatementNotions.PartitionDistribution.Gluing
import Canon.QuantumTeichmuller.KnotTriangulations

/-!
# The partition value of a closed triangulation

A triangulation without boundary faces has no boundary variables.  Its partition function is a
distribution on a point, a number times the evaluation, and the number is the partition value.

## Main results

* `StatementNotions.hasPartitionValue_iff_exists_isPartitionDistribution`
-/

noncomputable section

open Filter MeasureTheory QuantumTeichmuller QuantumTeichmuller.OrderedTriangulation
open scoped SchwartzMap Topology Real

namespace StatementNotions

variable {X : OrderedTriangulation} {b : ℂ} {Q : ℝ} {α : X.Shape}

/-- At the parameters of the Teichmüller TQFT the product of the weights, damped by a Gaussian of
the face variables, is integrable. -/
theorem integrable_integrand_mul_gaussianDamping (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (hX : Function.Surjective X.faceForms) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x => α.integrand b x * gaussianDamping ε x) X.constraintMeasure := by
  obtain ⟨ν, hν, hmap⟩ := exists_map_subtype_eq_constraintMeasure hX
  obtain ⟨M, hM⟩ := α.exists_norm_integrand_le hQ hb
  have hc := α.continuous_integrand hQ hb
  have hd : Continuous fun x => α.integrand b x * (gaussianDamping ε x : ℂ) :=
    hc.mul (Complex.continuous_ofReal.comp (by unfold gaussianDamping; fun_prop))
  rw [← hmap, integrable_map_measure hd.aestronglyMeasurable
    measurable_subtype_coe.aemeasurable]
  refine (integrable_mul_complexGaussian_of_bounded ν (hc.comp continuous_subtype_val)
    (fun x => hM x) (P := √(ε / π) • (LinearMap.ker X.faceForms).subtype) fun x hx =>
      Subtype.ext ((smul_eq_zero.1 hx).resolve_left
        (Real.sqrt_pos.2 (div_pos hε Real.pi_pos)).ne')).congr (Eventually.of_forall fun x => ?_)
  exact congrArg (α.integrand b x * ·) (complexGaussian_smul_id hε.le (x : X.Face → ℝ))

/-- **The partition value is the partition function of a closed triangulation.**  With no boundary
variables the partition function is the evaluation of functions on a point times a number, and that
number is the partition value. -/
theorem hasPartitionValue_iff_exists_isPartitionDistribution (hQ : 0 < Q)
    (hb : b + b⁻¹ = (Q : ℂ)) (hX : X.IsClosed) {z : ℂ} :
    α.HasPartitionValue b z ↔ ∃ Z : 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ,
      IsPartitionDistribution b α Z ∧ ∀ φ, Z φ = z * φ 0 := by
  have : IsEmpty X.BoundaryFace := ⟨fun s => hX _ s.2⟩
  have h0 : ∀ (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) (x : X.Face → ℝ), φ (X.boundaryValues x) = φ 0 :=
    fun φ x => by rw [Subsingleton.elim (X.boundaryValues x) 0]
  constructor
  · intro h
    refine ⟨z • (BoundedContinuousFunction.evalCLM ℂ 0).comp
      (SchwartzMap.toBoundedContinuousFunctionCLM ℂ (X.BoundaryFace → ℝ) ℂ),
      ⟨h.2.1, fun φ => ?_⟩, fun φ => rfl⟩
    refine (h.2.2.2.1.mul_const (φ 0)).congr fun ε => ?_
    rw [← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [h0]; ring)
  · rintro ⟨Z, hZ, h⟩
    have hone : HasCompactSupport fun _ : X.BoundaryFace → ℝ => (1 : ℂ) :=
      (Set.subsingleton_of_subsingleton.finite.isCompact : IsCompact (closure _))
    refine ⟨hX, hZ.1, eventually_nhdsWithin_of_forall fun ε hε =>
      integrable_integrand_mul_gaussianDamping hQ hb hZ.1 hε, ?_,
      (AndersenKashaev.parameter_cases hQ hb).1, by simp [hb]⟩
    simpa [h] using hZ.2 (hone.toSchwartzMap contDiff_const)

end StatementNotions

end
