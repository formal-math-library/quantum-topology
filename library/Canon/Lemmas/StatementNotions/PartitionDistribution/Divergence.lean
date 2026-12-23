/-
Partition functions that do not converge absolutely.
-/
import Canon.Lemmas.StatementNotions.AdmissibleTriangulation.Integrand

/-!
# Partition functions that do not converge absolutely

In a direction in which the arguments of the dilogarithms vanish, the modulus of the integrand of a
partition function does not change.  If the boundary values do not change either, the integral does
not converge absolutely.

## Main results

* `StatementNotions.not_integrable_of_forall_norm_add_smul`: a function whose modulus is constant in a
  direction is not integrable.
* `StatementNotions.not_integrable_integrand_mul`: nor is the integrand of a partition function.
-/

noncomputable section

open MeasureTheory QuantumTeichmuller QuantumTeichmuller.OrderedTriangulation Set

namespace StatementNotions

/-- A continuous function whose modulus is constant in a direction is not integrable, unless it is
zero. -/
theorem not_integrable_of_forall_norm_add_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsAddHaarMeasure]
    {G : E → ℂ} (hG : Continuous G) {k : E} (hk : k ≠ 0) (h : ∀ (s : ℝ) x, ‖G (x + s • k)‖ = ‖G x‖)
    {x₀ : E} (h0 : G x₀ ≠ 0) : ¬ Integrable G ν := by
  intro hi
  have hc : 0 < ‖G x₀‖ / 2 := half_pos (norm_pos_iff.2 h0)
  have hopen : IsOpen {x | ‖G x₀‖ / 2 < ‖G x‖} := isOpen_lt continuous_const hG.norm
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 hopen x₀ (half_lt_self (norm_pos_iff.2 h0))
  let M : ℝ := 2 * r / ‖k‖
  have hM : M * ‖k‖ = 2 * r := div_mul_cancel₀ _ (norm_ne_zero_iff.2 hk)
  let T (n : ℕ) : Set E := (fun x => x + (n * M) • k) ⁻¹' Metric.ball x₀ r
  have hT : Pairwise fun m n => Disjoint (T m) (T n) := fun m n hmn => by
    refine disjoint_left.2 fun x hm hn => ?_
    have h1 : dist (x + (m * M) • k) (x + (n * M) • k) < r + r :=
      (dist_triangle_right _ _ x₀).trans_lt (add_lt_add hm hn)
    rw [dist_add_left, dist_eq_norm, ← sub_smul, ← sub_mul, norm_smul, norm_mul, mul_assoc,
      Real.norm_of_nonneg (by positivity : 0 ≤ M), hM, ← two_mul] at h1
    have h2 : (1 : ℝ) ≤ ‖(m : ℝ) - n‖ := by
      have : (1 : ℤ) ≤ |(m : ℤ) - n| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hmn))
      rw [Real.norm_eq_abs]
      exact_mod_cast this
    nlinarith
  have hmeas (n : ℕ) : MeasurableSet (T n) :=
    (continuous_id.add continuous_const).measurable measurableSet_ball
  have hle : ν (⋃ n, T n) ≤ ν {x | ‖G x₀‖ / 2 ≤ ‖G x‖} := measure_mono <| iUnion_subset
    fun n x hx => (hB hx).le.trans_eq (h _ x)
  rw [measure_iUnion hT hmeas] at hle
  simp only [T, measure_preimage_add_right] at hle
  rw [ENNReal.tsum_const_eq_top_of_ne_zero (Metric.measure_ball_pos ν x₀ hr).ne'] at hle
  exact (hi.measure_norm_ge_lt_top hc).not_ge hle

/-- If neither the arguments of the dilogarithms nor the boundary values change in a direction of
the common zero set of the delta factors, the partition function does not converge absolutely. -/
theorem not_integrable_integrand_mul {X : OrderedTriangulation} {b : ℂ} {Q : ℝ} (hQ : 0 < Q)
    (hb : b + b⁻¹ = (Q : ℂ)) (hX : Function.Surjective X.faceForms) (α : X.Shape)
    {k : X.Face → ℝ} (hk : k ≠ 0) (h1 : X.faceForms k = 0) (h2 : X.shearVar k = 0)
    (h3 : X.boundaryValues k = 0) {φ : (X.BoundaryFace → ℝ) → ℂ} (hφ : Continuous φ)
    (h0 : φ 0 ≠ 0) :
    ¬ Integrable (fun x => α.integrand b x * φ (X.boundaryValues x)) X.constraintMeasure := by
  obtain ⟨ν, hν, hmap⟩ := exists_map_subtype_eq_constraintMeasure hX
  have hc : Continuous fun x => α.integrand b x * φ (X.boundaryValues x) :=
    (α.continuous_integrand hQ hb).mul (hφ.comp continuous_boundaryValues)
  rw [← hmap, integrable_map_measure hc.aestronglyMeasurable measurable_subtype_coe.aemeasurable]
  refine not_integrable_of_forall_norm_add_smul ν (hc.comp continuous_subtype_val)
    (k := ⟨k, h1⟩) (fun h => hk (congrArg Subtype.val h)) (fun s x => ?_) (x₀ := 0) ?_
  · have h4 : X.shearVar (s • k) = 0 := funext fun t => by
      have := congrFun h2 t
      simp only [shearVar, Pi.smul_apply, Pi.zero_apply, ← smul_sub] at this ⊢
      rw [this, smul_zero]
    have h5 : X.boundaryValues (x + s • k) = X.boundaryValues x := funext fun t => by
      have := congrFun h3 t
      simp only [boundaryValues, Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at this ⊢
      rw [this, smul_zero, add_zero]
    show ‖α.integrand b (x + s • k) * φ (X.boundaryValues (x + s • k))‖ = _
    have h6 (r : ℝ) : ‖Complex.exp (2 * Real.pi * Complex.I * r)‖ = 1 := by
      rw [← Complex.norm_exp_ofReal_mul_I (2 * Real.pi * r)]
      congr 2
      push_cast
      ring
    rw [integrand_add α h4, h5, norm_mul, norm_mul, h6, mul_one, ← norm_mul]
    rfl
  · exact mul_ne_zero (α.integrand_ne_zero hQ hb _) h0

end StatementNotions

end
