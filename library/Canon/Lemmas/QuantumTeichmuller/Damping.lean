import Canon.QuantumTeichmuller.PartitionFunction

/-!
# The damped limit of an absolutely convergent integral

The Gaussians of the face variables are at most `1` and tend to `1`, so by dominated convergence
an absolutely convergent partition function is the undamped integral.

## Main results

* `QuantumTeichmuller.OrderedTriangulation.Shape.partitionFunction_eq_integral`
-/

noncomputable section

open Filter MeasureTheory
open scoped SchwartzMap Topology

namespace QuantumTeichmuller.OrderedTriangulation

variable {X : OrderedTriangulation}

/-- The damping depends continuously on the face variables. -/
theorem continuous_gaussianDamping (ε : ℝ) :
    Continuous (gaussianDamping (X := X) ε) := by
  unfold gaussianDamping
  fun_prop

/-- The damping lies between `0` and `1` for a positive width. -/
theorem norm_gaussianDamping_le {ε : ℝ} (hε : 0 ≤ ε) (x : X.Face → ℝ) :
    ‖((gaussianDamping ε x : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, gaussianDamping, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hε) (Finset.sum_nonneg fun f _ => sq_nonneg _)

/-- The damped integrals of an absolutely convergent one tend to it. -/
theorem tendsto_integral_gaussianDamping {μ : Measure (X.Face → ℝ)} {f : (X.Face → ℝ) → ℂ}
    (hf : Integrable f μ) :
    Tendsto (fun ε : ℝ => ∫ x, f x * gaussianDamping ε x ∂μ) (𝓝[>] 0) (𝓝 (∫ x, f x ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
    (Eventually.of_forall fun ε => hf.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp (continuous_gaussianDamping ε)).aestronglyMeasurable)
    ?_ hf.norm (Eventually.of_forall fun x => ?_)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine Eventually.of_forall fun x => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_gaussianDamping_le (le_of_lt hε) x)
  · have h : Continuous fun ε : ℝ => f x * gaussianDamping (X := X) ε x := by
      unfold gaussianDamping
      fun_prop
    exact (h.tendsto' 0 (f x) (by simp [gaussianDamping])).mono_left nhdsWithin_le_nhds

/-- An absolutely convergent partition function is the integral. -/
theorem Shape.partitionFunction_eq_integral (α : X.Shape) {b : ℂ}
    {φ : (X.BoundaryFace → ℝ) → ℂ}
    (h : Integrable (fun x => α.integrand b x * φ (X.boundaryValues x)) X.constraintMeasure) :
    α.partitionFunction b φ =
      ∫ x, α.integrand b x * φ (X.boundaryValues x) ∂X.constraintMeasure :=
  (tendsto_integral_gaussianDamping h).limUnder_eq

/-- The partition function of a shaped triangulation **converges absolutely**: the delta factors
are independent, and the product of the weights with every Schwartz function of the boundary
variables is integrable against them over all face variables. -/
def Shape.IsAbsolutelyConvergent (α : X.Shape) (b : ℂ) : Prop :=
  Function.Surjective X.faceForms ∧
    (∀ φ : 𝓢(X.BoundaryFace → ℝ, ℂ),
      Integrable (fun x => α.integrand b x * φ (X.boundaryValues x)) X.constraintMeasure) ∧
    0 < b.re ∧ (b + b⁻¹).im = 0

/-- An absolutely convergent partition function converges: the damped integrals tend to the
undamped one. -/
theorem Shape.IsAbsolutelyConvergent.isConvergent {α : X.Shape} {b : ℂ}
    (h : α.IsAbsolutelyConvergent b) : α.IsConvergent b := by
  refine ⟨h.1, fun φ => ⟨?_, _, tendsto_integral_gaussianDamping (h.2.1 φ)⟩, h.2.2⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (h.2.1 φ).mul_bdd (c := 1)
    (Complex.continuous_ofReal.comp (continuous_gaussianDamping ε)).aestronglyMeasurable
    (Eventually.of_forall (norm_gaussianDamping_le (le_of_lt hε)))

/-- An absolutely convergent closed triangulation has an integrable integrand. -/
theorem Shape.integrable_integrand_of_isClosed (α : X.Shape) {b : ℂ} (hX : X.IsClosed)
    (h : α.IsAbsolutelyConvergent b) : Integrable (α.integrand b) X.constraintMeasure := by
  have : IsEmpty X.BoundaryFace := ⟨fun s => hX _ s.2⟩
  have hone : HasCompactSupport fun _ : X.BoundaryFace → ℝ => (1 : ℂ) :=
    (Set.subsingleton_of_subsingleton.finite.isCompact : IsCompact (closure _))
  simpa using h.2.1 (hone.toSchwartzMap contDiff_const)

/-- For an absolutely convergent closed triangulation every test function is a constant, so the
partition function is the integral. -/
theorem Shape.partitionFunction_eq_integral_of_isClosed (α : X.Shape) {b : ℂ} (hX : X.IsClosed)
    (h : α.IsAbsolutelyConvergent b) (φ : (X.BoundaryFace → ℝ) → ℂ) :
    α.partitionFunction b φ =
      ∫ x, α.integrand b x * φ (X.boundaryValues x) ∂X.constraintMeasure := by
  have : IsEmpty X.BoundaryFace := ⟨fun s => hX _ s.2⟩
  refine α.partitionFunction_eq_integral
    (((α.integrable_integrand_of_isClosed hX h).mul_const (φ 0)).congr
      (Eventually.of_forall fun x => ?_))
  simp only [Subsingleton.elim (X.boundaryValues x) 0]

end QuantumTeichmuller.OrderedTriangulation

end
