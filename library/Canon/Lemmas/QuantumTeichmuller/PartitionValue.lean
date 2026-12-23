/-
The partition value of a closed triangulation as the integral of the product of the weights.
-/
import Canon.Lemmas.QuantumTeichmuller.BalancedMoves.Values
import Canon.Lemmas.QuantumTeichmuller.Damping
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.Pushforward

/-!
# The partition value without damping

The partition value of a closed triangulation is a limit of integrals damped by Gaussians.  It is
the integral of the product of the tetrahedral weights where that converges absolutely.  On every
admissible closed triangulation it is the value at `1` of the continuous extension of this integral
to functions that do not decay, by which Andersen and Kashaev define the partition function.

## Main results

In the namespace `QuantumTeichmuller.OrderedTriangulation.Shape`:

* `hasPartitionValue_iff_eq_integral`: absolutely convergent integrals.
* `existsUnique_hasPartitionValue`: admissible triangulations have one partition value.
* `hasPartitionValue_iff_exists_pushforward`: it is the value of the extension.
-/

open Filter MeasureTheory OscillatoryIntegral Topology
open scoped SchwartzMap

namespace QuantumTeichmuller.OrderedTriangulation.Shape

variable {X : OrderedTriangulation} {α : X.Shape} {b z : ℂ} (hX : X.IsClosed) (hb : 0 < b.re)
  (hb' : (b + b⁻¹).im = 0)
include hX hb hb'

/-- **An absolutely convergent partition value is the integral**: if the delta factors are
independent and the product of the weights is integrable against them, its integral is the only
partition value. -/
theorem hasPartitionValue_iff_eq_integral (hs : Function.Surjective X.faceForms)
    (h : Integrable (α.integrand b) X.constraintMeasure) :
    α.HasPartitionValue b z ↔ z = ∫ x, α.integrand b x ∂X.constraintMeasure := by
  have ht := tendsto_integral_gaussianDamping h
  refine ⟨fun hz => tendsto_nhds_unique hz.2.2.2.1 ht, fun hz => ⟨hX, hs, ?_, hz ▸ ht, hb, hb'⟩⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact h.mul_bdd (c := 1)
    (Complex.continuous_ofReal.comp (continuous_gaussianDamping ε)).aestronglyMeasurable
    (Eventually.of_forall (norm_gaussianDamping_le (le_of_lt hε)))

/-- **Admissible closed triangulations have exactly one partition value.** -/
theorem existsUnique_hasPartitionValue (hA : X.IsAdmissible) : ∃! z, α.HasPartitionValue b z := by
  have hQ : 0 < (b + b⁻¹).re := add_pos hb (AndersenKashaev.inv_re_pos hb)
  obtain ⟨φ, hφ⟩ := exists_schwartzMap_eq_one hX
  have h := fun w : ℂ => hasPartitionValue_iff (z := w) (α := α) (isAdmissible_iff_isRigid.1 hA) hX
    hQ (Complex.ext rfl hb') hφ
  exact ⟨_, (h _).2 rfl, fun w hw => ((h w).1 hw).symm⟩

/-- **The partition value is that of the source.**  On an admissible closed triangulation it is `z`
if and only if integration against the product of the tetrahedral weights extends from Schwartz
functions of the face variables to a linear functional `T`, continuous for pointwise convergence of
smooth functions with common bounds on their derivatives, and `T 1 = z`. -/
theorem hasPartitionValue_iff_exists_pushforward (hA : X.IsAdmissible) :
    α.HasPartitionValue b z ↔ ∃ T : ((X.Face → ℝ) → ℂ) →ₗ[ℂ] ℂ,
      (∀ ψ : 𝓢(X.Face → ℝ, ℂ), T ψ = ∫ x, α.integrand b x * ψ x ∂X.constraintMeasure) ∧
      IsBoundedlyContinuous X.boundaryValues T ∧ T (fun _ => 1) = z := by
  have hQ : 0 < (b + b⁻¹).re := add_pos hb (AndersenKashaev.inv_re_pos hb)
  have hbQ : b + b⁻¹ = ((b + b⁻¹).re : ℂ) := Complex.ext rfl hb'
  obtain ⟨φ, hφ⟩ := exists_schwartzMap_eq_one hX
  have h1 : (fun x : X.Face → ℝ => φ (X.boundaryValues x)) = fun _ => 1 := funext fun _ => hφ _
  rw [hasPartitionValue_iff (isAdmissible_iff_isRigid.1 hA) hX hQ hbQ hφ]
  constructor
  · rintro rfl
    obtain ⟨T, hT, hT', hZ⟩ := (α.isConvergent_iff_exists_pushforward hA hb hb'
      fun φ => α.partitionFunction b φ).1
      ⟨α.isConvergent_of_isNondegenerate hQ hbQ hA.isNondegenerate, fun _ => rfl⟩
    exact ⟨T, hT, hT', h1 ▸ hZ φ⟩
  · rintro ⟨T, hT, hT', rfl⟩
    rw [← α.eq_partitionFunction hQ hbQ hA.isNondegenerate hT hT' φ, h1]

end QuantumTeichmuller.OrderedTriangulation.Shape
