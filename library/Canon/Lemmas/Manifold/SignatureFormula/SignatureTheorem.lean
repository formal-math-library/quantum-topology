/-
The signature theorem in dimension four.
-/
import Canon.Lemmas.Manifold.Pontryagin.BordismInvariance
import Canon.Lemmas.Manifold.SignatureFormula.SignatureIntegral
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# The signature theorem in dimension four

The integral of the Pontryagin form of a closed oriented four-manifold is three times its
signature.  The form is that of any tangent data: the tangent spaces as a direct summand of a
vector space, which carry a connection.  As the integral does not depend on the data, the manifold
may be immersed isometrically in a Euclidean space, where the theorem is the local index formula of
the operator `d + δ` graded by the star.

## Main results

* `Supplements.exists_isIsometricImmersion`: closed manifolds are immersed isometrically.
* `Supplements.integral_form_eq_three_mul_signature`: the signature theorem.
-/

open Module FurtherNotions.WeightFiltration
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Supplements

/-- **Every closed manifold is isometrically immersed** in a Euclidean space, for some metric. -/
theorem exists_isIsometricImmersion {n : ℕ} (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    [CompactSpace M] :
    ∃ (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (r : ℕ) (f : M → EuclideanSpace ℝ (Fin r)),
      IsIsometricImmersion g f := by
  obtain ⟨r, f, hf, -, hi⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := M)
  have hd : ∀ (x : M) (u : EuclideanSpace ℝ (Fin n)),
      mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) f x u = modelDeriv f x u := fun x u => by
    refine (Manifold.mfderiv_apply_eq_fderivWithin (hf.mdifferentiableAt (by simp)) u).trans ?_
    rw [ModelWithCorners.range_eq_univ, fderivWithin_univ]
    rfl
  refine ⟨inducedMetric (innerSL ℝ) hf (fun a b => real_inner_comm b a) fun x v hv => ?_, r, f, hf,
    fun _ _ _ => rfl⟩
  refine (real_inner_self_pos (x := modelDeriv f x v)).2 fun h0 => hv (hi x ?_)
  exact ((hd x v).trans h0).trans (map_zero (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) f x)).symm

/-- **The signature theorem in dimension four.**  The integral of the Pontryagin form of a closed
oriented four-manifold is three times the signature. -/
theorem integral_form_eq_three_mul_signature {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]
    (o : Manifold.Orientation (𝓡 4) M) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (D : Manifold.TangentData (𝓡 4) M F) :
    Manifold.integral (𝓡 4) o D.form = 3 * (Manifold.signature 1 o : ℝ) := by
  obtain ⟨g, r, f, h⟩ := exists_isIsometricImmersion M (n := 4)
  exact (D.integral_form_eq o finrank_euclideanSpace_fin h.tangentData).trans (h.integral_form o)

end Supplements
