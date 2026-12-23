import Canon.Other.Proofs.Knot.SurgeryCoefficient
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingGluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.OpenGluingDehn
import Canon.Other.Proofs.Manifold.Casson.ReciprocalSurgery

/-!
# Surgery with coefficient `1 / n` as Dehn surgery

In the coordinates of the old tube the new solid torus is glued with its meridian along
`μ + n λ`.

## Main results

* `Canon.IsReciprocalGluing.isDehnSurgery`
-/

noncomputable section

open Topology Module
open scoped Manifold ContDiff

namespace Canon

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}
  {K : Set M} {n : ℤ} {τ : Circle × ℂ → M} {σ : Circle × ℂ → N} {ψ : M → N}

/-- The closed tube of an oriented tube has the knot as core. -/
theorem IsOrientedTube.tubeCore_eq (hτ : IsOrientedTube o K τ) :
    tubeCore (fun p : SolidTorus => τ (p.1, p.2)) = K := hτ.range_core

/-- The surgery with coefficient `1 / n` is the Dehn surgery along `μ + n λ` in the coordinates of
its tube. -/
theorem IsReciprocalGluing.isDehnSurgery [CompactSpace M] [T2Space N]
    (h : IsReciprocalGluing o o' K n τ σ ψ) :
    IsDehnSurgery (fun p : SolidTorus => τ (p.1, p.2))
      (Slope.ofCoprime 1 n isCoprime_one_left) N := by
  obtain ⟨hτ, -⟩ := h.tube
  refine isDehnSurgery_of_openGluing hτ.isOpenEmbedding hτ.range_core h.newTube_isOpenEmbedding
    h.contMDiffOn.continuousOn h.injOn h.image_compl (linearGluing 1 n 1 0 (by ring))
    (fun t r hr => ?_) (isRepresentedBy_linearGluing _ _)
  rw [h.gluing _ _ (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _))]
  simp [linearGluing, reciprocalTwist, Complex.arg_real_mul _ hr, Circle.exp_arg, mul_assoc]

end Canon

end
