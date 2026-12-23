import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Skein.Transfer
import Canon.Lemmas.Manifold3.BoundaryParallel
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.Transport
import Canon.Lemmas.Manifold3.TwoSidedBasic
import Canon.Lemmas.TopManifold.SubmanifoldBasic
import Canon.Manifold3.Small

/-!
# Carrying small 3-manifolds into `Type`

A compact manifold with boundary is diffeomorphic to one carried by a subset of a Euclidean space,
and smallness passes along homeomorphisms.

## Main results

* `Manifold3.IsSmall.of_homeomorph`: smallness passes along homeomorphisms.
* `Manifold3.exists_carrier_halfSpace`: the manifold in `Type`.
-/

open Set Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

/-- Smallness passes along homeomorphisms. -/
theorem IsSmall.of_homeomorph {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (e : M ≃ₜ N) (h : IsSmall M) : IsSmall N := by
  rintro ⟨S, h₁, h₂, h₃, h₄, h₅, h₆⟩
  refine h ⟨e.symm '' S, (TopManifold.isProperSubmanifold_image_homeomorph e.symm).2 h₁,
    e.symm.isCompact_image.2 h₂, e.symm.isConnected_image.2 h₃,
    (isTwoSided_image_homeomorph_iff e.symm).2 h₄, ?_,
    fun hp => h₆ ((isBoundaryParallel_image_iff e.symm).1 hp)⟩
  refine h₅.imp (isIncompressible_image_iff e.symm).2 fun ⟨⟨f⟩, hb⟩ =>
    ⟨⟨(e.symm.image S).symm.trans f⟩, fun hb' => hb ((Transport.boundsBall_image_iff e.symm).1 hb')⟩

/-- A compact oriented manifold with boundary is diffeomorphic, preserving orientation, to one in
`Type`. -/
theorem exists_carrier_halfSpace {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (o : Manifold.Orientation (𝓡∂ 3) M) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : CompactSpace N)
      (_ : ChartedSpace (EuclideanHalfSpace 3) N) (_ : IsManifold (𝓡∂ 3) ∞ N)
      (o' : Manifold.Orientation (𝓡∂ 3) N) (Φ : M ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ N), o.Preserves o' Φ := by
  obtain ⟨n, f, -, hf, -⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ 3) (M := M)
  let e : range f ≃ₜ M := hf.isEmbedding.toHomeomorph.symm
  let _ := e.chartedSpacePullback (H := EuclideanHalfSpace 3)
  have := e.symm.compactSpace
  have := e.isManifold_pullback (𝓡∂ 3) ∞
  let Φ : M ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ range f := (e.diffeomorphPullback (𝓡∂ 3) ∞).symm
  have hsm : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 Φ.symm := Φ.symm.contMDiff.of_le (by simp)
  have hbij : ∀ x, Bijective (Canon.differential (𝓡∂ 3) (𝓡∂ 3) Φ.symm x) := fun x =>
    (Φ.symm.mfderivToContinuousLinearEquiv (by simp) x).bijective
  let o₁ := o.toOther.comap (Φ.symm : range f → M) hsm hbij
  refine ⟨range f, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Manifold.Orientation.ofOther o₁, Φ, ?_⟩
  have h : (Manifold.Orientation.ofOther o₁).Preserves o Φ.symm :=
    (Manifold.Orientation.preserves_toOther_iff _ _ _).1
      (Canon.ManifoldOrientation.isOrientationPreserving_comap o.toOther _ hsm hbij)
  exact h.diffeomorph_symm

end Manifold3
