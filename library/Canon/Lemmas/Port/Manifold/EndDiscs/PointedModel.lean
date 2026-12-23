import Canon.Lemmas.Port.Manifold.DiffeomorphOrientation
import Canon.Lemmas.Port.Manifold.EndDiscs.Capping
import Canon.Lemmas.Port.Manifold.EndDiscs.Circle
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Canon.Lemmas.Port.Topology.RadialExtension
import Canon.Lemmas.Port.Manifold.EndDiscs.Attach
import Canon.Lemmas.Port.Manifold.Surface.Twists.Germs
import Canon.Lemmas.Port.TQFT.StandardSurface.Classification
import Canon.Lemmas.Port.Notions.Manifold.Surface

/-!
# Surfaces of finite type as the standard surface without chosen points

A smooth oriented surface of genus `g` with `p` punctures has an open part which is diffeomorphic,
with its orientation, to the standard surface of genus `g` without any `p` chosen points, and
each compact set of which is fixed by a map of the surface into it.

## Main definitions

* `IsSurfaceOfType.chartedSpace`: plane charts of a surface without boundary circles.

## Main results

* `exists_pointedModel`.
-/

noncomputable section

open Set Metric Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Port

open HandlebodyProfile

/-- A compact smooth oriented surface homeomorphic to a surface of genus `g` is diffeomorphic,
with its orientation, to the standard one. -/
theorem exists_bijective_standardSurface {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    (o : ManifoldOrientation (𝓡 2) M) {g : ℕ} {S : Type} [TopologicalSpace S]
    (hS : IsSurfaceOfType g 0 S) (Θ : M ≃ₜ S) :
    ∃ e : M → Surface g, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ e ∧ Bijective e ∧
      IsOrientationPreserving o (StandardCollar.orientation g) e := by
  have hlift : HasSmoothLifts (𝓡 2) ∞ Θ := Θ.injective.hasSmoothLifts'
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S :=
    Θ.isLocalHomeomorph.chartedSpace Θ.surjective
  have : IsManifold (𝓡 2) ∞ S := hlift.isManifold Θ.isLocalHomeomorph Θ.surjective
  have : T2Space S := Θ.symm.isEmbedding.t2Space
  have : CompactSpace S := Θ.compactSpace
  have hΘ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ Θ :=
    hlift.isLocalDiffeomorph Θ.isLocalHomeomorph Θ.surjective
  let D : M ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S := hΘ.diffeomorphOfBijective Θ.bijective
  have hb : ∀ x, Bijective (differential (𝓡 2) (𝓡 2) D.symm x) := fun x =>
    bijective_differential (D.symm.isLocalDiffeomorph x) (by simp)
  let W : ClosedOrientedManifold 2 :=
    { carrier := S, orientation := o.comap D.symm (D.symm.contMDiff.of_le (by simp)) hb }
  obtain ⟨e, he⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType W (g := g) hS
  refine ⟨e ∘ D, (D.trans e).isLocalDiffeomorph, (D.trans e).bijective, ?_⟩
  refine he.comp ?_ (e.mdifferentiable (by simp)) (D.mdifferentiable (by simp))
  exact (ManifoldOrientation.isOrientationPreserving_comap o D.symm
    (D.symm.contMDiff.of_le (by simp)) hb).symm_diffeomorph

end Port

end
