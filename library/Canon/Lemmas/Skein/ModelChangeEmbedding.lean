/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerEmbedding
import Canon.Manifold.Orientation.ModelChange

/-!
# A change of model is an embedding of marked surfaces

A surface `S` charted over a model space `H` is charted over another model space `H'` by
following its charts with a partial homeomorphism `ψ : H → H'` which is smooth in both directions
(`Manifold.ModelChange`).  The identity map from `S` to the new surface, and the identity map
back, are embeddings of marked surfaces (`Skein.IsMarkedEmbedding`) for the boundaries as marked
sets and the corresponding orientations: so the tangles, and the stated skein modules, of the two
surfaces are carried to each other.

## Main statements

* `Skein.isMarkedEmbedding_modelChange_equiv`: the identity from a surface to the same surface
  charted over another model is an embedding of marked surfaces.
* `Skein.isMarkedEmbedding_modelChange_equiv_symm`: so is the identity in the other direction.
-/

open scoped Manifold ContDiff
open Set Manifold

namespace Skein

universe v w w'

variable {E H : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' H' : Type w'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S : Type v} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {ψ : OpenPartialHomeomorph H H'} {h : ∀ x : S, chartAt H x x ∈ ψ.source}
  [IsManifold I' ∞ (ModelChange ψ S h)]

/-- The identity from a surface to the same surface charted over another model is an embedding
of marked surfaces, for the boundaries: it is a diffeomorphism which preserves the orientations
and carries the boundary onto the boundary. -/
theorem isMarkedEmbedding_modelChange_equiv (hψ : ContMDiffOn I I' ∞ ψ ψ.source)
    (hψ' : ContMDiffOn I' I ∞ ψ.symm ψ.target) (o : Manifold.Orientation I S) :
    IsMarkedEmbedding o
      (ModelChange.orientation (hψ.of_le ENat.LEInfty.out) (hψ'.of_le ENat.LEInfty.out) o)
      (I.boundary S) (I'.boundary (ModelChange ψ S h)) (ModelChange.equiv ψ S h) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hb : I'.boundary (ModelChange ψ S h) = ModelChange.equiv ψ S h '' I.boundary S :=
    ModelChange.boundary_eq hψ hψ' hn S h
  refine ⟨(ModelChange.contMDiff_equiv I I' hψ hψ' S h).1, (ModelChange.equiv ψ S h).injective,
    ModelChange.preserves_equiv _ _ o, fun x hx => ?_, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · rw [hb]
    exact mem_image_of_mem _ hx
  · rw [hb]
    exact mem_image_of_mem _ hx
  · rw [hb] at hxy
    have e1 := (ModelChange.homeomorph ψ S h).image_connectedComponentIn hx
    have e2 := (ModelChange.homeomorph ψ S h).image_connectedComponentIn hy
    have e3 : ModelChange.homeomorph ψ S h '' connectedComponentIn (I.boundary S) x =
        ModelChange.homeomorph ψ S h '' connectedComponentIn (I.boundary S) y :=
      e1.trans (hxy.trans e2.symm)
    exact (ModelChange.homeomorph ψ S h).injective.image_injective e3

/-- The identity from a surface charted over another model back to the surface is an embedding
of marked surfaces, for the boundaries. -/
theorem isMarkedEmbedding_modelChange_equiv_symm (hψ : ContMDiffOn I I' ∞ ψ ψ.source)
    (hψ' : ContMDiffOn I' I ∞ ψ.symm ψ.target) (o : Manifold.Orientation I S) :
    IsMarkedEmbedding
      (ModelChange.orientation (hψ.of_le ENat.LEInfty.out) (hψ'.of_le ENat.LEInfty.out) o) o
      (I'.boundary (ModelChange ψ S h)) (I.boundary S) (ModelChange.equiv ψ S h).symm := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hb : I'.boundary (ModelChange ψ S h) = ModelChange.equiv ψ S h '' I.boundary S :=
    ModelChange.boundary_eq hψ hψ' hn S h
  have hb' : ∀ x : ModelChange ψ S h, x ∈ I'.boundary (ModelChange ψ S h) →
      (ModelChange.equiv ψ S h).symm x ∈ I.boundary S := by
    intro x hx
    rw [hb] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rwa [Equiv.symm_apply_apply]
  refine ⟨(ModelChange.contMDiff_equiv I I' hψ hψ' S h).2,
    (ModelChange.equiv ψ S h).symm.injective, ModelChange.preserves_equiv_symm _ _ o, hb', hb',
    fun x hx y hy hxy => ?_⟩
  have hb2 : (ModelChange.homeomorph ψ S h).symm '' I'.boundary (ModelChange ψ S h) =
      I.boundary S := by
    rw [hb]
    exact (ModelChange.equiv ψ S h).symm_image_image _
  have e1 := (ModelChange.homeomorph ψ S h).symm.image_connectedComponentIn hx
  have e2 := (ModelChange.homeomorph ψ S h).symm.image_connectedComponentIn hy
  rw [hb2] at e1 e2
  have e3 : (ModelChange.homeomorph ψ S h).symm ''
        connectedComponentIn (I'.boundary (ModelChange ψ S h)) x =
      (ModelChange.homeomorph ψ S h).symm ''
        connectedComponentIn (I'.boundary (ModelChange ψ S h)) y :=
    e1.trans (hxy.trans e2.symm)
  exact (ModelChange.homeomorph ψ S h).symm.injective.image_injective e3

end Skein
