/-
The manifold structure on the source of a local homeomorphism to a model space.
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Canon.Manifold.Orientation

/-!
# Spaces étale over a model space

Let `π : M → H` be a local homeomorphism from a topological space to the model space of a model
with corners `I`.  The local homeomorphisms that `π` restricts to are an atlas of `M`
(`IsLocalHomeomorph.etaleChartedSpace`), all of whose changes of charts are identities.  For
every atlas of this kind (`∀ e ∈ atlas H M, ⇑e = π`):

* `Manifold.isManifold_of_atlas_eq`: `M` is a manifold of every class;
* `Manifold.contMDiff_of_atlas_eq`, `Manifold.mfderiv_of_atlas_eq`: `π` is smooth and its
  differential at every point is the identity of the model vector space;
* `Manifold.contMDiffAt_iff_comp_of_atlas_eq`, `Manifold.mfderiv_comp_of_atlas_eq`: a continuous
  map into `M` is as smooth as its composite with `π`, and has the same differential;
* `Manifold.orientationOfAtlasEq`: the orientation of `M` that is a given orientation of the
  model vector space at every point.
-/

open Set Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

/-- The atlas on the source of a local homeomorphism `π : M → H`: its charts are the local
homeomorphisms from `M` to `H` whose underlying map is `π`. -/
@[instance_reducible]
def IsLocalHomeomorph.etaleChartedSpace {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
    {π : M → H} (hπ : IsLocalHomeomorph π) : ChartedSpace H M where
  atlas := {e | ⇑e = π}
  chartAt x := (hπ x).choose
  mem_chart_source x := (hπ x).choose_spec.1
  chart_mem_atlas x := (hπ x).choose_spec.2.symm

namespace Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {π : M → H}

/-- A space whose charts are all restrictions of one map to the model space is a manifold of
every class: its changes of charts are identities. -/
theorem isManifold_of_atlas_eq (h : ∀ e ∈ atlas H M, ⇑e = π) (I : ModelWithCorners 𝕜 E H)
    (n : WithTop ℕ∞) : IsManifold I n M := by
  have : HasGroupoid M (contDiffGroupoid n I) := ⟨fun {e e'} he he' => by
    refine (contDiffGroupoid n I).mem_of_eqOnSource
      (ofSet_mem_contDiffGroupoid (e.symm ≫ₕ e').open_source) ⟨rfl, fun y hy => ?_⟩
    have hy' : y ∈ e.target := hy.1
    change e' (e.symm y) = y
    rw [h e' he', ← h e he, e.right_inv hy']⟩
  exact IsManifold.mk' I n M

/-- The map to the model space of which all charts are restrictions is of every class. -/
theorem contMDiff_of_atlas_eq (h : ∀ e ∈ atlas H M, ⇑e = π) (n : WithTop ℕ∞) :
    ContMDiff I I n π := fun x => by
  have : IsManifold I n M := isManifold_of_atlas_eq h I n
  have hx := (contMDiffOn_chart (I := I) (n := n) (x := x)).contMDiffAt
    (chart_source_mem_nhds H x)
  rwa [h _ (chart_mem_atlas H x)] at hx

/-- The differential of the map to the model space of which all charts are restrictions is the
identity of the model vector space, at every point. -/
theorem mfderiv_of_atlas_eq [IsManifold I 1 M] (h : ∀ e ∈ atlas H M, ⇑e = π) (x : M) :
    mfderiv I I π x = ContinuousLinearMap.id 𝕜 E := by
  have hx := mfderiv_chartAt_eq_tangentCoordChange (I := I) (x := x) (y := x)
    (mem_chart_source H x)
  rw [h _ (chart_mem_atlas H x)] at hx
  refine ContinuousLinearMap.ext fun v => ?_
  exact (DFunLike.congr_fun hx v).trans
    (tangentCoordChange_self (I := I) (x := x) (z := x) (v := v) (mem_extChartAt_source x))

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N]

/-- A map into a space whose charts are all restrictions of `π`, continuous at a point, is of
class `C^n` at this point if and only if its composite with `π` is. -/
theorem contMDiffAt_iff_comp_of_atlas_eq (h : ∀ e ∈ atlas H M, ⇑e = π) {n : WithTop ℕ∞}
    {f : N → M} {x : N} (hf : ContinuousAt f x) :
    ContMDiffAt J I n f x ↔ ContMDiffAt J I n (π ∘ f) x := by
  have hπ : ContinuousAt π (f x) := by
    have hc := (chartAt H (f x)).continuousAt (mem_chart_source H (f x))
    rwa [h _ (chart_mem_atlas H (f x))] at hc
  have hfun : extChartAt I (f x) ∘ f = extChartAt I ((π ∘ f) x) ∘ (π ∘ f) := by
    funext y
    simp only [Function.comp_apply, extChartAt, OpenPartialHomeomorph.extend_coe,
      h _ (chart_mem_atlas H (f x)), chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id]
  rw [contMDiffAt_iff_target, contMDiffAt_iff_target (f := π ∘ f), hfun]
  exact and_congr ⟨fun _ => hπ.comp hf, fun _ => hf⟩ Iff.rfl

/-- A map into a space whose charts are all restrictions of `π` has the same differential as
its composite with `π`. -/
theorem mfderiv_comp_of_atlas_eq [IsManifold I 1 M] (h : ∀ e ∈ atlas H M, ⇑e = π) {f : N → M}
    {x : N}
    (hf : MDifferentiableAt J I f x) : mfderiv J I (π ∘ f) x = mfderiv J I f x := by
  have hπ : MDifferentiableAt I I π (f x) :=
    ((contMDiff_of_atlas_eq (I := I) h 1) (f x)).mdifferentiableAt one_ne_zero
  rw [mfderiv_comp x hπ hf, mfderiv_of_atlas_eq h]
  exact ContinuousLinearMap.id_comp _

end Manifold

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {π : M → H}
  [IsManifold I 1 M]

/-- The changes of tangent coordinates of a space whose charts are all restrictions of one map
are identities. -/
theorem tangentCoordChange_of_atlas_eq (h : ∀ e ∈ atlas H M, ⇑e = π) {x x₀ : M}
    (hx : x ∈ (chartAt H x₀).source) (v : E) : tangentCoordChange I x x₀ x v = v := by
  have h1 := mfderiv_chartAt_eq_tangentCoordChange (I := I) (x := x) (y := x₀) hx
  rw [h _ (chart_mem_atlas H x₀), mfderiv_of_atlas_eq h] at h1
  exact (DFunLike.congr_fun h1 v).symm

/-- The orientation of a space whose charts are all restrictions of one map to the model space
that is, at every point, a given orientation of the model vector space. -/
def orientationOfAtlasEq (h : ∀ e ∈ atlas H M, ⇑e = π)
    (o : _root_.Orientation ℝ E (Fin (finrank ℝ E))) : Orientation I M where
  toFun _ := o
  locally_const x₀ := by
    filter_upwards [chart_source_mem_nhds H x₀] with x hx
    exact ⟨LinearEquiv.refl ℝ E, fun v => (tangentCoordChange_of_atlas_eq (I := I) h hx v).symm,
      DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ) (M := E) (Fin (finrank ℝ E))) o⟩

end Manifold
