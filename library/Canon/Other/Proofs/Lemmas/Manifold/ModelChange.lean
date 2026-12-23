import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Reading a manifold in another model

A manifold over one model with a neighbourhood of every point diffeomorphic to an open set of
another model is a manifold over the second model, diffeomorphic to it by the identity. Unlike
`Canon.Remodelled`, which needs one embedding of the models, this applies to a manifold with
corners none of whose points is a corner.

## Main definitions

* `Canon.IsRechart I I' φ`: a partial homeomorphism into the second model smooth in both ways;
* `Canon.Recharted M h`, with its manifold structure and `Canon.Recharted.diffeomorph`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A partial homeomorphism of a manifold into a model which is smooth with smooth inverse. -/
def IsRechart (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H')
    (φ : OpenPartialHomeomorph M H') : Prop :=
  ContMDiffOn I I' ∞ φ φ.source ∧ ContMDiffOn I' I ∞ φ.symm φ.target

/-- A chart followed by a partial diffeomorphism of the models is a rechart. -/
theorem IsRechart.chart_trans [IsManifold I ∞ M] (x : M) {e : OpenPartialHomeomorph H H'}
    (he : ContMDiffOn I I' ∞ e e.source) (he' : ContMDiffOn I' I ∞ e.symm e.target) :
    IsRechart I I' ((chartAt H x).trans e) :=
  ⟨he.comp ((contMDiffOn_chart (x := x)).mono inter_subset_left) fun _ hy ↦ hy.2,
    (contMDiffOn_chart_symm (x := x)).comp (he'.mono inter_subset_left) fun _ hy ↦ hy.2⟩

/-- A rechart pulled back along the inverse of a local diffeomorphism is a rechart. -/
theorem IsRechart.symm_trans {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H'' : Type*} [TopologicalSpace H''] {J : ModelWithCorners ℝ E'' H''} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H'' N] [Nonempty N] {f : N → M}
    (hf : IsLocalDiffeomorph J I ∞ f) (hemb : Topology.IsOpenEmbedding f)
    {φ : OpenPartialHomeomorph N H'} (hφ : IsRechart J I' φ) :
    IsRechart I I' ((hemb.toOpenPartialHomeomorph f).symm.trans φ) := by
  set F := hemb.toOpenPartialHomeomorph f
  have hinv : ContMDiffOn I J ∞ F.symm F.target := fun y hy ↦ by
    obtain ⟨x, rfl⟩ : y ∈ range f := by simpa [F] using hy
    obtain ⟨Φ, hx, hΦ⟩ := hf x
    have hΦy : f x ∈ Φ.target := by rw [hΦ hx]; exact Φ.map_source hx
    refine (((Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hΦy))).congr_of_eventuallyEq
      ?_).contMDiffWithinAt
    filter_upwards [Φ.open_target.mem_nhds hΦy] with z hz
    refine hemb.injective ?_
    have h : f (Φ.symm z) = z := (hΦ (Φ.map_target hz)).trans (Φ.right_inv hz)
    show f (F.symm z) = f (Φ.symm z)
    rw [h]
    exact F.right_inv (show z ∈ F.target by simpa [F] using ⟨_, h⟩)
  exact ⟨hφ.1.comp (hinv.mono fun _ hy ↦ hy.1) fun _ hy ↦ hy.2,
    hf.contMDiff.comp_contMDiffOn (hφ.2.mono fun _ hy ↦ hy.1)⟩

/-- The points of a manifold, read in a second model through recharts about every point. -/
@[nolint unusedArguments]
def Recharted (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    (_h : ∀ x : M, ∃ φ : OpenPartialHomeomorph M H', x ∈ φ.source ∧ IsRechart I I' φ) : Type _ :=
  M

namespace Recharted

variable {h : ∀ x : M, ∃ φ : OpenPartialHomeomorph M H', x ∈ φ.source ∧ IsRechart I I' φ}

instance : TopologicalSpace (Recharted M h) := ‹TopologicalSpace M›

instance [CompactSpace M] : CompactSpace (Recharted M h) := ‹CompactSpace M›

instance [T2Space M] : T2Space (Recharted M h) := ‹T2Space M›

/-- All recharts are the charts. -/
instance chartedSpace : ChartedSpace H' (Recharted M h) where
  atlas := {φ : OpenPartialHomeomorph M H' | IsRechart I I' φ}
  chartAt x := (h x).choose
  mem_chart_source x := (h x).choose_spec.1
  chart_mem_atlas x := (h x).choose_spec.2

/-- The recharts make a manifold. -/
instance isManifold : IsManifold I' ∞ (Recharted M h) := by
  refine isManifold_of_contDiffOn I' ∞ (Recharted M h) ?_
  rintro φ φ' (hφ : IsRechart I I' (M := M) φ) (hφ' : IsRechart I I' (M := M) φ')
  have key : ContMDiffOn I' I' ∞ (φ' ∘ φ.symm) (φ.symm ≫ₕ φ').source :=
    hφ'.1.comp (hφ.2.mono fun _ hy ↦ hy.1) fun _ hy ↦ hy.2
  refine ((contMDiffOn_iff.1 key).2 (I'.symm 0) (I'.symm 0)).congr_mono (fun p _ ↦ ?_) ?_
  · simp [extChartAt, chartAt_self_eq]
  · intro p hp
    simp [extChartAt, chartAt_self_eq] at hp ⊢
    exact ⟨hp.2, hp.1⟩

/-- The identity is a diffeomorphism onto the recharted manifold. -/
def diffeomorph : M ≃ₘ^∞⟮I, I'⟯ Recharted M h where
  toEquiv := Equiv.refl M
  contMDiff_toFun x := by
    let φ : OpenPartialHomeomorph (Recharted M h) H' := chartAt H' (show Recharted M h from x)
    have hφ : IsRechart I I' (M := M) φ := (h x).choose_spec.2
    refine (((contMDiffOn_chart_symm (I := I') (n := ∞) (x := (show Recharted M h from x))).comp
      hφ.1 fun y hy ↦ φ.map_source hy).congr fun y hy ↦ ?_).contMDiffAt
        (φ.open_source.mem_nhds (h x).choose_spec.1)
    exact (φ.left_inv hy).symm
  contMDiff_invFun x := by
    let φ : OpenPartialHomeomorph (Recharted M h) H' := chartAt H' x
    have hφ : IsRechart I I' (M := M) φ := (h x).choose_spec.2
    refine ((hφ.2.comp (contMDiffOn_chart (I := I') (n := ∞) (x := x)) fun y hy ↦
      φ.map_source hy).congr fun y hy ↦ ?_).contMDiffAt
        (φ.open_source.mem_nhds (mem_chart_source H' x))
    exact (φ.left_inv hy).symm

end Recharted

end Canon

end
