/-
Maps between open subsets of oriented manifolds.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Maps into open subsets

Smoothness of a map into an open subset, and restrictions of orientation-preserving maps to open
subsets.

## Main results

* `Manifold.contMDiff_opens_iff`: a map into an open subset of a manifold is `C^n` exactly when
  it is so as a map into the manifold.
* `Manifold.Orientation.preserves_restrictOpens_of_eq`: the restriction of an
  orientation-preserving map to open subsets preserves the restricted orientations.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M'']

/-- A map into an open subset of a manifold is `C^n` within a set at a point exactly when it is
so as a map into the manifold. -/
theorem contMDiffWithinAt_opens_iff {U : TopologicalSpace.Opens M'} {f : M → U} {n : WithTop ℕ∞}
    {s : Set M} {x : M} :
    ContMDiffWithinAt I I' n f s x ↔ ContMDiffWithinAt I I' n (fun y => (f y : M')) s x := by
  rw [contMDiffWithinAt_iff_target, contMDiffWithinAt_iff_target (f := fun y => (f y : M'))]
  exact and_congr (Topology.IsInducing.subtypeVal.continuousWithinAt_iff) Iff.rfl

/-- A map into an open subset of a manifold is `C^n` exactly when it is so as a map into the
manifold. -/
theorem contMDiff_opens_iff {U : TopologicalSpace.Opens M'} {f : M → U} {n : WithTop ℕ∞} :
    ContMDiff I I' n f ↔ ContMDiff I I' n (fun y => (f y : M')) :=
  forall_congr' fun _ => contMDiffWithinAt_opens_iff

variable [IsManifold I 1 M] [IsManifold I' 1 M'] [IsManifold I'' 1 M'']

/-- A map between open subsets of two oriented manifolds which is the restriction of a map
preserving orientation at their points preserves the restricted orientations. -/
theorem Orientation.preserves_restrictOpens_of_eq {o : Orientation I M} {o' : Orientation I' M'}
    {U : TopologicalSpace.Opens M} {V : TopologicalSpace.Opens M'} {ψ : U → V} {φ : M → M'}
    (hφ : ContMDiff I I' 1 φ) (hφo : ∀ x : U, o.PreservesAt o' φ x)
    (hψ : ∀ x : U, (ψ x : M') = φ x) :
    (o.restrictOpens U).Preserves (o'.restrictOpens V) ψ := by
  intro x
  have hψs : ContMDiff I I' 1 ψ := by
    rw [contMDiff_opens_iff]
    have : (fun y : U => (ψ y : M')) = φ ∘ Subtype.val := funext hψ
    rw [this]
    exact hφ.comp contMDiff_subtype_val
  have hvalU : MDifferentiableAt I I (Subtype.val : U → M) x :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  refine Orientation.PreservesAt.of_comp_left (g := (Subtype.val : V → M'))
    (o'.restrictOpens_preserves V (ψ x)) ?_
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    (hψs.mdifferentiableAt one_ne_zero)
  have h2 : (Subtype.val : V → M') ∘ ψ = φ ∘ Subtype.val := funext hψ
  rw [h2]
  exact Orientation.PreservesAt.comp (hφo x) (o.restrictOpens_preserves U x)
    (hφ.mdifferentiableAt one_ne_zero) hvalU

end Manifold
