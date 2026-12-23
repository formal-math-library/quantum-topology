/-
Maps defined on an open subset of a manifold, read as maps defined near its points.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Orientation-preserving maps on open subsets

A map `e` defined on an open subset `U` of a manifold `M` is often compared with maps defined on
all of `M` that agree with `e` on `U`.  Such a map is smooth at the points of `U` when `e` is, and
it preserves orientation there when `e` does, for the orientation of `U` inherited from `M`.
-/

open scoped Manifold ContDiff Topology

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- A map `f` on a manifold that agrees on the open subset `U` with a map `e : U → M'` which is
`C^k` is itself `C^k` at the points of `U`. -/
theorem contMDiffAt_of_eq_on_opens {U : TopologicalSpace.Opens M} {e : U → M'} {f : M → M'}
    {k : WithTop ℕ∞} (hes : ContMDiff I I' k e) (hfe : ∀ y : U, f y = e y) (y : U) :
    ContMDiffAt I I' k f y := by
  have h1 : ContMDiffAt I I' k (fun z : U => f z) y := by
    have h2 : (fun z : U => f z) = e := funext hfe
    rw [h2]
    exact hes y
  exact (contMDiffAt_subtype_iff (U := U) (f := f) (x := y)).mp h1

variable [IsManifold I 1 M] [IsManifold I' 1 M']

/-- A map `f` on an oriented manifold that agrees on the open subset `U` with a differentiable
map `e : U → M'` preserving orientation, for an orientation of `U` which the inclusion of `U`
preserves, preserves orientation at the points of `U`. -/
theorem Orientation.preservesAt_of_eq_on_opens {U : TopologicalSpace.Opens M}
    {oU : Orientation I U} {o : Orientation I M} {o' : Orientation I' M'} {e : U → M'}
    {f : M → M'} (hU : oU.Preserves o Subtype.val) (he : oU.Preserves o' e)
    (hes : ContMDiff I I' 1 e) (hfe : ∀ y : U, f y = e y) (y : U) :
    o.PreservesAt o' f y := by
  have hfd : MDifferentiableAt I I' f y :=
    (contMDiffAt_of_eq_on_opens hes hfe y).mdifferentiableAt one_ne_zero
  have h1 : oU.PreservesAt o Subtype.val y := hU y
  have h2 : oU.PreservesAt o' (f ∘ Subtype.val) y := by
    have h3 : f ∘ (Subtype.val : U → M) = e := funext hfe
    rw [h3]
    exact he y
  exact Orientation.PreservesAt.of_comp_right (j := (Subtype.val : U → M)) (w := y) h1 h2 hfd
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)

end Manifold
