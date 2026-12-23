import Canon.Lemmas.MicrolocalSheaf.Geometry.CotangentFamily
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Sets.Opens

/-!
# The movie of a set of covectors

A family of maps of the cotangent bundle of `M`, parametrised by the time, moves a set `B` of
covectors; with the time covariable of the family the moved sets form a set of covectors of the
product of `M` with an open set of times. Its slice at a time is the inclusion of `M`.

## Main definitions

* `MicrolocalSheaf.movie`, `MicrolocalSheaf.movieSlice`.
-/

open CategoryTheory TopologicalSpace Set
open scoped Manifold

noncomputable section

namespace MicrolocalSheaf

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- The movie of a set of covectors of `M` by a family, at the times in `T`: the covectors of
`M × T` that are moved by the family and have the time covariable along the time. -/
def movie (A : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) M → Manifold.CotangentBundle 𝓘(ℝ, E) M)
    (T : Opens ℝ) (B : Set (Manifold.CotangentBundle 𝓘(ℝ, E) M)) :
    Set (Manifold.CotangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) (M × T)) :=
  {Q | ∃ q ∈ B, ∃ t : T, Q.proj = ((A (t, q)).proj, t) ∧ (Q.2 : E × ℝ →L[ℝ] ℝ) =
    (covector (A (t, q))).coprod (timeCovariable A (t, q) • ContinuousLinearMap.id ℝ ℝ)}

/-- The slice of `M × T` at the time `c`. -/
abbrev movieSlice (M : Type u) [TopologicalSpace M] {T : Opens ℝ} (c : T) :
    TopCat.of M ⟶ TopCat.of (M × T) :=
  TopCat.ofHom ⟨fun x => (x, c), by fun_prop⟩

end MicrolocalSheaf
