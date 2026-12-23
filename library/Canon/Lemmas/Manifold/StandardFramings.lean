import Canon.Manifold.TangentFraming
import Canon.Lemmas.Manifold.FlatTorus

/-!
# The coordinate framings of `ℝⁿ` and of the flat torus

The identity trivialisations of the tangent bundles of `ℝⁿ` and of `ℝⁿ / ℤⁿ` are framings.

## Main results

* `Manifold.isTangentFraming_refl_euclidean`
* `Manifold.isTangentFraming_refl_flatTorus`
-/

open scoped Manifold

namespace Manifold

/-- The identity trivialisation of the tangent bundle of `ℝⁿ` is a framing. -/
theorem isTangentFraming_refl_euclidean (n : ℕ) :
    IsTangentFraming (I := 𝓡 n)
      (fun _ : EuclideanSpace ℝ (Fin n) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) := by
  let e := tangentBundleModelSpaceHomeomorph (𝓡 n)
  refine ⟨?_, ?_⟩
  · exact e.isInducing.continuous_iff.2 continuous_id
  · exact e.continuous

/-- The identity trivialisation of the tangent bundle of the flat torus is a framing: the
changes of coordinates are translations. -/
theorem isTangentFraming_refl_flatTorus (d : ℕ) :
    IsTangentFraming (I := 𝓡 d)
      (fun _ : FlatTorus d => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨continuous_iff_continuousAt.2 fun q₀ => ?_,
    (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin d))
      (TangentSpace (𝓡 d) (M := FlatTorus d))).prodMk FlatTorus.continuous_tangentBundle_snd⟩
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuous_fst.continuousAt, continuous_snd.continuousAt.congr ?_⟩
  filter_upwards [(continuous_fst.continuousAt (x := q₀)).preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := 𝓡 d) q₀.1)] with q hq
  have h := FlatTorus.tangentCoordChange_eq_id (x := q.1) (y := q₀.1) (z := q.1)
    (mem_extChartAt_source q.1) hq
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) =>
    L q.2) h).symm

end Manifold
