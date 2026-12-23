/-
The centre of an exceptional tube.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.Invariants

/-!
# The centre of an exceptional tube

The fibre at the centre of a tube of multiplicity at least two is not regular, and two tubes with
one core have one multiplicity.

## Main results

* `Manifold3.SeifertFibration.FibredTube.not_mem_regularPart`
* `Manifold3.SeifertFibration.FibredTube.α_eq_of_fibreMk_eq`
-/

open Set Filter Topology
open scoped Manifold

namespace Manifold3.SeifertFibration

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {S : SeifertFibration M}

/-- The centre of an exceptional tube is not regular. -/
theorem FibredTube.not_mem_regularPart (V : S.FibredTube) (hV : 2 ≤ V.α) :
    S.fibreMk V.centre ∉ S.regularPart := by
  intro hb
  obtain ⟨φ, j, h, hj0, -⟩ := S.exists_isRegularDisc hb (univ_mem (f := 𝓝 _))
  obtain ⟨k, hk, hk0⟩ := V.exists_isTubeChart
  have h' : S.IsTubeChart 0 1 φ j :=
    ⟨h.isTube, h.isOpenEmbedding, fun a => by simp [tubeProj, h.fibreMk_eq]⟩
  have := hk.multiplicity_eq h' (hk0.trans hj0.symm)
  omega

/-- Tubes about one fibre have one multiplicity. -/
theorem FibredTube.α_eq_of_fibreMk_eq (V W : S.FibredTube)
    (h : S.fibreMk V.centre = S.fibreMk W.centre) : V.α = W.α := by
  obtain ⟨j, hj, hj0⟩ := V.exists_isTubeChart
  obtain ⟨k, hk, hk0⟩ := W.exists_isTubeChart
  exact hj.multiplicity_eq hk (hj0.trans (h.trans hk0.symm))

end Manifold3.SeifertFibration
