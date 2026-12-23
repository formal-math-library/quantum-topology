import Canon.Lemmas.Port.Manifold.LocalDegree
import Canon.Lemmas.Port.Manifold.Punctured.Connected
import Canon.Lemmas.Port.Manifold.TopologicalOrientability
import Canon.Lemmas.Port.Notions.Manifold.TopologicalOrientation

/-!
# An orientation extends over a point

In dimension at least two a punctured ball is connected, so oriented charts off an interior point
read a chart around that point with one local class. Correcting the chart by a change of that
class gives an oriented atlas of the whole manifold.
-/

noncomputable section

open Set Metric Topology Filter Module

namespace Port

variable {n : ℕ}

/-- The inverse of a change of coordinates that preserves orientation preserves orientation. -/
theorem isOrientationPreservingAt_symm
    (g : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ g.source) (h : IsOrientationPreservingAt g p) :
    IsOrientationPreservingAt g.symm (g p) := by
  obtain ⟨K, hK⟩ := exists_hasLocalClass g.continuousOn_symm g.symm.injOn
    (g.open_target.mem_nhds (g.map_source hp))
  have hcomp := HasLocalClass.comp hK h (g.continuousAt hp)
    (OpenPartialHomeomorph.eventually_continuousAt g.symm (g.map_source hp)) (by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (g.open_target.mem_nhds (g.map_source hp)),
        self_mem_nhdsWithin] with y hy hne h
      exact hne (g.symm.injOn hy (g.map_source hp) h))
  rw [sphereClassComp_sphereToPunctured] at hcomp
  exact hK.of_homotopic (HasLocalClass.homotopic
    (hcomp.congr ((g.open_source.eventually_mem hp).mono fun y hy => g.left_inv hy))
    (isOrientationPreservingAt_id p))

end Port

end
