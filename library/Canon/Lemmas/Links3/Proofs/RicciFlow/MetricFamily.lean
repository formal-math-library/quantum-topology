/-
Smooth families of metrics in coordinates, in the proofs about the Ricci flow and officially.
-/
import Canon.Lemmas.Riemannian.Coordinate.TimeFamily
import Canon.Published3.RicciFlow.CoordinateFlow

/-!
# Smooth families of metrics in coordinates

The proofs ask the bilinear forms of a family of metrics to be symmetric at all positions, those
outside the open set `U` included; the official notion says nothing about the values there.  This is
the only difference, and the values outside `U` can be changed.

## Main results

* `Published3.Links.MetricFamily.isMetricFamilyOn_iff`
* `Published3.Links.MetricFamily.exists_isMetricFamilyOn_iff`
-/

open Set

namespace Published3.Links.MetricFamily

variable {n : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}

/-- **The smooth families of metrics** of the proofs are the official ones whose values outside `U`
are symmetric too. -/
theorem isMetricFamilyOn_iff :
    Riemannian.Coord.IsMetricFamilyOn g I U ↔
      RicciFlow.IsMetricFamilyOn g I U ∧ ∀ t ∈ I, ∀ y ∉ U, ∀ v w, g t y v w = g t y w v := by
  refine ⟨fun h => ⟨⟨h.ordConnected, h.nontrivial, h.isOpen, h.contDiffOn,
    fun t ht y _ => (h.isMetricOn t ht).symm y, fun t ht => (h.isMetricOn t ht).pos⟩,
    fun t ht y _ => (h.isMetricOn t ht).symm y⟩, fun ⟨h, h'⟩ => ⟨h.ordConnected, h.nontrivial,
    fun t ht => ⟨h.isOpen, h.contDiffOn.comp (contDiffOn_const.prodMk contDiffOn_id)
      fun _ hy => ⟨ht, hy⟩, fun y => ?_, h.pos t ht⟩, h.contDiffOn⟩⟩
  by_cases hy : y ∈ U
  exacts [h.symm t ht y hy, h' t ht y hy]

/-- A family is officially a smooth family of metrics on `U` exactly when it agrees on `U` with one
of the proofs. -/
theorem exists_isMetricFamilyOn_iff :
    (∃ g', Riemannian.Coord.IsMetricFamilyOn g' I U ∧ ∀ t ∈ I, EqOn (g' t) (g t) U) ↔
      RicciFlow.IsMetricFamilyOn g I U := by
  classical
  constructor
  · rintro ⟨g', h, hg⟩
    obtain ⟨h, -⟩ := isMetricFamilyOn_iff.1 h
    exact ⟨h.ordConnected, h.nontrivial, h.isOpen,
      h.contDiffOn.congr fun p hp => (hg p.1 hp.1 hp.2).symm,
      fun t ht y hy => hg t ht hy ▸ h.symm t ht y hy,
      fun t ht y hy => hg t ht hy ▸ h.pos t ht y hy⟩
  · intro h
    refine ⟨fun t y => if y ∈ U then g t y else 0, isMetricFamilyOn_iff.2
      ⟨⟨h.ordConnected, h.nontrivial, h.isOpen, h.contDiffOn.congr fun p hp => if_pos hp.2,
        fun t ht y hy => ?_, fun t ht y hy => ?_⟩, fun t _ y hy => ?_⟩, fun t _ y hy => if_pos hy⟩
    · simpa only [if_pos hy] using h.symm t ht y hy
    · simpa only [if_pos hy] using h.pos t ht y hy
    · simp [hy]

end Published3.Links.MetricFamily
