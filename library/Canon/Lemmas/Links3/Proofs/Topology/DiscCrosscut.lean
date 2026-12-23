import Canon.Lemmas.Port.Topology.Plane.DiscArcs
import Canon.Lemmas.Port.Topology.Plane.DiscExtension
import Canon.Port.Crosscut

/-!
# Crosscuts of the disc: three descriptions

The arcs that meet the unit circle exactly at their ends are described in the proofs by norms
(`Port.IsCrosscut` and `Port.IsDiscArc`). They are the official crosscuts of the closed unit disc.
-/

namespace Published3.Links.DiscCrosscut

variable (e : ℝ → ℂ)

/-- The crosscuts described by norms are the official crosscuts of the closed unit disc. -/
theorem isCrosscut_agreement : Port.IsCrosscut e ↔ Port.IsDiscCrosscut e :=
  ⟨fun h => ⟨h.continuousOn, h.injOn, by simpa using h.norm_zero, by simpa using h.norm_one,
    fun t ht => by simpa using h.norm_lt t ht⟩,
  fun h => ⟨h.continuousOn, h.injOn, by simpa using h.left_mem_sphere,
    by simpa using h.right_mem_sphere, fun t ht => by simpa using h.mapsTo_ball ht⟩⟩

/-- The arcs across the closed unit disc are the official crosscuts of it. -/
theorem isDiscArc_agreement : Port.IsDiscArc e ↔ Port.IsDiscCrosscut e :=
  ⟨fun h => ⟨h.continuousOn, h.injOn, by simpa using h.norm_zero, by simpa using h.norm_one,
    h.mapsTo⟩,
  fun h => ⟨h.continuousOn, h.injOn, by simpa using h.left_mem_sphere,
    by simpa using h.right_mem_sphere, h.mapsTo_ball⟩⟩

end Published3.Links.DiscCrosscut
