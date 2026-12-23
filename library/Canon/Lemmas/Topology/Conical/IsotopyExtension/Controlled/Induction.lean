/-
Controlled extensions by induction on the rank of the links.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Controlled.Cone
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Controlled.Union
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Euclidean.Chart
import Canon.Lemmas.Topology.Conical.IsotopyExtension.RankBelow

/-!
# Controlled extensions, one rank up

Over the points with links of rank less than `n + 1` extensions are controlled if they are so
over those with links of rank less than `n` and short extension holds along the charts with
links of rank `n`.

## Main results

* `Topology.controlledExtensionIn_rankBelow_zero`: the start of the induction.
* `Topology.controlledExtensionIn_rankBelow_succ`: the step.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace Topology

variable {Y : ConicallySmoothStratifiedSpace}

theorem controlledExtensionIn_rankBelow_zero : ControlledExtensionIn Y (Y.rankBelow 0) :=
  controlledExtensionIn_of_local fun y hy =>
    absurd (Y.rankBelow_zero ▸ hy) (notMem_empty y)

/-- **Controlled extensions, one rank up.** -/
theorem controlledExtensionIn_rankBelow_succ {n : ℕ∞} (htop : n ≠ ⊤)
    (hn : ControlledExtensionIn Y (Y.rankBelow n))
    (hT : ∀ (φ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace) (hφ : φ ∈ Y.charts),
      φ.str.1 = n → (φ.euclideanFactor hφ).ShortExtension) :
    ControlledExtensionIn Y (Y.rankBelow (n + 1)) := by
  have := Y.weaklyLocallyCompactSpace
  refine controlledExtensionIn_of_local fun y ⟨φ, hφ, hφn, hy⟩ => ?_
  have hopen := (Y.str.isOpenEmbedding_map hφ).isOpen_range
  rcases ((ENat.lt_add_one_iff htop).1 hφn).lt_or_eq with hlt | heq
  · exact ⟨range φ.map, hopen.mem_nhds hy, fun C₀ O₀ hC hO hCO hOc hsub =>
      hn C₀ O₀ hC hO hCO hOc
        (hsub.trans (ConicallySmoothStratifiedSpace.range_map_subset_rankBelow hφ hlt))⟩
  · refine ⟨range φ.map, hopen.mem_nhds hy,
      (hT φ hφ heq).controlledExtensionIn (BasicChart.injOn_coord_bottom hφ) ?_⟩
    intro C₀ O₀ hC hO hCO hOc hsub
    refine hn C₀ O₀ hC hO hCO hOc fun z hz => ?_
    obtain ⟨⟨x, rfl⟩, hx⟩ := hsub hz
    rw [mem_preimage, BasicChart.height_map hφ, mem_Ioi, NNReal.coe_pos] at hx
    exact heq ▸ ConicallySmoothStratifiedSpace.map_mem_rankBelow hφ
      fun h => hx.ne' (OpenCone.radius_eq_zero_iff.2 h)

end Topology
