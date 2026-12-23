/-
Sweeping an arc across a lens that the rest of the diagram crosses in strands.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.Slide.Model
import Canon.Lemmas.MarkedSurface.DiskTangle.Slide.Strands
import Canon.Lemmas.MarkedSurface.DiskTangle.Slide.Plane

/-!
# Sweeping an arc across a lens crossed by strands

If the rest `K₀` of the diagram of a sweep has no crossing inside the lens and every point of it
in the lens lies on an arc of `K₀` from `α` to `β`, the diagrams `K₀ ∪ α` and `K₀ ∪ β` before and
after the sweep are ambient isotopic, when the sweep has room.

## Main results

* `MarkedSurface.IsSweep.ambientIsotopic`: the ambient isotopy.
-/

open Set Topology Metric

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] {M : Set S}

/-- **Sweeping an arc across strands.**  If the rest `K₀` of the diagram of a sweep with room
has no crossing inside the lens and every point of it in the lens, other than the corners, lies
on an arc of `K₀` that crosses the lens from `α` to `β`, then `K₀ ∪ α` and `K₀ ∪ β` are ambient
isotopic.  (The strands are finitely many disjoint arcs; in the parametrisation of the room the
arc `α` is pushed along them to `β` by a homeomorphism of the closed unit disc that fixes the
unit circle, and the Alexander trick makes it an isotopy.) -/
theorem IsSweep.ambientIsotopic {D C B K₀ α β : Set S} {a b : S}
    (h : IsSweep M B K₀ α β a b) (hD : IsRoom M D C B (α ∪ β) {a, b})
    (hc : tangleCrossings M B (α ∪ β) K₀ = ∅)
    (harc : ∀ x ∈ K₀ ∩ B, x ≠ a → x ≠ b → ∃ (σ : Set S) (u v : S), Jordan.IsArc σ u v ∧
      x ∈ σ ∧ σ ⊆ K₀ ∩ B ∧ σ ∩ (α ∪ β) = {u, v} ∧ u ∈ α \ {a, b} ∧ v ∈ β \ {a, b}) :
    AmbientIsotopic M (K₀ ∪ α) (K₀ ∪ β) := by
  obtain ⟨n, σ, u, v, hσ, hσK, hσΓ, hu, hv, hdisj, hKB⟩ := h.exists_strands hc harc
  obtain ⟨K, α', β', a', b', σ', u', v', hK, hKD, hα', hβ', hαβ', hαD, hβD, hαS, hβS, hσ',
    hσ'K, hσ'J, hu', hv', hdisj', hKB', hcu, hcv, hG⟩ :=
    h.exists_plane_model hD hσ hσK hσΓ hu hv hdisj hKB
  obtain ⟨G, hGc, hGi, hGim, hGS, hGK⟩ := exists_homeomorph_slide hK hKD hα' hβ' hαβ' hαD hβD
    hαS hβS σ' u' v' hσ' hσ'K hσ'J hu' hv' hdisj' hKB' hcu hcv
  exact hG G hGc hGi hGim hGS hGK

end MarkedSurface
