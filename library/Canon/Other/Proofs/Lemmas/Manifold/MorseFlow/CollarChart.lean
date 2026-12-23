import Canon.Other.Proofs.Lemmas.Manifold.InjectiveLocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.MiddleSurface
import Mathlib.Topology.Separation.Hausdorff

/-!
# The collar of a middle surface as a chart of the lower part

The collar of a middle surface is a partial diffeomorphism onto an open set of the lower part of
the manifold. When the graphs are closed and disjoint and the collar tends uniformly to the lower
graph in the past, the lower part is the lower graph with the collar, and the part of the collar
above time zero is, with the upper graph, open.

## Main definitions

* `HeegaardFlow.lowPart H`: the lower part, as an open set;
* `HeegaardFlow.MiddleSurface.IsTame m`: the facts about the two graphs used for gluing.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

namespace HeegaardFlow

variable {M : ClosedOrientedManifold 3} (H : HeegaardFlow M)

/-- The lower part, as an open set. -/
def lowPart : TopologicalSpace.Opens M.carrier := ⟨interior H.lowRegion, isOpen_interior⟩

namespace MiddleSurface

variable {H} (m : H.MiddleSurface)

/-- The collar lies in the lower part. -/
theorem collar_mem_lowPart (z : m.surface.carrier × ℝ) : m.collar z ∈ H.lowPart :=
  interior_maximal (t := range m.collar) (s := H.lowRegion)
    (fun x hx h => (m.range_eq ▸ hx : x ∈ (H.lowGraph ∪ H.highGraph)ᶜ) (.inr h))
    m.isLocalDiffeomorph.isOpen_range (mem_range_self z)

/-- The collar, as a map into the lower part. -/
def collarLow (z : m.surface.carrier × ℝ) : H.lowPart := ⟨m.collar z, m.collar_mem_lowPart z⟩

/-- The collar into the lower part is a local diffeomorphism. -/
theorem isLocalDiffeomorph_collarLow :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ m.collarLow := fun z =>
  (H.lowPart.isLocalDiffeomorph_val _).of_comp
    ((m.isLocalDiffeomorph.contMDiff.continuous.subtype_mk _).continuousAt)
    (m.isLocalDiffeomorph z)

/-- The collar into the lower part is injective. -/
theorem injective_collarLow : Function.Injective m.collarLow := fun _ _ h =>
  m.injective (congrArg Subtype.val h)

/-- The points of the collar at positive times, with the upper graph. -/
def upperHalf : Set M.carrier := H.highGraph ∪ m.collar '' (univ ×ˢ Ioi 0)

/-- The graphs are closed and disjoint and the collar tends uniformly to the lower graph in the
past. -/
structure IsTame : Prop where
  isClosed_lowGraph : IsClosed H.lowGraph
  isClosed_highGraph : IsClosed H.highGraph
  disjoint : Disjoint H.lowGraph H.highGraph
  eventually_mem : ∀ U, IsOpen U → H.lowGraph ⊆ U → ∀ᶠ t in atBot, ∀ p, m.collar (p, t) ∈ U

variable {m}

/-- The lower part is the complement of the upper graph. -/
theorem IsTame.coe_lowPart (h : m.IsTame) : (H.lowPart : Set M.carrier) = H.highGraphᶜ :=
  h.isClosed_highGraph.isOpen_compl.interior_eq

/-- No point of the lower part lies on the upper graph. -/
theorem IsTame.notMem_highGraph (h : m.IsTame) (a : H.lowPart) :
    (a : M.carrier) ∉ H.highGraph :=
  (Set.ext_iff.1 h.coe_lowPart a).1 a.2

/-- The upper half is open. -/
theorem IsTame.isOpen_upperHalf (h : m.IsTame) : IsOpen m.upperHalf := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro z (hz | ⟨q, hq, rfl⟩)
  · obtain ⟨U, V, hU, hV, hlU, hzV, hd⟩ := SeparatedNhds.of_isCompact_isCompact
      h.isClosed_lowGraph.isCompact h.isClosed_highGraph.isCompact h.disjoint
    obtain ⟨T, hT⟩ := eventually_atBot.1 (h.eventually_mem U hU hlU)
    set K := m.collar '' (univ ×ˢ Icc T 0)
    have hK : IsClosed K := ((isCompact_univ.prod isCompact_Icc).image
      m.isLocalDiffeomorph.contMDiff.continuous).isClosed
    have hzK : z ∉ K := fun ⟨w, _, e⟩ =>
      (m.range_eq ▸ ⟨w, e⟩ : z ∈ (H.lowGraph ∪ H.highGraph)ᶜ) (.inr hz)
    refine mem_of_superset ((hV.inter hK.isOpen_compl).mem_nhds ⟨hzV hz, hzK⟩) ?_
    rintro x ⟨hxV, hxK⟩
    by_cases hx : x ∈ H.highGraph
    · exact .inl hx
    have hxL : x ∉ H.lowGraph := fun hl => (hd.le_bot ⟨hlU hl, hxV⟩).elim
    obtain ⟨⟨p, t⟩, rfl⟩ : x ∈ range m.collar := by
      rw [m.range_eq]; simp [hx, hxL]
    refine .inr ⟨(p, t), ⟨mem_univ _, ?_⟩, rfl⟩
    by_contra ht
    rw [mem_Ioi, not_lt] at ht
    by_cases htT : t ≤ T
    · exact hd.le_bot ⟨hT t htT p, hxV⟩
    · exact hxK ⟨(p, t), ⟨mem_univ _, by linarith, ht⟩, rfl⟩
  · exact mem_of_superset (((m.isLocalDiffeomorph.isOpenMap) _
      (isOpen_univ.prod isOpen_Ioi)).mem_nhds ⟨q, hq, rfl⟩) subset_union_right

end MiddleSurface

end HeegaardFlow

end Canon
