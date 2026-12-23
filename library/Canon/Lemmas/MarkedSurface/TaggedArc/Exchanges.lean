/-
The exchanges of the tagged arcs of a bordered surface.
-/
import Canon.Lemmas.Cluster.SemifieldSeed.FlipSystemTransfer
import Canon.Lemmas.FareySet.OncePuncturedArcs
import Canon.Lemmas.FareySet.TaggedExchanges
import Canon.Lemmas.MarkedSurface.TaggedArc.TaggedDictionary
import Canon.Topology.Surface.MarkedSurface.Bordered

/-!
# The exchanges of tagged arcs

Read as tagged orbits of pairs of cusps, the tagged arcs of a bordered surface form a system of
exchanges as soon as no puncture is the only marked point. With one marked point the arcs do.

## Main results

* `MarkedSurface.exists_not_smul_eq_of_isPunctureCusp`: a puncture is not the only marked point.
* `MarkedSurface.hasExchanges_taggedArc`: the system of exchanges of tagged arcs.
* `MarkedSurface.hasExchanges_arc`: the arcs of a surface with one marked point.
-/

open scoped Manifold ContDiff
open Set Cluster.FlipSystem

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] [T2Space S] [CompactSpace S] {M : Finset S} {G C E κ : Type*}
  [Group G] [CircularOrder C] [MulAction G C] [TopologicalSpace E]
  [MulAction G E] [SimplyConnectedSpace E] {p : E → {x : S // x ∉ (↑M : Set S)}}
  {cusp : C → Filter E}

/-- Outside closed surfaces with one marked point a puncture is not the only marked point. -/
theorem exists_not_smul_eq_of_isPunctureCusp [ConnectedSpace S]
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] {o : Manifold.Orientation (𝓡∂ 2) S}
    (hS : IsBordered o M) (hM : ¬ ((𝓡∂ 2).boundary S = ∅ ∧ M.card = 1))
    (L : FareySet.IdealTriangulation G p cusp κ) (b : C) (hb : FareySet.IsPunctureCusp G b) :
    ∃ d, ∀ k : G, k • b ≠ d := by
  by_contra hne
  push Not at hne
  have hbM : IsPuncture (𝓡∂ 2) M (L.cuspPoint M.finite_toSet b) :=
    (isPuncture_cuspPoint_iff L b).2 hb
  have hall : ∀ m ∈ M, m = L.cuspPoint M.finite_toSet b := fun m hm => by
    obtain ⟨q, rfl⟩ := exists_markedPoint_eq L hm
    induction q using Quotient.inductionOn with
    | _ c =>
      obtain ⟨k, rfl⟩ := hne c
      exact L.cuspPoint_smul M.finite_toSet k b
  refine hM ⟨Set.eq_empty_of_forall_notMem fun x hx => ?_,
    Finset.card_eq_one.2 ⟨_, Finset.eq_singleton_iff_unique_mem.2 ⟨hbM.1, hall⟩⟩⟩
  obtain ⟨m, hm, hmx⟩ := hS.exists_mem_connectedComponentIn x hx
  have hmb : m ∈ (𝓡∂ 2).boundary S := connectedComponentIn_subset ((𝓡∂ 2).boundary S) x hmx
  exact (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _ |>.1 hbM.2 (hall m hm ▸ hmb)

variable [FareySet.IsFareyAction G C] [DecidableEq κ] {L : FareySet.IdealTriangulation G p cusp κ}

omit [IsManifold (𝓡∂ 2) 1 S] [DecidableEq κ] in
/-- The inner edges of a lifted triangulation are as many as the arcs of an ideal triangulation. -/
theorem nonempty_equiv_innerEdge (hι : L.HasEnoughEdges) {n : ℕ}
    {T : Fin n → Arc (𝓡∂ 2) M} (hinj : Function.Injective T)
    (hT : IsIdealTriangulation (range T)) : Nonempty ({j // L.IsInnerEdge j} ≃ Fin n) := by
  obtain ⟨lab, hlab, hrange⟩ := L.exists_labelling_arcs hι (X := range fun i => arcOrbit L (T i))
    (by
      have h := (isTriangulation_arcOrbit_iff L hι _).2 hT
      rwa [← range_comp] at h)
  exact ⟨(Equiv.ofInjective lab hlab).trans ((Equiv.setCongr hrange).trans
    (Equiv.ofInjective _ ((arcOrbit_injective L).comp hinj)).symm)⟩

/-- **The tagged arcs of a bordered surface form a system of exchanges.** -/
theorem hasExchanges_taggedArc [ConnectedSpace S]
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] {o : Manifold.Orientation (𝓡∂ 2) S}
    (hS : IsBordered o M) (hM : ¬ ((𝓡∂ 2).boundary S = ∅ ∧ M.card = 1))
    (hι : L.HasEnoughEdges) {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M} (hinj : Function.Injective T)
    (hT : IsIdealTriangulation (range T)) :
    HasExchanges (TaggedArc.Compatible (I := 𝓡∂ 2) (M := M)) (Fin n) := by
  obtain ⟨f⟩ := nonempty_equiv_innerEdge hι hinj hT
  exact ((L.hasExchanges_tagged hι (exists_not_smul_eq_of_isPunctureCusp hS hM L)).congr f).comap
    (Equiv.ofBijective _ (taggedOrbit_bijective L hι))
    fun α β => (compatible_taggedOrbit_iff L hι α β).symm

omit [IsManifold (𝓡∂ 2) 1 S] in
/-- **The arcs of a surface with one marked point form a system of exchanges.** -/
theorem hasExchanges_arc (hM : M.card = 1) (hι : L.HasEnoughEdges) {n : ℕ}
    {T : Fin n → Arc (𝓡∂ 2) M} (hinj : Function.Injective T)
    (hT : IsIdealTriangulation (range T)) :
    HasExchanges (Arc.Compatible (I := 𝓡∂ 2) (M := M)) (Fin n) := by
  have := L.subsingleton_cuspOrbit fun a ha b hb => Finset.card_le_one.1 hM.le a ha b hb
  obtain ⟨f⟩ := nonempty_equiv_innerEdge hι hinj hT
  exact (L.hasExchanges_arcs.congr f).comap (Equiv.ofBijective _ (arcOrbit_bijective L))
    fun a b => (compatible_arcOrbit_iff L a b).symm

end MarkedSurface
