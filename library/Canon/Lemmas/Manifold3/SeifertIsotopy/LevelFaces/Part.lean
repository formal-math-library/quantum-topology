/-
A graph of arcs in an open and closed part of a surface.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.LevelFaces.Cases

/-!
# A graph of arcs in a part of a surface

A graph of arcs that lies in an open and closed part of a surface is a graph of arcs on that part,
with the same sides and maps to the circle. This makes the count of faces apply to a surface with
components that the graph does not meet.

## Main results

* `Surface.IsArcGraph.restrict_clopen`
* `Manifold3.SeifertIsotopy.IsGraphSide.restrict_clopen`
-/

noncomputable section

open Set Function Topology Filter
open scoped unitInterval

namespace Surface

variable {S : Type} [TopologicalSpace S] {ι : Type*} {K : Set S} {P : Finset S}
  {P₀ : Finset ↥K} {c : ι → C(I, S)} {c₀ : ι → C(I, ↥K)}

/-- The graph in a part is the trace of the graph. -/
theorem mem_graph_restrict_iff (hP : ∀ y : ↥K, y ∈ P₀ ↔ (y : S) ∈ P)
    (hc : ∀ l s, (c₀ l s : S) = c l s) {y : ↥K} : y ∈ graph P₀ c₀ ↔ (y : S) ∈ graph P c := by
  simp only [graph, mem_union, Finset.mem_coe, mem_iUnion, mem_range, Subtype.ext_iff, hc, hP]

/-- A graph of arcs in an open part is a graph of arcs on it. -/
theorem IsArcGraph.restrict_clopen (h : IsArcGraph P c) (hK : IsOpen K)
    (hP : ∀ y : ↥K, y ∈ P₀ ↔ (y : S) ∈ P) (hc : ∀ l s, (c₀ l s : S) = c l s) :
    IsArcGraph P₀ c₀ where
  ends l := ⟨(hP _).2 (by rw [hc]; exact (h.ends l).1), (hP _).2 (by rw [hc]; exact (h.ends l).2)⟩
  interior_notMem l s h0 h1 hm := h.interior_notMem l s h0 h1 (hc l s ▸ (hP _).1 hm)
  interior_injective l l' s s' h0 h1 he := h.interior_injective l l' s s' h0 h1 (by
    rw [← hc, ← hc, he])
  fan x hx := by
    obtain ⟨e₀, k, hfan₀, he₀, hk, hP₀⟩ := h.fan x ((mem_graph_restrict_iff hP hc).1 hx)
    obtain ⟨e, hfan, hee, heK, -, hrad⟩ := hfan₀.exists_subset
      (U := K) (by rw [he₀]; exact hK.mem_nhds x.2)
    let e' : ℂ → ↥K := fun z => ⟨e z, heK (mem_range_self z)⟩
    refine ⟨e', k, ⟨IsOpenEmbedding.of_comp _ hK.isOpenEmbedding_subtypeVal hfan.isOpenEmbedding,
      hfan.two_le, fun z => (mem_graph_restrict_iff hP hc).trans (hfan.mem_iff z)⟩,
      Subtype.ext (hee.trans he₀), fun hxP => hk (mt (hP x).2 hxP), fun z hz => ?_⟩
    obtain ⟨r, hr, hrz⟩ := hrad z
    exact (mul_eq_zero.1 (hP₀ _ (hrz ▸ (hP _).1 hz))).resolve_left
      (Complex.ofReal_ne_zero.2 hr.ne')

end Surface

namespace Manifold3.SeifertIsotopy

open Surface Port

variable {S : Type} [TopologicalSpace S] {M : Type*} [TopologicalSpace M] {n : ℕ} {j : C(S, M)}
  {P : Finset S} {c : ZMod n → C(I, S)} {U : Set M} {Φ : C(SolidTorus, M)} {b : ℤ → C(I, Cover)}
  {sh q t : ℤ} {K : Set S} {P₀ : Finset ↥K} {c₀ : ZMod n → C(I, ↥K)}

/-- A side of the graph is a side of it in the part. -/
theorem IsGraphSide.restrict_clopen (h : IsGraphSide j P c U Φ b sh q t) (hK : IsOpen K)
    (hP : ∀ y : ↥K, y ∈ P₀ ↔ (y : S) ∈ P) (hc : ∀ l s, (c₀ l s : S) = c l s) :
    IsGraphSide (j.comp ⟨Subtype.val, continuous_subtype_val⟩) P₀ c₀ U Φ b sh q t where
  isOpenEmbedding := h.isOpenEmbedding
  image_eq := h.image_eq
  boundary_notMem := h.boundary_notMem
  boundary := h.boundary
  lift l s := by simpa [hc] using h.lift l s
  glue := h.glue
  period := h.period
  fibre_arc l s h0 h1 x hx := h.fibre_arc l s h0 h1 x (by simpa [hc] using hx)
  fibre_vertex v hv x hx := h.fibre_vertex v ((hP v).1 hv) x (by simpa using hx)
  ends_injective := h.ends_injective
  side l s h0 h1 := by
    have hmem : ∀ {T : Set S}, (c l s : S) ∈ closure T →
        c₀ l s ∈ closure (Subtype.val ⁻¹' T : Set ↥K) := fun {T} hT => by
      rw [← hK.isOpenMap_subtype_val.preimage_closure_eq_closure_preimage continuous_subtype_val,
        mem_preimage, hc]
      exact hT
    refine ⟨hmem (h.side l s h0 h1).1, ?_⟩
    have h2 := hmem (h.side l s h0 h1).2
    convert h2 using 2
    ext y
    simp [mem_graph_restrict_iff hP hc]
  near y hy := by
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (h.near y ((mem_graph_restrict_iff hP hc).1 hy))] with z hz hzU
    exact (mem_graph_restrict_iff hP hc).2 (hz hzU)

omit n in
/-- A map to the circle restricts to the part. -/
theorem HasCircleMap.restrict {G : Set S} {G₀ : Set ↥K} (hG : ∀ y : ↥K, y ∈ G₀ ↔ (y : S) ∈ G)
    (h : HasCircleMap j G Φ) :
    HasCircleMap (j.comp ⟨Subtype.val, continuous_subtype_val⟩) G₀ Φ := by
  obtain ⟨g, m, R, hgc, hm, hR, hgx⟩ := h
  exact ⟨g ∘ Subtype.val, m, R,
    hgc.comp continuous_subtype_val.continuousOn fun y hy => mt (hG y).2 hy, hm, hR,
    fun x z hx hz => hgx x z hx hz⟩

end Manifold3.SeifertIsotopy

end
