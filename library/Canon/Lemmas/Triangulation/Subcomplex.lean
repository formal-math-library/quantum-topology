/-
The triangulation of the union of the simplices of a subcomplex.
-/
import Canon.Lemmas.Triangulation.GeometricComplex
import Canon.Lemmas.Triangulation.Realization
import Canon.Triangulation.Simplex
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Subcomplexes of a triangulation

The union `R` of the simplices of a subcomplex `L` of a triangulation of a Hausdorff space is
triangulated by `L`: the vertices that occur are renumbered in their order, so the simplices of
`R` are those of `L`, as singular simplices too (`TriangulationB.exists_subTriangulation`).
-/

open Set AbstractSimplicialComplex

noncomputable section

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X)

/-- The extension by zero is the push-forward of a point of the standard simplex. -/
theorem extendZero_eq_map {κ : Type*} [Fintype κ] {m : ℕ} (f : Fin m ↪ κ)
    (y : stdSimplex ℝ (Fin m)) : extendZero f y = ⇑(stdSimplex.map f y) := by
  classical
  funext k
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, extendZero, Finset.sum_filter]

/-- **The triangulation of the union of a subcomplex.** -/
theorem exists_subTriangulation [T2Space X] {L : Set (Finset (Fin T.numVertices))}
    (hL : L ⊆ T.faces) (hdown : ∀ s ∈ L, ∀ t ⊆ s, t.Nonempty → t ∈ L) :
    ∃ (S : TriangulationB ↥(⋃ s ∈ L, T.simplex s)) (i : ∀ d, S.Simplex d → T.Simplex d),
      (∀ d, Function.Injective (i d)) ∧
        (∀ d (t : T.Simplex d), t.1 ∈ L ↔ ∃ s, i d s = t) ∧
          ∀ d (s : S.Simplex d),
            ((ContinuousMap.id X).restrict (⋃ s ∈ L, T.simplex s)).comp s.toSingular =
              (i d s).toSingular := by
  classical
  let V : Finset (Fin T.numVertices) := Finset.univ.filter fun v => {v} ∈ L
  let f : Fin V.card ↪o Fin T.numVertices := V.orderEmbOfFin rfl
  have hfV : ∀ j, {f j} ∈ L := fun j =>
    (Finset.mem_filter.1 (V.orderEmbOfFin_mem rfl j)).2
  have hmap : ∀ t ∈ L, (Finset.univ.filter fun j => f j ∈ t).map f.toEmbedding = t := by
    intro t ht
    ext v
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro hv
      obtain ⟨j, rfl⟩ : v ∈ range f := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ v,
          hdown t ht _ (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)⟩
      exact ⟨j, hv, rfl⟩
  let K : AbstractSimplicialComplex (Fin V.card) :=
    { faces := {s | s.map f.toEmbedding ∈ L}
      isRelLowerSet_faces := fun {s} hs =>
        ⟨Finset.map_nonempty.1 (T.nonempty_of_mem _ (hL hs)), fun t hts ht =>
          hdown _ hs _ (Finset.map_subset_map.2 hts) (Finset.map_nonempty.2 ht)⟩
      singleton_mem := fun j => by
        change ({j} : Finset (Fin V.card)).map f.toEmbedding ∈ L
        rw [Finset.map_singleton]
        exact hfV j }
  have hmem : ∀ y : K.stdRealization, ∃ s ∈ L, extendZero f.toEmbedding y.1 ∈ closedFace s :=
    fun y => by
    obtain ⟨s, hs, hy⟩ := mem_iUnion₂.1 y.2
    exact ⟨_, hs, extendZero_image_closedFace f.toEmbedding s ▸ mem_image_of_mem _ hy⟩
  have hreal : ∀ y : K.stdRealization,
      extendZero f.toEmbedding y.1 ∈ ⋃ s ∈ T.faces, closedFace s := fun y => by
    obtain ⟨s, hs, hy⟩ := hmem y
    exact mem_biUnion (hL hs) hy
  let g : K.stdRealization → ↥(⋃ s ∈ L, T.simplex s) := fun y =>
    ⟨T.toHomeomorph ⟨extendZero f.toEmbedding y.1, hreal y⟩, by
      obtain ⟨s, hs, hy⟩ := hmem y
      exact mem_biUnion hs ⟨_, hy, rfl⟩⟩
  have hgc : Continuous g := (T.toHomeomorph.continuous.comp
    (((continuous_extendZero f.toEmbedding).comp continuous_subtype_val).subtype_mk _)).subtype_mk _
  have hgb : Function.Bijective g := by
    refine ⟨fun y y' h => Subtype.ext <| funext fun j => ?_, fun z => ?_⟩
    · have h' := congrFun (congrArg Subtype.val (T.toHomeomorph.injective (congrArg Subtype.val h)))
        (f.toEmbedding j)
      simpa only [extendZero_apply] using h'
    · obtain ⟨s, hs, w, hw, e⟩ := mem_iUnion₂.1 z.2
      obtain ⟨y, hy, hyw⟩ : w.1 ∈
          extendZero f.toEmbedding '' closedFace (Finset.univ.filter fun j => f j ∈ s) := by
        rw [extendZero_image_closedFace, hmap s hs]
        exact hw
      refine ⟨⟨y, mem_biUnion (show _ ∈ L from (hmap s hs).symm ▸ hs) hy⟩, Subtype.ext ?_⟩
      rw [← e]
      exact congrArg T.toHomeomorph (Subtype.ext hyw)
  let S : TriangulationB ↥(⋃ s ∈ L, T.simplex s) := ofHomeomorph K
    (hgc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hgb))
  let i : ∀ d, S.Simplex d → T.Simplex d := fun d s =>
    ⟨s.1.map f.toEmbedding, hL s.2.1, by rw [Finset.card_map]; exact s.2.2⟩
  refine ⟨S, i, fun d s s' h => Subtype.ext (Finset.map_injective _ (congrArg Subtype.val h)),
    fun d t => ⟨fun ht => ?_, ?_⟩, fun d s => ?_⟩
  · refine ⟨⟨Finset.univ.filter fun j => f j ∈ t.1, ?_, ?_⟩, Subtype.ext (hmap _ ht)⟩
    · exact show _ ∈ L from (hmap _ ht).symm ▸ ht
    · exact ((Finset.card_map f.toEmbedding).symm.trans (congrArg Finset.card (hmap _ ht))).trans
        t.2.2
  · rintro ⟨s, rfl⟩
    exact s.2.1
  · ext x
    have hv : (fun k => f (s.vertex k)) = ⇑(i d s).vertex :=
      Finset.orderEmbOfFin_unique _
        (fun k => Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem _ _ _))
        (f.strictMono.comp s.vertex.strictMono)
    refine congrArg T.toHomeomorph (Subtype.ext ?_)
    change extendZero f.toEmbedding ⇑(stdSimplex.map s.vertex x) = _
    rw [extendZero_eq_map, stdSimplex.map_comp_apply]
    exact congrArg (fun v => ⇑(stdSimplex.map v x)) hv

end TriangulationB
