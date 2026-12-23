/-
Coloured graphs with a boundary value: recolouring, and the empty graph.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Value.Linear
import Canon.Published3.StringNet.NetGraph

/-!
# Recolouring a vertex of a coloured graph

A coloured graph with another colour at a vertex is a coloured graph, which agrees with the first
one outside every set with the vertex.  The empty graph is the only one in the empty surface.
-/

open CategoryTheory MonoidalCategory Set BordismPresentation BordismPresentation.StringNet

universe s v u

noncomputable section

namespace Published3.NetRecolour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}

/-- Graphs that differ in the colour of one vertex in a set agree outside it. -/
theorem agreeOutside_recolour (G : GraphData C S) (v : Fin G.numVertices)
    (a a' : 𝟙_ C ⟶ lineObj (G.ends v)) {K : Set S} (h : G.vertex v ∈ K ∨ a = a') :
    (StringNets.recolour G v a).AgreeOutside (StringNets.recolour G v a') K := by
  have key : ∀ d d' : 𝟙_ C ⟶ lineObj (G.ends v), G.vertex v ∈ K ∨ d = d' →
      (StringNets.recolour G v d).OccursOutside (StringNets.recolour G v d') K := fun d d' hd => by
    refine ⟨fun e α hα β hβ _ _ => ⟨e, id, rfl, strictMono_id.strictMonoOn _, continuousOn_id,
        fun t ht => ⟨hα.1.trans ht.1, ht.2.trans hβ.2⟩, fun _ _ => rfl⟩,
      fun w hw => ⟨w, rfl, rfl, ?_, fun _ x hx =>
        ⟨x, hx, 1, ⟨one_pos, le_rfl⟩, id, rfl, strictMono_id.strictMonoOn _, continuousOn_id,
          mapsTo_id _, fun _ _ => rfl⟩⟩⟩
    refine (Category.comp_id _).trans ?_
    rcases hd with hd | rfl
    · have hne : w ≠ v := fun he => hw (Set.mem_of_eq_of_mem (congrArg G.vertex he) hd)
      simp [StringNets.recolour, hne]
    · rfl
  exact ⟨key a a' h, key a' a (h.imp_right Eq.symm)⟩

/-- A graph agrees with itself. -/
theorem agreeOutside_self (G : GraphData C S) (K : Set S) : G.AgreeOutside G K := by
  have key : G.OccursOutside G K := ⟨fun e α hα β hβ _ _ => ⟨e, id, rfl,
      strictMono_id.strictMonoOn _, continuousOn_id,
      fun t ht => ⟨hα.1.trans ht.1, ht.2.trans hβ.2⟩, fun _ _ => rfl⟩,
    fun w _ => ⟨w, rfl, rfl, Category.comp_id _, fun _ x hx =>
      ⟨x, hx, 1, ⟨one_pos, le_rfl⟩, id, rfl, strictMono_id.strictMonoOn _, continuousOn_id,
        mapsTo_id _, fun _ _ => rfl⟩⟩⟩
  exact ⟨key, key⟩

variable [TopologicalSpace S] {o : OrientedAtlas S} {U : Set S} {V : BoundaryValue S C}

/-- The coloured graph with the colour `a` at the vertex `v`. -/
abbrev recolour (G : NetGraph o U V) (v : Fin G.numVertices) (a : 𝟙_ C ⟶ lineObj (G.ends v)) :
    NetGraph o U V :=
  { G with toGraphData := StringNets.recolour G.toGraphData v a }

/-- The coloured graph without vertices and edges. -/
def empty (o : OrientedAtlas S) (U : Set S) (hV : V.points = ∅) : NetGraph o U V where
  numVertices := 0
  numEdges := 0
  vertex := Fin.elim0
  edge := Fin.elim0
  source := Fin.elim0
  target := Fin.elim0
  colour := Fin.elim0
  halfEdges := Fin.elim0
  vertexColour v := v.elim0
  vertex_injective v := v.elim0
  continuousOn_edge e := e.elim0
  edge_zero e := e.elim0
  edge_one e := e.elim0
  edge_injOn e := e.elim0
  edge_mem e := e.elim0
  edge_disjoint e := e.elim0
  existsUnique_leg b hb := by simp [hV] at hb
  colour_leg e := e.elim0
  nodup_halfEdges v := v.elim0
  mem_halfEdges v := v.elim0
  star v := v.elim0

/-- Coloured graphs with the same data are equal. -/
theorem ext_data {G G' : NetGraph o U V} (h : G.toGraphData = G'.toGraphData) : G = G' := by
  cases G
  cases G'
  cases h
  rfl

/-- In an empty surface there is no other coloured graph. -/
theorem eq_empty (hV : V.points = ∅) (G : NetGraph o ∅ V) : G = empty o ∅ hV := by
  have hv : ∀ v : Fin G.numVertices, False := fun v => by
    obtain ⟨h, hd, hs, -⟩ := G.star v
    exact (hd.mapsTo (interior_subset hs)).1
  have key : ∀ D : GraphData C S, (∀ v : Fin D.numVertices, False) →
      D = (empty o ∅ hV).toGraphData := by
    rintro ⟨n, m, x, f, a, b, X, l, c⟩ h
    obtain rfl : n = 0 := Nat.eq_zero_of_not_pos fun hn => h ⟨0, hn⟩
    obtain rfl : m = 0 := Nat.eq_zero_of_not_pos fun hm => h (a ⟨0, hm⟩)
    obtain rfl : X = Fin.elim0 := funext fun e => e.elim0
    obtain rfl : l = Fin.elim0 := funext fun v => v.elim0
    rw [empty, GraphData.mk.injEq]
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, HEq.rfl, HEq.rfl, ?_⟩ <;>
      exact heq_of_eq (funext fun i => Fin.elim0 i)
  exact ext_data (key _ hv)

end Published3.NetRecolour
