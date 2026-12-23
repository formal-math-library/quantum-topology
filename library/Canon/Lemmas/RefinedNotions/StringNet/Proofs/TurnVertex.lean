import Canon.Lemmas.RefinedNotions.StringNet.JoinEdges
import Canon.Lemmas.RefinedNotions.StringNet.Proofs.TurnedLegs

/-!
# The vertices where legs turn

The legs of a graph that run into a surface across its boundary circles are turned at vertices from
which one edge runs out of the surface and one runs on into the graph.

## Main results

* `RefinedNotions.StringNet.IsInward.exists_turn`: these vertices and their edges.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Links5.StringNet FurtherNotions.StringNetUnion Published5.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A vertex of a drawing after numbering. -/
theorem numbered_vertex {S : Type s} {V E : Type} [Fintype V] [Fintype E] (D : Drawing C S V E)
    (w : V) : ∃ q, D.toData.vertex q = D.vertex w ∧
      D.toData.halfEdges q = (D.halfEdges w).map (fun a => (Fintype.equivFin E a.1, a.2)) ∧
        HEq (D.toData.vertexColour q) (D.vertexColour w) := by
  obtain ⟨i, rfl⟩ := (Fintype.equivFin V).symm.surjective w
  exact ⟨i, rfl, rfl, comp_eqToHom_heq _ _⟩

variable [Preadditive C] [PivotalCategoryB C]

/-- The vertices where vertical strands turn. -/
theorem exists_turn_turnStrands {V : CircleValue C} {p : ℝ × C} (hp : p ∈ V.points) : ∃ q e d,
    (turnStrands V).vertex q = proj ⟨p.1, 1 / 4⟩ ∧
      (turnStrands V).halfEdges q = [(e, true), (d, true)] ∧
        HEq ((turnStrands V).vertexColour q) (turnOn (p.2, false)) ∧
          (turnStrands V).colour e = (p.2ᘁ : C) ∧ (turnStrands V).colour d = p.2 ∧
            (turnStrands V).edge e = (fun t => proj ⟨p.1, 1 / 4 + t * (1 / 4)⟩) ∧
              (turnStrands V).edge d = fun t => proj ⟨p.1, 1 / 4 + t * (-5 / 4)⟩ := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  obtain ⟨q, h₁, h₂, h₃⟩ := numbered_vertex (nodeDrawing true V.points (-1) (1 / 4) (1 / 2))
    (.inl ⟨i, hi⟩)
  have h (s : Bool) := numbered_edge (nodeDrawing true V.points (-1) (1 / 4) (1 / 2)) (⟨i, hi⟩, s)
  refine ⟨q, _, _, h₁, h₂, h₃, (h true).1, (h false).1, (h true).2.trans (funext fun t => ?_),
    (h false).2.trans (funext fun t => ?_)⟩
  · rw [nodeDrawing_edge_apply]
    norm_num
  · rw [nodeDrawing_edge_apply]
    norm_num

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {A : Type} [Fintype A]
  {c : Collars σ A} {W : A → CircleValue C} {a : A} {p : ℝ × C}

/-- The vertices where the strands on the collars turn. -/
theorem exists_turn_turnPieces (hp : p ∈ (W a).points) : ∃ q e d,
    (turnPieces c W).vertex q = c.map a (proj ⟨p.1, 1 / 4⟩) ∧
      (turnPieces c W).halfEdges q = [(e, true), (d, true)] ∧
        HEq ((turnPieces c W).vertexColour q) (turnOn (p.2, false)) ∧
          (turnPieces c W).colour e = (p.2ᘁ : C) ∧ (turnPieces c W).colour d = p.2 ∧
            (turnPieces c W).edge e = (fun t => c.map a (proj ⟨p.1, 1 / 4 + t * (1 / 4)⟩)) ∧
              (turnPieces c W).edge d = fun t => c.map a (proj ⟨p.1, 1 / 4 + t * (-5 / 4)⟩) := by
  obtain ⟨q, e, d, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := exists_turn_turnStrands hp
  let G : ∀ a, ColouredGraph C σ (range (c.map a)) := fun a =>
    imageGraph (c.isSurfaceEmbedding a) (fun y _ => mem_range_self y) (turnStrands (W a))
  obtain ⟨q', k₁, k₂, k₃⟩ := numbered_vertex (familyDrawing fun a => (G a).toGraphData) ⟨a, q⟩
  have k (e : Fin (turnStrands (W a)).numEdges) :=
    numbered_edge (familyDrawing fun a => (G a).toGraphData) ⟨a, e⟩
  refine ⟨q', _, _, k₁.trans (congrArg (c.map a) h₁), k₂.trans ?_,
    k₃.trans ((comp_eqToHom_heq _ _).trans h₃), (k e).1.trans h₄, (k d).1.trans h₅,
      (k e).2.trans (congrArg (c.map a ∘ ·) h₆), (k d).2.trans (congrArg (c.map a ∘ ·) h₇)⟩
  exact congrArg (fun l : List (Fin (turnStrands (W a)).numEdges × Bool) =>
    (l.map fun x => ((⟨a, x.1⟩ : Σ a, Fin (G a).numEdges), x.2)).map _) h₂

/-- The heights of the vertices of the strands on the collars. -/
theorem height_vertex_turnPieces {y : Cylinder}
    (hv : c.map a y ∈ range (turnPieces c W).vertex) : y.2 = -1 ∨ y.2 = 1 / 4 ∨ y.2 = 1 / 2 := by
  obtain ⟨v, hv⟩ := (turnPieces_near a y).mem_range hv
  exact height_vertex_turnStrands ⟨v, (c.isSurfaceEmbedding a).injective hv⟩

namespace IsInward

variable {Δ : ColouredGraph C σ (univ : Set S)} (hΔ : IsInward c W Δ)

/-- **The vertices where the legs turn.** The edge `e` runs on into the graph, where it contains the
leg `e₂`, and the edge `d` runs out of the surface. -/
theorem exists_turn (hp : p ∈ (W a).points) {e₂ : Fin Δ.numEdges}
    (h₂ : Δ.edge e₂ 0 = c.map a (proj ⟨p.1, -1⟩)) : ∃ q d,
    hΔ.turned.vertex q = c.map a (proj ⟨p.1, 1 / 4⟩) ∧
      hΔ.turned.halfEdges q = [(joinEdge hΔ.meetAtLegs false e₂, true), (d, true)] ∧
        HEq (hΔ.turned.vertexColour q) (turnOn (p.2, false)) ∧
          hΔ.turned.colour (joinEdge hΔ.meetAtLegs false e₂) = (p.2ᘁ : C) ∧
            hΔ.turned.colour d = p.2 ∧
              hΔ.turned.edge (joinEdge hΔ.meetAtLegs false e₂) = joinPath
                (fun t => c.map a (proj ⟨p.1, 1 / 4 + t * (1 / 4)⟩))
                (c.shift squeezeUp ∘ Δ.edge e₂) ∧
                hΔ.turned.edge d = fun t => c.map a (proj ⟨p.1, 1 / 4 + t * (-5 / 4)⟩) := by
  obtain ⟨q, e, d, h₁, k₂, h₃, h₄, h₅, h₆, h₇⟩ := exists_turn_turnPieces (c := c) hp
  have hm := hΔ.meetAtLegs
  have he : (turnPieces c W).edge e 1 = (pushed c Δ).edge e₂ 0 := by
    refine (congrFun h₆ 1).trans (Eq.trans (congrArg (c.map a) ?_) ((c.shift_map squeezeUp a
      (proj ⟨p.1, -1⟩)).symm.trans (congrArg (c.shift squeezeUp) h₂.symm)))
    refine Prod.ext rfl ?_
    change 1 / 4 + 1 * (1 / 4) = max (-1 : ℝ) ((-1 + 3) / 4)
    norm_num
  obtain ⟨q', k₁, k₃, k₄⟩ := exists_vertex_join hm true (v := q) fun h => by
    rw [show (twoGraphs (turnPieces c W) (pushed c Δ) true).vertex q = _ from h₁] at h
    exact absurd (hΔ.height_of_mem_pushed h).1 (show ¬(1 / 2 : ℝ) ≤ 1 / 4 by norm_num)
  rw [← joinEdge_eq hm he]
  refine ⟨q', joinEdge hm true d, k₁.trans h₁, k₃.trans (congrArg (List.map _) k₂), k₄.trans h₃,
    (colour_joinEdge hm true e).trans h₄, (colour_joinEdge hm true d).trans h₅,
    (edge_joinEdge hm he).trans (congrArg (joinPath · _) h₆),
    (edge_joinEdge_of_forall hm true fun i hi => ?_).trans h₇⟩
  have h := edge_mem_support (pushed c Δ).toGraphData i.1.2 ⟨le_rfl, zero_le_one⟩
  rw [← i.2, show i.1.1 = d from hi, h₇] at h
  exact absurd (hΔ.height_of_mem_pushed h).1 (show ¬(1 / 2 : ℝ) ≤ 1 / 4 + 1 * (-5 / 4) by norm_num)

end IsInward

end RefinedNotions.StringNet
