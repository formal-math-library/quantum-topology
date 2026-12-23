/-
What is used of the gluing maps of stable graphs cut at an edge.
-/
import Canon.Lemmas.StableMappingClass.Recon.GraphGlue.PairClass
import Canon.Lemmas.StableMappingClass.Recon.GraphGlue.Vertex
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Basic
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Even

/-!
# Gluing along a graph cut at an edge

The vertices of a graph cut at an edge are those of its parts, so the space of the graph maps to
the spaces of the parts.  A pulled back product of even classes of the parts pushes forward to the
push-forward, along the gluing at the edge, of the product of their push-forwards.

## Main definitions

* `StableMappingClass.Recon.GraphGlueFacts M`: the facts.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

open Cut

/-- **The calculus of gluing along a cut graph.** -/
structure GraphGlueFacts (M : ModuliIntersectionData.{1}) : Prop where
  /-- Push-forwards along the gluing maps of graphs exist. -/
  exists_isPushforward : ∀ g n (Γ : StableGraph g n)
    (α : ComplexCohomology (∀ w, M.space (Γ.genus w) (Γ.valence w))),
    ∃ β, IsPushforward (M.glueGraph Γ) (M.productIntegral Γ.genus Γ.valence) (M.integral g n) α β
  /-- A graph cut at a separating edge. -/
  sep : ∀ g n (Γ : StableGraph g n) (e : Fin Γ.numEdges) (s : Split g n)
    (L : StableGraph s.genusFst (s.legs.card + 1)) (R : StableGraph s.genusSnd (s.legsᶜ.card + 1))
    (d : SepCut Γ e s L R),
    ∃ cut : C((∀ w, M.space (Γ.genus w) (Γ.valence w)),
        (∀ w, M.space (L.genus w) (L.valence w)) × (∀ w, M.space (R.genus w) (R.valence w))),
      (∀ x v, (cut x).1 v = Part.vertexMap M d.isFull_fst v (x (d.fst.vertex v))) ∧
      (∀ x v, (cut x).2 v = Part.vertexMap M d.isFull_snd v (x (d.snd.vertex v))) ∧
      ∀ aL aR bL bR, IsEvenClass aL → IsEvenClass aR →
        IsPushforward (M.glueGraph L) (M.productIntegral L.genus L.valence)
          (M.integral s.genusFst (s.legs.card + 1)) aL bL →
        IsPushforward (M.glueGraph R) (M.productIntegral R.genus R.valence)
          (M.integral s.genusSnd (s.legsᶜ.card + 1)) aR bR →
        IsPushforward (M.glueGraph Γ) (M.productIntegral Γ.genus Γ.valence) (M.integral g n)
          (ComplexCohomology.pullback cut (pairClass aL aR)) (splitPush M s (pairClass bL bR))
  /-- A graph cut at a non-separating edge. -/
  loop : ∀ g n (Γ : StableGraph g n) (e : Fin Γ.numEdges)
    (x : {g' : Fin g // (g' : ℕ) + 1 = g}) (L : StableGraph (x.1 : ℕ) (n + 2))
    (d : LoopCut Γ e x L),
    ∃ cut : C((∀ w, M.space (Γ.genus w) (Γ.valence w)), (∀ w, M.space (L.genus w) (L.valence w))),
      (∀ y v, cut y v = Part.vertexMap M d.isFull v (y (d.part.vertex v))) ∧
      ∀ a b, IsEvenClass a →
        IsPushforward (M.glueGraph L) (M.productIntegral L.genus L.valence)
          (M.integral (x.1 : ℕ) (n + 2)) a b →
        IsPushforward (M.glueGraph Γ) (M.productIntegral Γ.genus Γ.valence) (M.integral g n)
          (ComplexCohomology.pullback cut a) (loopPush M x.2 b)

end StableMappingClass.Recon
