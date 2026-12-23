/-
Links of vertices in square complexes with vertical and horizontal edges.
-/
import Canon.Published3.Topology.SquareComplex

/-!
# Links in VH-complexes

In a VH-complex every corner of a square joins an end of a vertical edge to an end of a horizontal
one.  So the links of the vertices are bipartite, and the complex is nonpositively curved as soon as
no two corners join the same ends.
-/

namespace Published3.SquareComplex

variable {P E Q : Type*} {X : SquareComplex P E Q} {vertical : E → Prop}

/-- In a VH-complex the sides of every square are in turn vertical and horizontal. -/
theorem isVH_iff : X.IsVH vertical ↔
    ∀ q i, vertical (X.side q i).1 ↔ ¬ vertical (X.side q (i + 1)).1 := by
  refine ⟨fun h q i => h (q, i) ((X.side q i).1, !(X.side q i).2) _ rfl, fun h c a b hc => ?_⟩
  have hc' : s(a, b) = s(((X.side c.1 c.2).1, !(X.side c.1 c.2).2), X.side c.1 (c.2 + 1)) := hc
  have := h c.1 c.2
  rcases Sym2.eq_iff.1 hc' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact this
  · simp only [this, not_not]

/-- A VH-complex is nonpositively curved exactly when every corner is determined by the two ends of
edges that it joins. -/
theorem IsVH.isNonpositivelyCurved_iff (h : X.IsVH vertical) : X.IsNonpositivelyCurved ↔
    ∀ c c' a b, X.link.IsLink c a b → X.link.IsLink c' a b → c = c' := by
  refine ⟨fun hX => hX.1, fun hX => ⟨hX, fun c c' c'' x y z h1 h2 h3 => ?_⟩⟩
  have e1 := h _ _ _ h1
  have e2 := h _ _ _ h2
  have e3 := h _ _ _ h3
  tauto

end Published3.SquareComplex
