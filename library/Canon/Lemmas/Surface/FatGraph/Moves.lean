/-
The notions by which representatives of a mapping class are improved.
-/
import Canon.Lemmas.Surface.FatGraph.Represents

/-!
# Realised maps and special subgraphs

* `Surface.FatGraph.FatMap.IsRealised`: a fat map induced by a homeomorphism of the thickenings.
* `Surface.FatGraph.IsContractible`: a subgraph which is a forest with at most one marked vertex
  in each tree.
* `Surface.FatGraph.IsPeripheralCircle`: a circle which is a whole boundary cycle.
* `Surface.FatGraph.IsCollapsible`: a subgraph of such trees and circles with trees on them.
* `Surface.FatGraph.FatMap.IsInvariant`: a subgraph carried into itself.
* `Surface.FatGraph.FatMap.totalLength`, `Surface.FatGraph.FatMap.IsSmaller`: the order in which
  representatives are minimised.
-/

noncomputable section

namespace Surface

namespace FatGraph

variable {G H : FatGraph}

/-- The fat map is induced, up to homotopy, by a homeomorphism of the thickened blown up
graphs. -/
def FatMap.IsRealised (p : FatMap G H) : Prop :=
  ∃ (Φ : G.blowUp.Thickening ≃ₜ H.blowUp.Thickening) (pb : WalkMap G.blowUp H.blowUp)
    (F : C(G.blowUp.Space, H.blowUp.Space)),
    pb.word = p.blowUpWord ∧ pb.base = p.blowUpBase ∧ pb.IsSpaceMap F ∧
    ((H.blowUp.toThickening.comp F).Homotopic
      ((Φ : C(_, _)).comp G.blowUp.toThickening))

/-- A set of whole edges. -/
def IsSubgraph (G : FatGraph) (A : Set G.Dart) : Prop :=
  ∀ d ∈ A, G.τ d ∈ A

/-- A set of whole edges forming trees, none of which has two marked vertices. -/
def IsContractible (G : FatGraph) (A : Set G.Dart) : Prop :=
  G.IsSubgraph A ∧ ∀ (u v : G.Dart) (l : List G.Dart), l ≠ [] → (∀ e ∈ l, e ∈ A) →
    G.IsWalk u l v → G.IsReduced l →
      ¬ G.SameVertex u v ∧ ¬ (u ∈ G.marked ∧ v ∈ G.marked)

/-- A circle without marked vertices which is one whole boundary cycle and its reverse. -/
def IsPeripheralCircle (G : FatGraph) (A : Set G.Dart) : Prop :=
  ∃ c : G.Dart, (∀ d, d ∈ A ↔ ∃ n : ℕ, d = G.next^[n] c ∨ d = G.τ (G.next^[n] c)) ∧
    (∀ d ∈ A, d ∉ G.marked) ∧
    ∀ m n : ℕ, G.SameVertex (G.next^[m] c) (G.next^[n] c) → G.next^[m] c = G.next^[n] c

/-- A vertex which is marked or lies on a peripheral circle inside the subgraph. -/
def IsSpecial (G : FatGraph) (A : Set G.Dart) (u : G.Dart) : Prop :=
  u ∈ G.marked ∨ ∃ C, C ⊆ A ∧ G.IsPeripheralCircle C ∧ ∃ c ∈ C, G.SameVertex u c

/-- A subgraph each component of which is a tree with at most one marked vertex or has one
peripheral circle, no other cycle and no marked vertex: it can be collapsed to vertices. -/
def IsCollapsible (G : FatGraph) (A : Set G.Dart) : Prop :=
  G.IsSubgraph A ∧ ∀ (u v : G.Dart) (l : List G.Dart) (hl : l ≠ []), (∀ e ∈ l, e ∈ A) →
    G.IsWalk u l v → G.IsReduced l →
      ((G.SameVertex u v ∧ l.head hl ≠ G.τ (l.getLast hl)) ∨
        (G.IsSpecial A u ∧ G.IsSpecial A v)) →
      ∃ C, C ⊆ A ∧ G.IsPeripheralCircle C ∧ ∀ e ∈ l, e ∈ C

/-- The images of the darts of the set stay in it. -/
def FatMap.IsInvariant (g : FatMap G G) (A : Set G.Dart) : Prop :=
  ∀ d ∈ A, ∀ e ∈ g.word d, e ∈ A

/-- The sum of the lengths of all images. -/
def FatMap.totalLength (g : FatMap G H) : ℕ :=
  ∑ d, (g.word d).length

/-- Growth no larger, and then fewer darts, or equally many darts and shorter images without a
new unmarked vertex of valence one or two. -/
def FatMap.IsSmaller {G' : FatGraph} (g' : FatMap G' G') (g : FatMap G G) : Prop :=
  g'.growth ≤ g.growth ∧ (Nat.card G'.Dart < Nat.card G.Dart ∨
    (Nat.card G'.Dart = Nat.card G.Dart ∧ g'.totalLength < g.totalLength ∧
      (G.IsNormal → G'.IsNormal)))

end FatGraph

end Surface

end
