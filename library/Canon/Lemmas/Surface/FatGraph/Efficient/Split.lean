/-
Invariant sets of chords which do not fill the vertices.
-/
import Canon.Lemmas.Surface.FatGraph.Efficient.Chord

/-!
# Splits

A fat map of a graph to itself splits when some set of chord ends, which has the turns inside all
images and is carried into itself without degeneration, fails to fill a vertex: the darts of the
vertex fall into several classes, or the puncture at the vertex is not enclosed.  The graph in
which every class is a vertex of its own is then carried into itself by the map.

* `Surface.FatGraph.IsFilling`: the chords connect every vertex and enclose every puncture.
* `Surface.FatGraph.FatMap.IsSplit`: an invariant set of chord ends which is not filling.
-/

noncomputable section

namespace Surface

namespace FatGraph

variable {G : FatGraph}

/-- The chords connect the darts of every vertex, and at a marked vertex every corner has a chord
with its free arc over it. -/
def IsFilling (G : FatGraph) (E : Set (G.Dart × ℕ)) : Prop :=
  (∀ a b : G.Dart, G.SameVertex a b →
      Relation.ReflTransGen (fun p q => ∃ r, (p, r) ∈ E ∧ G.mateDart (p, r) = q) a b) ∧
    ∀ a ∈ G.marked, ∃ (b : G.Dart) (i r : ℕ),
      (G.σ ^ i) b = a ∧ i < r ∧ r ≤ G.valence b ∧ (b, r) ∈ E

/-- The chord ends `E` split the fat map `g`: they are invariant under it and do not fill. -/
structure FatMap.IsSplit (g : FatMap G G) (E : Set (G.Dart × ℕ)) : Prop where
  /-- The members are chord ends. -/
  isChordEnd : ∀ e ∈ E, G.IsChordEnd e
  /-- Both ends of a chord are in the set. -/
  mate_mem : ∀ e ∈ E, G.mate e ∈ E
  /-- The chords do not cross. -/
  isNoncrossing : G.IsNoncrossing E
  /-- Every dart has a chord. -/
  exists_mem : ∀ a, ∃ r, (a, r) ∈ E
  /-- The turns inside the images are among the chords. -/
  turn_mem : ∀ s : g.Strands, (s.2 : ℕ) ≠ 0 → (s.over, g.turnKey s (g.nextStrand s)) ∈ E
  /-- The image of a chord is a chord of the set. -/
  endImage_mem : ∀ e ∈ E, g.endImage e ∈ E
  /-- The chords do not fill. -/
  not_isFilling : ¬ G.IsFilling E

end FatGraph

end Surface

end
