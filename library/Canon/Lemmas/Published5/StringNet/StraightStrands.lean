import Canon.Lemmas.FurtherTheorems.AnnularNets.Straight
import Canon.Published5.StringNet.Legs

/-!
# Graphs of strands

## Main results

* `Published5.StringNet.mapData_strands`: the image of a graph of strands.
* `Published5.StringNet.strands_map_segmentStrand`: straight strands on the cylinder.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets

universe s v u

namespace Published5.StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]

/-- The graph of strands numbered by `Fin n`. -/
def strandsFin {S : Type s} (n : ℕ) (p : Fin n → (ℝ → S) × C) : GraphData C S where
  numVertices := n + n
  numEdges := n
  vertex := Fin.addCases (fun i => (p i).1 0) fun i => (p i).1 1
  edge i := (p i).1
  source := Fin.castAdd _
  target := Fin.natAdd _
  colour i := (p i).2
  halfEdges := Fin.addCases (fun i => [(i, true)]) fun i => [(i, false)]
  vertexColour _ := 0

/-- The number of the strands may be written in another way. -/
theorem strandsFin_congr {S : Type s} {n m : ℕ} {p : Fin n → (ℝ → S) × C}
    {q : Fin m → (ℝ → S) × C} (h : n = m) (hpq : ∀ i, p i = q (Fin.cast h i)) :
    strandsFin n p = strandsFin m q := by
  subst h
  rw [show p = q from funext hpq]

/-- The image of a graph of strands. -/
theorem mapData_strands {S T : Type*} (φ : S → T) (L : List ((ℝ → S) × C)) :
    mapData φ (strands L) = strands (L.map fun p => (φ ∘ p.1, p.2)) := by
  refine Eq.trans ?_ (strandsFin_congr (p := fun i : Fin L.length => (φ ∘ L[i].1, L[i].2))
    (q := fun i => (L.map fun p => (φ ∘ p.1, p.2))[i]) (by simp) fun i => by simp)
  have : φ ∘ (strands L).vertex = (strandsFin L.length fun i => (φ ∘ L[i].1, L[i].2)).vertex := by
    funext v
    refine Fin.addCases (fun i => ?_) (fun i => ?_) v <;>
    simp only [strands, strandsFin, Function.comp_apply, Fin.addCases_left, Fin.addCases_right]
  rw [mapData, this]
  rfl

/-- A straight segment of the cylinder as a strand. -/
noncomputable def segmentStrand (p : ℂ × ℂ × C) : (ℝ → Cylinder) × C :=
  (fun t => proj (AffineMap.lineMap p.1 p.2.1 t), p.2.2)

/-- The graph of straight strands. -/
theorem strands_map_segmentStrand (M : List (ℂ × ℂ × C)) :
    strands (M.map segmentStrand) = segments M := by
  refine (strandsFin_congr (q := fun i : Fin M.length => segmentStrand M[i]) (by simp)
    (fun i => by simp)).trans ?_
  simp only [strandsFin, segmentStrand, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
  rfl

end Published5.StringNet
