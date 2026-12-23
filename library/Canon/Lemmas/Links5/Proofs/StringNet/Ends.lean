/-
Graphs with legs as graphs without legs.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.TopGraph
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Position.Moves
import Canon.Published5.StringNet.Legs

/-!
# Graphs with legs as graphs without legs

In one version of string nets with a boundary value the legs are continued beyond the boundary, to
vertices with the colour zero. In another version they end at the boundary points. The two kinds of
data are translated into one another. A graph whose legs approach their ends in any way is pushed
back along given strands, and its legs are continued along the strands.

## Main definitions

* `Links5.StringNet.endValue`: the ends of legs as a boundary value.
* `Links5.StringNet.IsSqueeze`: maps that push a surface back along strands.
* `Links5.StringNet.extendData`: a graph moved by a map, with its legs continued along strands.
* `Links5.StringNet.closeData`: a graph with legs gets a vertex at the end of every leg.
-/

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNet (SurfaceOrientation GraphData)
open Canon.StringNet (BoundaryValue IsMoveFamily)
open Published5.StringNet (LegFamily)

universe s v u

variable {C : Type u} {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S}

/-- The ends of legs as a boundary value, with the colours of the legs. -/
def endValue (V : LegFamily C U) : BoundaryValue S C where
  size := V.1.length
  point i := V.1[i].1 1
  colour i := V.1[i].2
  point_injective i j h := by
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have key : ∀ i j : Fin V.1.length, i < j → V.1[i].1 1 ≠ V.1[j].1 1 := fun i j hij e =>
      disjoint_left.1 (List.pairwise_iff_getElem.1 V.2.2.1 i j i.2 j.2 hij) ⟨1, h1, rfl⟩
        ⟨1, h1, e.symm⟩
    rcases lt_trichotomy i j with h' | h' | h'
    exacts [(key i j h' h).elim, h', (key j i h' h.symm).elim]

/-- The maps `φ s` push the part `R` of a surface, which contains the surface `U` and the legs `V`
without their ends, back along the legs. In the end it lies outside the open set `O`. This set and
the closed sets `F` and `F'` are neighbourhoods of the complement of `U`, each of the one before. -/
structure IsSqueeze (σ : SurfaceOrientation S) (V : LegFamily C U) (R F F' O : Set S)
    (φ : ℝ → S → S) : Prop where
  /-- The part is open. -/
  isOpen : IsOpen R
  /-- It contains the surface. -/
  subset : U ⊆ R
  /-- It contains the legs without their ends. -/
  leg_mem : ∀ p ∈ V.1, MapsTo p.1 (Ico 0 1) R
  /-- It does not contain the ends. -/
  end_notMem : ∀ p ∈ V.1, p.1 1 ∉ R
  /-- The maps form a family of moves. -/
  isMoveFamily : IsMoveFamily (topOrientation σ) R ∅ φ
  /-- The end of a leg is pushed back along the leg. -/
  apply_end : ∀ p ∈ V.1, ∀ s ∈ Icc (0 : ℝ) 1, φ s (p.1 1) = p.1 (1 - s)
  /-- The rest of the leg is free. -/
  leg_notMem : ∀ p ∈ V.1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioc (1 - s) 1, p.1 t ∉ φ s '' R
  /-- In the end the part is open. -/
  isOpen_image : IsOpen (φ 1 '' R)
  /-- It lies outside `O`. -/
  disjoint_image : Disjoint (φ 1 '' R) O
  /-- The set `F` is closed. -/
  isClosed : IsClosed F
  /-- The set `F'` is closed. -/
  isClosed' : IsClosed F'
  /-- The set `O` is open. -/
  isOpen_frozen : IsOpen O
  /-- The set `F` is a neighbourhood of the complement of `U`. -/
  compl_subset : Uᶜ ⊆ interior F
  /-- The set `F'` is a neighbourhood of `F`. -/
  subset_interior : F ⊆ interior F'
  /-- The set `O` is a neighbourhood of `F'`. -/
  subset_frozen : F' ⊆ O

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A graph with legs moved by the map `φ s`, its legs continued along the legs `V` after the time
`1 - s / 2`. -/
@[reducible]
def extendData {V : LegFamily C U} (G : Canon.StringNet.GraphData (endValue V)) (φ : ℝ → S → S)
    (s : ℝ) : Canon.StringNet.GraphData (endValue V) :=
  { G with
    vertex := φ s ∘ G.vertex
    edge := fun e t => (G.target e).elim (fun _ => φ s (G.edge e t)) fun b =>
      if t ≤ 1 - s / 2 then φ s (G.edge e (t / (1 - s / 2))) else V.1[b].1 (2 * t - 1) }

omit [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- The data of a graph with legs as those of a graph without legs, with a vertex of the colour zero
at every boundary point. -/
@[reducible]
def closeData [Preadditive C] {B : BoundaryValue S C} (G : Canon.StringNet.GraphData B) :
    GraphData C S where
  numVertices := G.numVertices + B.size
  numEdges := G.numEdges
  vertex := Fin.append G.vertex B.point
  edge := G.edge
  source e := Fin.castAdd _ (G.source e)
  target e := finSumFinEquiv (G.target e)
  colour := G.colour
  halfEdges := Fin.append G.halfEdges fun b =>
    ((List.finRange G.numEdges).filter fun e => G.target e = .inr b).map fun e => (e, false)
  vertexColour := Fin.addCases
    (fun v => G.vertexColour v ≫ eqToHom (by rw [Fin.append_left]; exact (lineObj_eq _).symm))
    fun _ => 0

end Links5.StringNet

end
