import Canon.Other.Proofs.Knot.Diagram.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Sym.Sym2
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Planar arc diagrams

An arc diagram is what is left of a tangle diagram when small discs are cut out: a disc with
numbered holes, marked points on the rim and on the hole boundaries, arcs that join the marked
points in pairs and closed arcs that meet none, up to planar isotopy. Its code is the pairing of
the marked points and the number of closed arcs, planarity being Euler's formula as for codes of
tangle diagrams; the rest is said by the regions of the complement. The connected pieces and the
closed arcs on one side and the regions on the other, joined by faces and sides, form a tree, and
every such tree comes from a drawing, one only up to isotopy.
-/

namespace Canon

namespace RegionTree

variable {H : Type} [Fintype H] [DecidableEq H] (arc turn : H → H)

/-- The number of connected pieces. -/
def numPieces : ℕ :=
  numClassesUnder arc turn

/-- The number of faces of the pieces, each piece seen on a sphere of its own. -/
def numFaces : ℕ :=
  numClassesUnder (fun x => turn (arc x)) id

/-- The labelling of corners and sides by `R` regions makes a tree: a region for each face, one
more node (pieces, closed arcs and regions) than incidences (faces and sides), and connected. -/
def IsTree (c : ℕ) {R : ℕ} (region : H → Fin R) (circleRegion : Fin c → Bool → Fin R) : Prop :=
  (∀ x, region (turn (arc x)) = region x) ∧
    numFaces arc turn + 2 * c + 1 = numPieces arc turn + c + R ∧
    ∀ F : Fin R → Bool, (∀ x, F (region x) = F (region (turn x))) →
      (∀ i, F (circleRegion i false) = F (circleRegion i true)) → ∀ a b, F a = F b

instance (c : ℕ) {R : ℕ} (region : H → Fin R) (circleRegion : Fin c → Bool → Fin R) :
    Decidable (IsTree arc turn c region circleRegion) :=
  inferInstanceAs (Decidable (_ ∧ _))

end RegionTree

/-- The ways in which the pieces of a drawing and `c` closed arcs lie among one another, with `E`
the boundary circles that no arc meets: the regions are numbered, the corner at `x` is the one
between the half edge that `turn` sends to `x` and `x`, and a closed arc has its sides `false` and
`true`. -/
def RegionTree {H : Type} [Fintype H] [DecidableEq H] (arc turn : H → H) (E : Type) (c : ℕ) :
    Type :=
  Σ R : ℕ, {r : (H → Fin R) × (E → Fin R) × (Fin c → Bool → Fin R) //
    RegionTree.IsTree arc turn c r.1 r.2.2}

namespace RegionTree

variable {H : Type} [Fintype H] [DecidableEq H] {arc turn : H → H} {E : Type} {c : ℕ}

/-- The number of regions. -/
abbrev numRegions (t : RegionTree arc turn E c) : ℕ :=
  t.1

/-- The region at a corner. -/
abbrev region (t : RegionTree arc turn E c) : H → Fin t.numRegions :=
  t.2.1.1

/-- The region along a boundary circle that no arc meets. -/
abbrev emptyRegion (t : RegionTree arc turn E c) : E → Fin t.numRegions :=
  t.2.1.2.1

/-- The regions on the two sides of a closed arc. -/
abbrev circleRegion (t : RegionTree arc turn E c) : Fin c → Bool → Fin t.numRegions :=
  t.2.1.2.2

theorem isTree (t : RegionTree arc turn E c) : IsTree arc turn c t.region t.circleRegion :=
  t.2.2

/-- The unordered regions on the two sides of a closed arc. -/
def circleSides (t : RegionTree arc turn E c) (i : Fin c) : Sym2 (Fin t.numRegions) :=
  s(t.circleRegion i false, t.circleRegion i true)

/-- The tree with the given regions. -/
abbrev mk (numRegions : ℕ) (region : H → Fin numRegions) (emptyRegion : E → Fin numRegions)
    (circleRegion : Fin c → Bool → Fin numRegions)
    (isTree : IsTree arc turn c region circleRegion) : RegionTree arc turn E c :=
  ⟨numRegions, (region, emptyRegion, circleRegion), isTree⟩

/-- Renumbering regions by `ρ` and closed arcs by `σ`, with the sides of those marked by `flip`
exchanged, turns `t` into `t'`. -/
def IsRelabelling (t t' : RegionTree arc turn E c) (ρ : Fin t.numRegions ≃ Fin t'.numRegions)
    (σ : Fin c ≃ Fin c) (flip : Fin c → Bool) : Prop :=
  (∀ x, t'.region x = ρ (t.region x)) ∧ (∀ b, t'.emptyRegion b = ρ (t.emptyRegion b)) ∧
    ∀ i s, t'.circleRegion (σ i) s = ρ (t.circleRegion i (s ^^ flip i))

theorem isRelabelling_refl (t : RegionTree arc turn E c) :
    t.IsRelabelling t (.refl _) (.refl _) fun _ => false :=
  ⟨fun _ => rfl, fun _ => rfl, fun i s => by simp⟩

theorem IsRelabelling.symm {t t' : RegionTree arc turn E c} {ρ σ flip}
    (h : t.IsRelabelling t' ρ σ flip) :
    t'.IsRelabelling t ρ.symm σ.symm fun i => flip (σ.symm i) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨fun x => ρ.eq_symm_apply.2 (h₁ x).symm, fun b => ρ.eq_symm_apply.2 (h₂ b).symm,
    fun i s => ?_⟩
  have := h₃ (σ.symm i) (s ^^ flip (σ.symm i))
  simp only [Equiv.apply_symm_apply, Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at this
  exact ρ.eq_symm_apply.2 this.symm

theorem IsRelabelling.trans {t t' t'' : RegionTree arc turn E c} {ρ σ flip ρ' σ' flip'}
    (h : t.IsRelabelling t' ρ σ flip) (h' : t'.IsRelabelling t'' ρ' σ' flip') :
    t.IsRelabelling t'' (ρ.trans ρ') (σ.trans σ') fun i => flip' (σ i) ^^ flip i := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  obtain ⟨h₁', h₂', h₃'⟩ := h'
  exact ⟨fun x => by simp [h₁, h₁'], fun b => by simp [h₂, h₂'], fun i s => by simp [h₃', h₃]⟩

variable (arc turn E c)

/-- Drawings differ by a planar isotopy when their trees differ by renumbering regions and closed
arcs and exchanging sides. -/
def isotopySetoid : Setoid (RegionTree arc turn E c) where
  r t t' := ∃ ρ σ flip, t.IsRelabelling t' ρ σ flip
  iseqv :=
    ⟨fun t => ⟨_, _, _, t.isRelabelling_refl⟩,
      fun ⟨_, _, _, h⟩ => ⟨_, _, _, h.symm⟩,
      fun ⟨_, _, _, h⟩ ⟨_, _, _, h'⟩ => ⟨_, _, _, h.trans h'⟩⟩

/-- The same for directed drawings: the sides of closed arcs are not exchanged. -/
def orientedIsotopySetoid : Setoid (RegionTree arc turn E c) where
  r t t' := ∃ ρ σ, t.IsRelabelling t' ρ σ fun _ => false
  iseqv :=
    ⟨fun t => ⟨_, _, t.isRelabelling_refl⟩,
      fun ⟨_, _, h⟩ => ⟨_, _, h.symm⟩,
      fun ⟨_, _, h⟩ ⟨_, _, h'⟩ => ⟨_, _, by simpa using h.trans h'⟩⟩

/-- Forgetting the directions of closed arcs identifies more drawings. -/
theorem orientedIsotopySetoid_le :
    orientedIsotopySetoid arc turn E c ≤ isotopySetoid arc turn E c := by
  intro t t' h
  obtain ⟨ρ, σ, h⟩ := h
  exact ⟨ρ, σ, _, h⟩

end RegionTree


namespace ArcCode

variable {d : ℕ} (k : Fin d → ℕ) (l : ℕ)

/-- The marked points: those of each hole and those of the rim. -/
abbrev Point : Type := (Σ i : Fin d, Fin (k i)) ⊕ Fin l

/-- One step round a boundary component, seen from the vertex into which it is shrunk: forwards
round a hole, backwards round the rim. -/
def turn : Equiv.Perm (Point k l) :=
  (Equiv.sigmaCongrRight fun i => finRotate (k i)).sumCongr (finRotate l).symm

/-- The number of vertices: the holes and the rim that have marked points. -/
def numVertices : ℕ :=
  (Finset.univ.filter fun i => k i ≠ 0).card + if l = 0 then 0 else 1

/-- A pairing of the marked points is planar when disjoint arcs in the disc with holes can realise
it: Euler's formula for the graph on the sphere that the pairing gives, piece by piece.
The vertices are the boundary components with marked points, each shrunk to a point, so the rim is read backwards; with `F` faces, `V` vertices, `P` points and `C` pieces the formula is `2F + 2V = P + 4C`. It is meant for pairings without fixed points. -/
def IsPlanarPairing (p : Point k l → Point k l) : Prop :=
  2 * numClassesUnder (fun x => turn k l (p x)) id + 2 * numVertices k l =
    Fintype.card (Point k l) + 4 * numClassesUnder p (turn k l)

instance (p : Point k l → Point k l) : Decidable (IsPlanarPairing k l p) :=
  inferInstanceAs (Decidable (_ = _))

end ArcCode

/-- The code of an arc diagram with holes numbered by `Fin d`, `k i` marked points on hole `i` and
`l` on the rim: a number of closed arcs and a pairing of the marked points by arcs that can be
drawn without intersections in the disc with the holes, the points numbered anticlockwise from
each base point. How the closed arcs and the pieces lie among one another is no part of the code;
`PlanarArcDiagram` adds it. -/
def ArcCode {d : ℕ} (k : Fin d → ℕ) (l : ℕ) : Type :=
  ℕ × {p : Equiv.Perm (ArcCode.Point k l) //
    (∀ x, p (p x) = x) ∧ (∀ x, p x ≠ x) ∧ ArcCode.IsPlanarPairing k l p}

namespace ArcCode

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ}

/-- The code with the given number of closed arcs and the given arcs. -/
abbrev mk (numFreeCircles : ℕ) (arc : Equiv.Perm (Point k l)) (arc_arc : ∀ x, arc (arc x) = x)
    (arc_ne : ∀ x, arc x ≠ x) (isPlanar : IsPlanarPairing k l arc) : ArcCode k l :=
  (numFreeCircles, ⟨arc, arc_arc, arc_ne, isPlanar⟩)

/-- The number of closed arcs. -/
abbrev numFreeCircles (D : ArcCode k l) : ℕ :=
  D.1

/-- The arcs, as a pairing of the marked points. -/
abbrev arc (D : ArcCode k l) : Equiv.Perm (Point k l) :=
  D.2.1

theorem arc_arc (D : ArcCode k l) : ∀ x, D.arc (D.arc x) = x :=
  D.2.2.1

theorem arc_ne (D : ArcCode k l) : ∀ x, D.arc x ≠ x :=
  D.2.2.2.1

theorem isPlanar (D : ArcCode k l) : IsPlanarPairing k l D.arc :=
  D.2.2.2.2

/-- The arcs run as the strings of in and out symbols at the holes and the rim say: each has one
end at which a strand leaves and one at which it arrives. -/
def IsDirected (D : ArcCode k l) (s : ∀ i, Fin (k i) → Bool) (t : Fin l → Bool) : Prop :=
  ∀ x, Sum.elim (fun y => !s y.1 y.2) t (D.arc x) = !Sum.elim (fun y => !s y.1 y.2) t x

instance (D : ArcCode k l) (s : ∀ i, Fin (k i) → Bool) (t : Fin l → Bool) :
    Decidable (D.IsDirected s t) :=
  inferInstanceAs (Decidable (∀ _, _))

end ArcCode

namespace ArcCode

variable {d : ℕ} (k : Fin d → ℕ) (l : ℕ)

/-- The boundary components without marked points: holes, and the rim as `none`. -/
abbrev EmptyComponent : Type := {b : Option (Fin d) // b.elim l k = 0}

variable {k l}

/-- The trees of regions with which a code is drawn. -/
abbrev Regions (D : ArcCode k l) : Type :=
  RegionTree D.arc (turn k l) (EmptyComponent k l) D.numFreeCircles

end ArcCode

/-- An unoriented planar arc diagram: a disc with holes numbered by `Fin d`, `k i` marked points
on hole `i` and `l` on the rim, disjoint arcs that join the marked points and closed arcs, drawn
in it and taken up to planar isotopy.



-/
def PlanarArcDiagram {d : ℕ} (k : Fin d → ℕ) (l : ℕ) : Type :=
  Σ D : ArcCode k l, Quotient (RegionTree.isotopySetoid D.arc (ArcCode.turn k l)
    (ArcCode.EmptyComponent k l) D.numFreeCircles)

namespace PlanarArcDiagram

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ}

/-- The code: the arcs and the number of closed arcs. -/
abbrev toArcCode (D : PlanarArcDiagram k l) : ArcCode k l :=
  D.1

/-- The number of closed arcs. -/
abbrev numFreeCircles (D : PlanarArcDiagram k l) : ℕ :=
  D.toArcCode.numFreeCircles

/-- The arcs, as a pairing of the marked points. -/
abbrev arc (D : PlanarArcDiagram k l) : Equiv.Perm (ArcCode.Point k l) :=
  D.toArcCode.arc

/-- The diagram drawn with the given regions. -/
abbrev ofRegions (D : ArcCode k l) (t : D.Regions) : PlanarArcDiagram k l :=
  ⟨D, Quotient.mk _ t⟩

/-- The tree `t` is that of a drawing of `D`. -/
def IsDrawnWith (D : PlanarArcDiagram k l) (t : D.toArcCode.Regions) : Prop :=
  Quotient.mk _ t = D.2

end PlanarArcDiagram

/-- An oriented planar arc diagram: its arcs are directed, running between the hole boundaries and
the rim as the strings of in and out symbols there say, `s i` at hole `i` and `t` at the rim, and
each closed arc has a direction; it is taken up to planar isotopy.



-/
def OrientedPlanarArcDiagram {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (s : ∀ i, Fin (k i) → Bool)
    (t : Fin l → Bool) : Type :=
  Σ D : {D : ArcCode k l // D.IsDirected s t}, Quotient (RegionTree.orientedIsotopySetoid D.1.arc
    (ArcCode.turn k l) (ArcCode.EmptyComponent k l) D.1.numFreeCircles)

namespace OrientedPlanarArcDiagram

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {s : ∀ i, Fin (k i) → Bool} {t : Fin l → Bool}

/-- The code: the arcs and the number of closed arcs. -/
abbrev toArcCode (D : OrientedPlanarArcDiagram s t) : ArcCode k l :=
  D.1.1

theorem isDirected (D : OrientedPlanarArcDiagram s t) : D.toArcCode.IsDirected s t :=
  D.1.2

/-- The diagram drawn with the given regions. -/
abbrev ofRegions (D : ArcCode k l) (hD : D.IsDirected s t) (r : D.Regions) :
    OrientedPlanarArcDiagram s t :=
  ⟨⟨D, hD⟩, Quotient.mk _ r⟩

/-- The tree `r` is that of a drawing of `D`. -/
def IsDrawnWith (D : OrientedPlanarArcDiagram s t) (r : D.toArcCode.Regions) : Prop :=
  Quotient.mk _ r = D.2

/-- The underlying unoriented diagram: the directions of arcs and closed arcs are forgotten.

-/
def toPlanarArcDiagram (D : OrientedPlanarArcDiagram s t) : PlanarArcDiagram k l :=
  ⟨D.1.1, Quotient.map' id (fun _ _ h => RegionTree.orientedIsotopySetoid_le _ _ _ _ h) D.2⟩

end OrientedPlanarArcDiagram

end Canon
