/-
Essential product discs and the families of them that span interval bundles.
-/
import Canon.Knot.LowerPolyhedra
import Canon.Manifold3.CharacteristicSubmanifold
import Mathlib.Data.Set.Card
import Mathlib.Analysis.Complex.Circle

/-!
# Essential product discs

An essential product disc of a pair `(M, P)` is a properly embedded disc whose boundary consists
of two arcs in `P` and two arcs outside it, and which is not parallel into the boundary.  A
family of such discs spans an interval bundle when cutting along it leaves prisms and solid tori.

## Main definitions

* `Manifold3.IsEssentialProductDisc P Q`: `Q` is an essential product disc of `(M, P)`.
* `Manifold3.intervalBundlePart P C`: the union of the interval bundle components of `C`.
* `Manifold3.Spans P B E`: the family `E` spans `B`.
* `Manifold3.complexDiscs P 𝓛 E`: the discs of the family `E` that neither move into a member of
  `𝓛` nor compress parabolically to discs of `E` that do.
* `Manifold3.HasComplexDiscNumber hF hE hπ C m`: `m` is the least number of complex discs for the
  lower polyhedra of the surface `F`, in a family spanning the interval bundles of the
  characteristic submanifold `C`.
-/

open Set
open scoped Manifold

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- The set `Q` is an **essential product disc** of `(M, P)`: the middle of a two-sided product
neighbourhood, open in `M`, of an embedded square, with exactly its two horizontal closed sides
in `P`, such that `Q` is not parallel into the boundary respecting `P`.  It is so parallel when
some copy of `Q × [0, 1]` with `Q × {0}` equal to `Q` has its horizontal side faces in `P`, its
vertical side faces in the closure of the rest of the boundary, and its top on the boundary.

See more: fkp-guts-surfaces-colored p.53
Convention: `P` is the part of the boundary outside the parabolic locus, closed, so that the end points of the two arcs in the parabolic locus lie in `P`; discs are tame. -/
def IsEssentialProductDisc (P Q : Set M) : Prop :=
  ∃ c : (unitInterval × unitInterval) × ℝ → M, Topology.IsOpenEmbedding c ∧
    range (fun p => c (p, 0)) = Q ∧ (∀ p, c (p, 0) ∈ P ↔ p.2 = 0 ∨ p.2 = 1) ∧
    ¬ ∃ g : (unitInterval × unitInterval) × unitInterval → M, Topology.IsEmbedding g ∧
      (∀ p, g (p, 0) = c (p, 0)) ∧ (∀ p s, (p.2 = 0 ∨ p.2 = 1) → g (p, s) ∈ P) ∧
      (∀ p s, (p.1 = 0 ∨ p.1 = 1) → g (p, s) ∈ closure (TopManifold.boundary 3 M \ P)) ∧
      ∀ p, g (p, 1) ∈ TopManifold.boundary 3 M

/-- The union of the components of `C` that are interval bundle pieces of `(M, P)`. -/
def intervalBundlePart (P C : Set M) : Set M :=
  {x ∈ C | IsIntervalBundlePiece P (connectedComponentIn C x)}

/-- The set `W` is a **prism** of `(M, P)`: a product `D² × [0, 1]` meeting `P` exactly in its two
ends. -/
def IsPrism (P W : Set M) : Prop :=
  ∃ g : Metric.closedBall (0 : ℂ) 1 × unitInterval → M, Topology.IsEmbedding g ∧
    range g = W ∧ ∀ p, g p ∈ P ↔ p.2 = 0 ∨ p.2 = 1

/-- The finite family `E` of pairwise disjoint essential product discs of `(M, P)` **spans** the
interval bundle `B`: the discs lie in `B`, and there is a product neighbourhood of their union in
`B`, respecting `P`, such that each component of what is left of `B` on removing it is a prism or
a solid torus that is an interval bundle piece.

See more: fkp-guts-surfaces-colored p.53
Convention: as in the source, solid tori, the interval bundles over an annulus or a Möbius band, may be left besides the prisms; a bundle over an annulus between two essential annuli contains no essential product disc. -/
def Spans (P B : Set M) (E : Finset (Set M)) : Prop :=
  (∀ Q ∈ E, IsEssentialProductDisc P Q ∧ Q ⊆ B) ∧ (E : Set (Set M)).PairwiseDisjoint id ∧
    ∃ c : ↥(⋃ Q ∈ E, Q) × ℝ → M, Topology.IsOpenEmbedding c ∧ range c ⊆ B ∧
      (∀ x, c (x, 0) = x) ∧ (∀ x t, c (x, t) ∈ P ↔ (x : M) ∈ P) ∧
      ∀ y ∈ B \ c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1},
        IsPrism P (connectedComponentIn (B \ c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}) y) ∨
          (IsIntervalBundlePiece P
              (connectedComponentIn (B \ c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}) y) ∧
            Nonempty (connectedComponentIn (B \ c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}) y ≃ₜ
              Metric.closedBall (0 : ℂ) 1 × Circle))

/-- In the family `E`, the disc `Q` **compresses parabolically to lower discs**: one of the parts
into which `E` cuts the space has for closure a prism, and what bounds this prism in the space is
`Q` together with discs of `E` that isotopies keeping `P` move into members of `𝓛`. -/
def CompressesToLower (P : Set M) (𝓛 E : Set (Set M)) (Q : Set M) : Prop :=
  ∃ y W, y ∉ ⋃₀ E ∧ W = closure (connectedComponentIn (⋃₀ E)ᶜ y) ∧ IsPrism P W ∧
    ∃ G ⊆ E, G.Nonempty ∧ (∀ R ∈ G, ∃ L ∈ 𝓛, IsIsotopicInto P R L) ∧ frontier W = Q ∪ ⋃₀ G

/-- The **complex discs** of the family `E`: those that no isotopy keeping `P` moves into a member
of `𝓛` and that do not compress parabolically to such discs of the family. -/
def complexDiscs (P : Set M) (𝓛 E : Set (Set M)) : Set (Set M) :=
  {Q ∈ E | (¬ ∃ L ∈ 𝓛, IsIsotopicInto P Q L) ∧ ¬ CompressesToLower P 𝓛 E Q}

/-- The number `m` is the least number of complex discs among the families of essential product
discs that span `B`. -/
def IsLeastComplexDiscs (P B : Set M) (𝓛 : Set (Set M)) (m : ℕ) : Prop :=
  IsLeast {k | ∃ E : Finset (Set M), Spans P B E ∧ k = (complexDiscs P 𝓛 E).ncard} m

/-- The number `m` is the **least number of complex discs** `‖E_c‖` of the all-`A` state surface
`F` of a diagram: in the exterior `E` cut along `F` by `π : X → E`, with the two sides of `F` for
the part of the boundary where annuli end, `C` is a characteristic submanifold, and `m` is the
least number of complex discs in a family of essential product discs that spans the interval
bundles of `C`: discs that neither move into a lower polyhedron by an isotopy keeping the two sides
(the simple ones) nor compress parabolically to such discs of the family (the semi-simple ones).

See more: fkp-guts-surfaces-colored p.13
See more: fkp-guts-surfaces-colored p.17
See more: fkp-guts-surfaces-colored p.79
Convention: minimum over families spanning all bundles of `C` (p.13); complex: not isotopic into a lower polyhedron keeping both sides of `F` (p.17's discs outside them), nor cutting off with such discs of the family a prism free of others; p.79 counts in the upper polyhedron, equal by p.81. -/
def HasComplexDiscNumber {n : ℕ} {D : Diagram.PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))} (hF : D.IsAllAStateSurface L F)
    {E : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' F) E)
    {X : Type*} [TopologicalSpace X] {π : X → E}
    (hπ : IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' F)) π) (C : Set X) (m : ℕ) :
    Prop :=
  IsCharacteristicSubmanifold (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F))) C ∧
    IsLeastComplexDiscs (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F)))
      (intervalBundlePart (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F))) C)
      (Knot.lowerPolyhedra hF hE hπ) m

end Manifold3
