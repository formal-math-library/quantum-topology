/-
The characteristic submanifold of a pair, and the guts.
-/
import Canon.Manifold3.Incompressible
import Canon.Manifold3.Irreducible
import Canon.Manifold3.SeifertFibred
import Canon.TopManifold.Boundary
import Canon.TopManifold.Orientation
import Mathlib.Topology.Connected.Basic

/-!
# Characteristic submanifolds and guts

Let `M` be a compact orientable irreducible 3-manifold and `P` an incompressible subsurface of its
boundary, on which the essential annuli are to end.  For a knot exterior cut along a surface, `P` is
the copy of the two sides of the surface, and the rest of the boundary is the parabolic locus, made
of annuli.  The annulus version of the Jaco–Shalen–Johannson decomposition gives a canonical
submanifold of `(M, P)`, made of interval bundles and Seifert fibred pieces with essential annuli
for frontier: the one into which every such submanifold moves, with no component to spare and no
piece split along an annulus.  The guts are the rest of `M`: the two meet in essential annuli, so
their Euler characteristics add up.  Collars of the parabolic locus count as pieces; where there are
no others, the guts are a copy of `M`.  Where two pieces adjoin along an annulus, a product region
keeps them apart; leaving such regions out of the guts does not change their negative Euler
characteristic.

## Main definitions

* `Manifold3.IsIncompressiblePair P`: the conditions on `(M, P)`.
* `Manifold3.IsIntervalBundlePiece P W`, `Manifold3.IsSeifertPiece P W`: the two kinds of pieces.
* `Manifold3.IsEssentialAnnulus P A`: the annuli along which the manifold is split.
* `Manifold3.IsIrredundant P C`: no component of `C` can be done without.
* `Manifold3.IsProductRegion P C R`: the product regions between two frontier annuli of `C`.
* `Manifold3.IsFull P C`: no product region joins `C` to a larger fibred submanifold.
* `Manifold3.IsCharacteristicSubmanifold P C`: `C` is a characteristic submanifold of `(M, P)`.
* `Manifold3.guts hC`: the guts, the closure of the complement of the characteristic submanifold.
-/

open Set

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- The pair `(M, P)` is an **incompressible pair**: `M` is a compact, orientable, irreducible
3-manifold, and `P` is a closed subset of its boundary which is a surface and whose inclusion in
`M` is injective on fundamental groups.  It is the setting of the annulus decomposition. -/
def IsIncompressiblePair (P : Set M) : Prop :=
  TopManifold.IsTopologicalManifold 3 M ∧ CompactSpace M ∧
    Nonempty (TopManifold.Orientation 3 M) ∧ IsIrreducible M ∧
    IsClosed P ∧ P ⊆ TopManifold.boundary 3 M ∧
    TopManifold.IsTopologicalManifold 2 ↥P ∧ IsPi1Injective P

/-- The set `A` is an **essential annulus** of `(M, P)`: the middle of a two-sided product
neighbourhood, open in `M`, of an embedded annulus whose boundary circles lie in `P` away from
the rest of the boundary, which is `π₁`-injective and is not parallel into `P`.  It is parallel
into `P` when a copy of `A × [0, 1]` with `A × {0}` equal to `A` has all its other faces in `P`.
An annulus parallel into the rest of the boundary, the parabolic locus, is essential in this sense:
the solid torus it cuts off is a collar of that locus.
-/
def IsEssentialAnnulus (P A : Set M) : Prop :=
  ∃ c : (Circle × unitInterval) × ℝ → M, Topology.IsOpenEmbedding c ∧
    range (fun p => c (p, 0)) = A ∧
    (∀ z : Circle, c ((z, 0), 0) ∈ P \ closure (TopManifold.boundary 3 M \ P) ∧
      c ((z, 1), 0) ∈ P \ closure (TopManifold.boundary 3 M \ P)) ∧
    IsPi1Injective A ∧
    ¬ ∃ g : (Circle × unitInterval) × unitInterval → M, Topology.IsEmbedding g ∧
      (∀ p, g (p, 0) = c (p, 0)) ∧ (∀ p s, (p.2 = 0 ∨ p.2 = 1) → g (p, s) ∈ P) ∧
      ∀ p, g (p, 1) ∈ P

/-- The set `W` is an **interval bundle piece** of `(M, P)`: an interval bundle, product or
twisted, with both ends of every fibre in `P` and with `W ∩ P` for the set of all these ends.
It is given as a mapping cylinder: `W` is swept by segments from the points `x` of `W ∩ P`, those
of `x` and `τ x` meeting at their other ends, for a fixed-point-free involution `τ` of `W ∩ P`.
-/
def IsIntervalBundlePiece (P W : Set M) : Prop :=
  ∃ (τ : ↥(W ∩ P) → ↥(W ∩ P)) (h : ↥(W ∩ P) × unitInterval → M),
    Continuous τ ∧ (∀ x, τ x ≠ x) ∧ Continuous h ∧ IsClosedMap h ∧ (∀ x, h (x, 1) = x) ∧
    (∀ x y s t, h (x, s) = h (y, t) ↔ s = t ∧ (x = y ∨ (s = 0 ∧ y = τ x))) ∧
    range h = W

/-- The set `W` is a **Seifert fibred piece** of `(M, P)`: it has a Seifert fibration in which
`W ∩ P`, the frontier of `W` and `W ∩ ∂M` are unions of fibres. -/
def IsSeifertPiece (P W : Set M) : Prop :=
  ∃ S : SeifertFibration ↥W, ∀ x y : ↥W, S.fibres.r x y →
    ((x : M) ∈ P → (y : M) ∈ P) ∧ ((x : M) ∈ frontier W → (y : M) ∈ frontier W) ∧
      ((x : M) ∈ TopManifold.boundary 3 M → (y : M) ∈ TopManifold.boundary 3 M)

/-- The set `C` is a **fibred submanifold** of `(M, P)`: a closed set equal to the closure of its
interior, each of whose components is an interval bundle piece or a Seifert fibred piece, and
whose frontier is the union of finitely many disjoint essential annuli. -/
def IsFibredSubmanifold (P C : Set M) : Prop :=
  IsClosed C ∧ closure (interior C) = C ∧
    (∀ x ∈ C, IsIntervalBundlePiece P (connectedComponentIn C x) ∨
      IsSeifertPiece P (connectedComponentIn C x)) ∧
    ∃ 𝒜 : Finset (Set M), (∀ A ∈ 𝒜, IsEssentialAnnulus P A) ∧
      (𝒜 : Set (Set M)).PairwiseDisjoint id ∧ frontier C = ⋃ A ∈ 𝒜, A

/-- The set `A` can be moved into `B` by an isotopy of `M` that keeps `P`: a continuous family of
homeomorphisms of `M`, starting at the identity, all carrying `P` onto itself, the last of which
carries `A` into `B`. -/
def IsIsotopicInto (P A B : Set M) : Prop :=
  ∃ h : unitInterval → M ≃ₜ M, Continuous (fun p : unitInterval × M => h p.1 p.2) ∧
    h 0 = Homeomorph.refl M ∧ (∀ t, h t '' P = P) ∧ h 1 '' A ⊆ B

/-- The set `C` is **irredundant**: it cannot be moved, by an isotopy that keeps `P`, into the
union of all but one of its components.  This excludes a component parallel to another one, or
otherwise absorbed by the others. -/
def IsIrredundant (P C : Set M) : Prop :=
  ∀ x ∈ C, ¬ IsIsotopicInto P C (C \ connectedComponentIn C x)

/-- The set `R` is a **product region** of `C` in `(M, P)`: a product `A × [0, 1]` of an annulus
which meets `C` exactly in its two ends and whose sides `∂A × [0, 1]` lie in `P`. -/
def IsProductRegion (P C R : Set M) : Prop :=
  ∃ g : (Circle × unitInterval) × unitInterval → M, Topology.IsEmbedding g ∧ range g = R ∧
    (∀ p s, g (p, s) ∈ C ↔ s = 0 ∨ s = 1) ∧ ∀ p s, p.2 = 0 ∨ p.2 = 1 → g (p, s) ∈ P

/-- The set `C` is **full**: none of its product regions joins it to a larger fibred submanifold.
This excludes that pieces of `C` come from a larger piece by splitting it along an annulus. -/
def IsFull (P C : Set M) : Prop :=
  ∀ R, IsProductRegion P C R → ¬ IsFibredSubmanifold P (C ∪ R)

/-- The set `C` is a **characteristic submanifold** of the incompressible pair `(M, P)`: it is a
fibred submanifold, made of interval bundle and Seifert fibred pieces with essential annuli for
frontier; it is irredundant and full, so no component of it is parallel to another or can be
absorbed by the rest, and no piece is split along an annulus; and every fibred submanifold of
`(M, P)` can be moved into it by an isotopy that keeps `P`.

See more: fkp-guts-surfaces-colored p.52
Convention: `P` is where annuli end, off the parabolic locus; annuli parallel into that locus count, so its collars may be components, as for pared manifolds; frontiers are annuli only, the source's handlebody having no essential torus; its existence and its uniqueness up to isotopy are theorems there, not asserted. -/
def IsCharacteristicSubmanifold (P C : Set M) : Prop :=
  IsIncompressiblePair P ∧ IsFibredSubmanifold P C ∧ (IsIrredundant P C ∧ IsFull P C) ∧
    ∀ C', IsFibredSubmanifold P C' → IsIsotopicInto P C' C

/-- The **guts** of the pair `(M, P)`: the closure of the complement of the characteristic
submanifold `C`.  In Purcell's *Hyperbolic knot theory*, Definition 13.20, the guts of a surface are
this complement.

See more: fkp-guts-surfaces-colored p.52
Convention: the guts are taken for a given characteristic submanifold, as an explicit argument; a product region between two pieces with parallel frontier annuli belongs to this set and has Euler characteristic zero. -/
def guts {P C : Set M} (_hC : IsCharacteristicSubmanifold P C) : Set M := closure Cᶜ

end Manifold3
