import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Prod.Lex
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# Curve patterns on the triangles of a complex of tetrahedra

A surface in general position to a complex of tetrahedra leaves on every triangle a family of
disjoint arcs between points of its sides. Such a family is a pattern: points on the edges, ordered
along each edge, and in every triangle a pairing of the points of its rim in which no two pairs
interleave. Filling every closed curve that a pattern leaves on the boundary of a tetrahedron by a
disc gives a surface back; it has no first homology mod 2 exactly when the pattern is acyclic,
meaning that each cycle of arcs is a sum of cycles lying on single tetrahedra. So statements on
surfaces become linear algebra mod 2.

## Main definitions

* `Canon.TetraComplex`: a finite set of tetrahedra on ordered vertices.
* `Canon.TetraComplex.Pattern`: a pattern, with `Pattern.chains`, `Pattern.boundary`,
  `Pattern.cycles`, `Pattern.cyclesIn` and `Pattern.IsAcyclic`.
-/

namespace Canon

/-- Finitely many tetrahedra with ordered vertices, each given by its set of four vertices. -/
structure TetraComplex (V : Type*) where
  /-- The tetrahedra. -/
  tets : Finset (Finset V)
  card_of_mem : ∀ s ∈ tets, s.card = 4

namespace TetraComplex

variable {V : Type*} [LinearOrder V] (K : TetraComplex V)

/-- The triangles of a complex of tetrahedra. -/
def triangles : Finset (Finset V) := K.tets.biUnion (·.powersetCard 3)

/-- The edges of a complex of tetrahedra. -/
def edges : Finset (Finset V) := K.tets.biUnion (·.powersetCard 2)

/-- Membership in the triangles. -/
theorem mem_triangles {F : Finset V} : F ∈ K.triangles ↔ ∃ s ∈ K.tets, F ⊆ s ∧ F.card = 3 := by
  simp [triangles, Finset.mem_powersetCard]

/-- Membership in the edges. -/
theorem mem_edges {e : Finset V} : e ∈ K.edges ↔ ∃ s ∈ K.tets, e ⊆ s ∧ e.card = 2 := by
  simp [edges, Finset.mem_powersetCard]

/-- The triangles at an edge. -/
def trianglesAt (e : Finset V) : Finset (Finset V) := {F ∈ K.triangles | e ⊆ F}

/-- The tetrahedra at a face of any dimension. -/
def tetsAt (f : Finset V) : Finset (Finset V) := {s ∈ K.tets | f ⊆ s}

/-- Every triangle lies in at most two tetrahedra and the tetrahedra at an edge are connected
through triangles at that edge, as in a triangulated three-manifold with or without boundary.
The second clause says that a labelling mod 2 that agrees across those triangles is constant. -/
structure IsPseudoManifold : Prop where
  card_tetsAt_le : ∀ F ∈ K.triangles, (K.tetsAt F).card ≤ 2
  star_connected : ∀ e ∈ K.edges, ∀ d : Finset V → ZMod 2,
    (∀ F ∈ K.trianglesAt e, ∀ s ∈ K.tetsAt F, ∀ t ∈ K.tetsAt F, d s = d t) →
    ∀ s ∈ K.tetsAt e, ∀ t ∈ K.tetsAt e, d s = d t

/-- Along the rim of a triangle, run from the least vertex through the middle one and the greatest
back to the least: the rank of the side and the signed place along it. -/
def rimKey (F : Finset V) (x : Finset V × ℤ) : ℕ ×ₗ ℤ :=
  if ∀ a ∈ F, a ∉ x.1 → ∀ b ∈ F, b ≤ a then toLex (0, x.2)
  else if ∀ a ∈ F, a ∉ x.1 → ∀ b ∈ F, a ≤ b then toLex (1, x.2)
  else toLex (2, -x.2)

/-- Mod 2, whether one point comes before another on the rim of a triangle. -/
def before (F : Finset V) (x z : Finset V × ℤ) : ZMod 2 :=
  if rimKey F x < rimKey F z then 1 else 0

/-- A pattern of arcs: points on edges, and in each triangle a pairing without fixed point of the
points on its rim such that no two pairs interleave. -/
structure Pattern where
  /-- The points, each given by its edge and its place along it. -/
  pts : Finset (Finset V × ℤ)
  /-- The other end of the arc in a given triangle at a given point. -/
  partner : Finset V → Finset V × ℤ → Finset V × ℤ
  mem_edges : ∀ x ∈ pts, x.1 ∈ K.edges
  partner_mem : ∀ F ∈ K.triangles, ∀ x ∈ pts, x.1 ⊆ F → partner F x ∈ pts
  partner_subset : ∀ F ∈ K.triangles, ∀ x ∈ pts, x.1 ⊆ F → (partner F x).1 ⊆ F
  partner_partner : ∀ F ∈ K.triangles, ∀ x ∈ pts, x.1 ⊆ F → partner F (partner F x) = x
  partner_ne : ∀ F ∈ K.triangles, ∀ x ∈ pts, x.1 ⊆ F → partner F x ≠ x
  noncrossing : ∀ F ∈ K.triangles, ∀ x ∈ pts, x.1 ⊆ F → ∀ z ∈ pts, z.1 ⊆ F → z ≠ x →
    z ≠ partner F x → before F x z + before F (partner F x) z +
      before F x (partner F z) + before F (partner F x) (partner F z) = 0

namespace Pattern

variable {K} (P : K.Pattern)

/-- An incidence of a pattern: a point on the rim of a triangle. -/
def IsIncidence (F : Finset V) (x : Finset V × ℤ) : Prop :=
  F ∈ K.triangles ∧ x ∈ P.pts ∧ x.1 ⊆ F

/-- Chains of arcs mod 2, read as functions of incidences agreeing at the two ends of an arc. -/
def chains : Submodule (ZMod 2) (Finset V → Finset V × ℤ → ZMod 2) where
  carrier := {c | (∀ F x, ¬ P.IsIncidence F x → c F x = 0) ∧
    ∀ F x, P.IsIncidence F x → c F (P.partner F x) = c F x}
  add_mem' := fun {a b} ha hb => ⟨fun F x h => by simp [ha.1 F x h, hb.1 F x h],
    fun F x h => by simp [ha.2 F x h, hb.2 F x h]⟩
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  smul_mem' := fun r a ha => ⟨fun F x h => by simp [ha.1 F x h],
    fun F x h => by simp [ha.2 F x h]⟩

/-- The number mod 2 of arcs of a chain that end at each point. -/
def boundary :
    (Finset V → Finset V × ℤ → ZMod 2) →ₗ[ZMod 2] (Finset V × ℤ → ZMod 2) where
  toFun c x := ∑ F ∈ K.trianglesAt x.1, c F x
  map_add' a b := funext fun x => by simp [Finset.sum_add_distrib]
  map_smul' r a := funext fun x => by simp [Finset.mul_sum]

/-- The cycles of a pattern. -/
def cycles : Submodule (ZMod 2) (Finset V → Finset V × ℤ → ZMod 2) :=
  P.chains ⊓ LinearMap.ker (boundary (K := K))

/-- The cycles of a pattern on the boundary of one tetrahedron. -/
def cyclesIn (s : Finset V) : Submodule (ZMod 2) (Finset V → Finset V × ℤ → ZMod 2) where
  carrier := {c | c ∈ P.cycles ∧ ∀ F x, ¬ F ⊆ s → c F x = 0}
  add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, fun F x h => by simp [ha.2 F x h, hb.2 F x h]⟩
  zero_mem' := ⟨zero_mem _, fun _ _ _ => rfl⟩
  smul_mem' := fun r a ha => ⟨Submodule.smul_mem _ r ha.1, fun F x h => by simp [ha.2 F x h]⟩

/-- The sums of cycles lying on boundaries of single tetrahedra. -/
def boundaries : Submodule (ZMod 2) (Finset V → Finset V × ℤ → ZMod 2) :=
  ⨆ s ∈ K.tets, P.cyclesIn s

/-- A pattern is acyclic when every cycle bounds, so that the surface it spans has no first
homology mod 2. -/
def IsAcyclic : Prop := P.cycles ≤ P.boundaries

/-- The number of points on an edge. -/
def count (e : Finset V) : ℕ := {x ∈ P.pts | x.1 = e}.card

/-- The weight: the number of all points. -/
def weight : ℕ := P.pts.card

/-- The number of points on a set of edges. -/
def countOn (m : Finset (Finset V)) : ℕ := {x ∈ P.pts | x.1 ∈ m}.card

end Pattern

end TetraComplex

end Canon
