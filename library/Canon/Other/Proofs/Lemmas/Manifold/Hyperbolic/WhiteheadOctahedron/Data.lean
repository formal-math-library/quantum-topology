import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.GaussianGroup
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealGluing.Basic

/-!
# The regular ideal octahedron of the Whitehead link

The octahedron on the cusps `∞`, `(1 + i)/2` and `0`, `1`, `1 + i`, `i` is cut into four tetrahedra
round the axis between the first two. Its eight faces are paired by matrices over the Gaussian
integers. As primitive vectors over the Gaussian integers represent the cusps, the pairings match
horospheres, and all conditions on faces and edges are identities between Gaussian integers.

## Main definitions

* `Canon.UpperHalfSpace3.WhiteheadOctahedron.gluing`
-/

noncomputable section

open Matrix
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3.WhiteheadOctahedron

open Gaussian

/-- The corners of the middle square, in order. -/
def square : Fin 4 → GaussianInt := ![0, 1, ⟨1, 1⟩, ⟨0, 1⟩]

/-- Primitive vectors at the vertices of the four tetrahedra. -/
def vertexInt (k : Fin 4) : Fin 4 → Fin 2 → GaussianInt :=
  ![![1, 0], ![1, ⟨1, -1⟩], ![square k, 1], ![square (k + 1), 1]]

/-- The tetrahedron across a face. -/
def neighbour : Fin 4 → Fin 4 → Fin 4 :=
  ![![2, 1, 1, 3], ![0, 3, 2, 0], ![0, 3, 3, 1], ![2, 1, 0, 2]]

/-- The correspondence of vertices across a face. -/
def perm (k a : Fin 4) : Equiv.Perm (Fin 4) :=
  if a < 2 ∧ (k.val + a.val) % 2 = 1 then Equiv.swap 0 1 else Equiv.swap 2 3

/-- The entries of the pairing matrices. -/
def pairingEntries : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) GaussianInt :=
  ![![!![⟨2, -1⟩, -1; ⟨0, -2⟩, ⟨0, 1⟩], !![⟨0, -1⟩, 1; ⟨-1, -1⟩, 1], 1, 1],
    ![!![1, -1; ⟨1, 1⟩, ⟨0, -1⟩], !![1, -1; 0, 1], 1, 1],
    ![!![⟨0, 1⟩, 1; ⟨0, 2⟩, ⟨2, -1⟩], !![⟨0, 1⟩, 1; ⟨1, 1⟩, ⟨1, -2⟩], 1, 1],
    ![!![⟨1, -2⟩, -1; ⟨-1, -1⟩, ⟨0, 1⟩], !![1, 1; 0, 1], 1, 1]]

/-- The pairing matrices have determinant one. -/
theorem det_pairingEntries : ∀ k a, (pairingEntries k a).det = 1 := by
  decide +kernel

/-- The pairing of a face, over the Gaussian integers. -/
def pairingInt (k a : Fin 4) : SL(2, GaussianInt) :=
  ⟨pairingEntries k a, det_pairingEntries k a⟩

/-- The four tetrahedra with their pairings. -/
def gluing : IdealGluing (Fin 4) where
  vertex k b := fun r => (vertexInt k b r).toComplex
  neighbour := neighbour
  perm := perm
  pairing k a := toSL (pairingInt k a)

/-- The units of the Gaussian integers. -/
def units : List GaussianInt := [1, -1, ⟨0, 1⟩, ⟨0, -1⟩]

/-- A pairing carries a vector of a face to a unit times its partner. -/
theorem mulVec_vertexInt : ∀ k a b, b ≠ a → ∃ u ∈ units,
    pairingEntries k a *ᵥ vertexInt k b = u • vertexInt (neighbour k a) (perm k a b) := by
  decide +kernel

/-- The expansion of the image of the opposite vertex in the forms of the neighbour. -/
def oppositeCoeff (k a : Fin 4) : Fin 4 → ℤ :=
  if a = 2 then ![1, 1, 0, -1] else if a = 3 then ![1, 1, -1, 0]
  else if perm k a a = 0 then ![-1, 0, 2, 2] else ![0, -1, 2, 2]

/-- The opposite vertex has a negative coefficient. -/
theorem oppositeCoeff_neg : ∀ k a, oppositeCoeff k a (perm k a a) < 0 := by
  decide +kernel

/-- The opposite vertex expands with the stated coefficients. -/
theorem opposite_expansion : ∀ k a r s,
    (pairingEntries k a *ᵥ vertexInt k a) r * star ((pairingEntries k a *ᵥ vertexInt k a) s) =
      ∑ c, (oppositeCoeff k a c : GaussianInt) *
        (vertexInt (neighbour k a) c r * star (vertexInt (neighbour k a) c s)) := by
  decide +kernel

/-- Pairing back returns. -/
theorem pairing_back_int : ∀ k a, neighbour (neighbour k a) (perm k a a) = k ∧
    perm (neighbour k a) (perm k a a) = (perm k a).symm ∧
    pairingInt (neighbour k a) (perm k a a) = (pairingInt k a)⁻¹ ∧
    ¬(neighbour k a = k ∧ perm k a a = a) := by
  decide +kernel

/-- A first flag and the length of each of the four cycles of edges. -/
def cycles : List (IdealGluing.Flag (Fin 4) × ℕ) :=
  [((0, 1), 4), ((0, Equiv.swap 1 2), 8), ((0, Equiv.swap 0 1 * Equiv.swap 1 2), 8),
    ((0, Equiv.swap 0 2 * Equiv.swap 1 3), 4)]

/-- The listed flags close up with product one and meet distinct edges. -/
theorem cycles_spec : ∀ c ∈ cycles, gluing.next^[c.2] c.1 = c.1 ∧
    gluing.cycleElt pairingInt c.1 c.2 = 1 ∧
    ∀ t < c.2, ∀ s < t, ¬IdealGluing.SameEdge (gluing.next^[s] c.1) (gluing.next^[t] c.1) := by
  decide +kernel

/-- Every edge of a tetrahedron is met by a listed cycle. -/
theorem cycles_cover : ∀ i k l : Fin 4, k ≠ l → ∃ c ∈ cycles, ∃ t < c.2,
    (gluing.next^[t] c.1).1 = i ∧
      ((gluing.next^[t] c.1).2 0 = k ∧ (gluing.next^[t] c.1).2 1 = l ∨
        (gluing.next^[t] c.1).2 0 = l ∧ (gluing.next^[t] c.1).2 1 = k) := by
  decide +kernel

/-- The product of the two directions that the angle at an edge compares, one conjugated. -/
def directionProduct (F : IdealGluing.Flag (Fin 4)) : GaussianInt :=
  let v := vertexInt F.1
  let d := fun x y : Fin 2 → GaussianInt => x 0 * y 1 - x 1 * y 0
  d (v (F.2 0)) (v (F.2 2)) * star (d (v (F.2 1)) (v (F.2 2))) *
    star (d (v (F.2 0)) (v (F.2 3)) * star (d (v (F.2 1)) (v (F.2 3))))

/-- Whether an edge of a tetrahedron is the axis or lies on the middle square. -/
def isWide (F : IdealGluing.Flag (Fin 4)) : Bool := F.2 0 < 2 ↔ F.2 1 < 2

/-- At a wide edge the directions are orthogonal, at the others half a right angle apart. -/
theorem directionProduct_spec : ∀ F : IdealGluing.Flag (Fin 4),
    if isWide F then (directionProduct F).re = 0 ∧ (directionProduct F).im ≠ 0
    else 0 < (directionProduct F).re ∧
      ((directionProduct F).im = (directionProduct F).re ∨
        (directionProduct F).im = -(directionProduct F).re) := by
  decide +kernel

/-- The angles round each cycle add up to eight eighths of a turn. -/
theorem cycles_weight : ∀ c ∈ cycles,
    ∑ t ∈ Finset.range c.2, (if isWide (gluing.next^[t] c.1) then 2 else 1 : ℕ) = 8 := by
  decide +kernel

end Canon.UpperHalfSpace3.WhiteheadOctahedron
