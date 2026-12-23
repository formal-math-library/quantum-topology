/-
Normal coordinates in partially glued tetrahedra.
-/
import Canon.NormalSurface.Gluing
import Canon.Complexity.Encoding

/-!
# Normal coordinates for gluings with free faces

A compact 3-manifold with boundary can be given by gluing some of the faces of finitely many
tetrahedra in pairs.  Seven numbers in each tetrahedron describe a normal surface in it: the
triangles at the corners 0, 1, 2, 3 and the squares that separate 01, 02, 03 from the other two.
The words by which an algorithm that counts components reads such data and answers are fixed here.

## Main definitions

* `NormalSurfaces.SatisfiesMatching`: the matching equations.
* `NormalSurfaces.HasOneSquareType`: the compatibility condition on squares.
* `NormalSurfaces.HasNormalCoordinates`: a surface has the given normal coordinates.
* `NormalSurfaces.inputCode`, `NormalSurfaces.componentListCode`: the words.
-/

namespace NormalSurfaces

open NormalSurface

variable {n : ℕ}

/-- The corners on the marked side of each of the seven disc types. -/
def discSide : Fin 7 → Finset (Fin 4) := ![{0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}]

/-- The number of normal arcs in the face opposite `a` that cut off its corner `b`: the triangles
at `b` and the squares that separate `a` and `b` from the other two corners. -/
def arcsAt (x : Fin n × Fin 7 → ℕ) (t : Fin n) (a b : Fin 4) : ℕ :=
  x (t, b.castLE (by norm_num)) +
    ∑ k : Fin 7 with 4 ≤ k.val ∧ (a ∈ discSide k ↔ b ∈ discSide k), x (t, k)

/-- The vector `x`, with an entry for each of the seven disc types in each tetrahedron, satisfies
the normal matching equations of the gluing: for every pair of glued faces and each of the three
corners of such a face, the two tetrahedra lay down equally many arcs cutting off that corner.

See more: hass-lagarias-pippenger-complexity p.11
Convention: a free face gives no equation; for two glued faces of one tetrahedron both sides are read in that tetrahedron. -/
def SatisfiesMatching (G : PartialGluing n) (x : Fin n × Fin 7 → ℕ) : Prop :=
  ∀ t a u σ, G.pairing (t, a) = some (u, σ) →
    ∀ b, b ≠ a → arcsAt x t a b = arcsAt x u.1 u.2 (σ b)

/-- At most one square type has a nonzero entry in each tetrahedron.

See more: standard textbooks
Convention: types 4, 5, 6 are the squares separating the corners 01, 02, 03 from the others. -/
def HasOneSquareType (x : Fin n × Fin 7 → ℕ) : Prop :=
  ∀ (t : Fin n) (k l : Fin 7), 4 ≤ k.val → 4 ≤ l.val → x (t, k) ≠ 0 → x (t, l) ≠ 0 → k = l

/-- The subset `S` of the glued space is a normal surface with coordinates `x`: in every
tetrahedron it is a union of pairwise disjoint normal discs, `x (t, k)` of the type `k`.

See more: hass-lagarias-pippenger-complexity p.11
Convention: types 0 to 3 are the triangles at those corners and 4, 5, 6 the squares separating 01, 02, 03 from the others; discs are taken up to face-preserving homeomorphisms of the tetrahedron. -/
def HasNormalCoordinates (G : PartialGluing n) (S : Set G.space) (x : Fin n × Fin 7 → ℕ) : Prop :=
  ∀ t, ∃ D : (Σ k : Fin 7, Fin (x (t, k))) → Set (stdSimplex ℝ (Fin 4)),
    (∀ p, IsDiscSeparating (discSide p.1) (D p)) ∧ Pairwise (fun p q => Disjoint (D p) (D q)) ∧
      {y | Quot.mk G.Glued ⟨t, y⟩ ∈ S} = ⋃ p, D p

/-- The numbers that write a gluing and a coordinate vector. -/
def inputList (G : PartialGluing n) (x : Fin n × Fin 7 → ℕ) : List ℕ :=
  (n :: (List.finRange n).flatMap fun t =>
      (List.finRange 4).flatMap fun a => PartialGluing.faceEntry (G.pairing (t, a))) ++
    (List.finRange n).flatMap fun t => List.ofFn fun k => x (t, k)

/-- The word that writes a gluing together with a coordinate vector: the binary numerals of
`inputList`, a comma after each.

See more: standard textbooks
Convention: the gluing is written as in `PartialGluing.code`, then the seven coordinates of each tetrahedron in order; entries are in binary. -/
def inputCode (G : PartialGluing n) (x : Fin n × Fin 7 → ℕ) : List Computability.Γ' :=
  Complexity.natListCode (inputList G x)

/-- The word that writes a number of components and a list of component types, each given by its
Euler characteristic, whether it is orientable, and its multiplicity.

See more: standard textbooks
Convention: the count and then, entry by entry, characteristic, 1 for orientable or 0, multiplicity; signed binary numerals, a comma after each. -/
def componentListCode (r : ℕ × List ((ℤ × Bool) × ℕ)) : List Computability.Γ' :=
  Complexity.intListCode
    ((r.1 : ℤ) :: r.2.flatMap fun e => [e.1.1, if e.1.2 then 1 else 0, (e.2 : ℤ)])

end NormalSurfaces
