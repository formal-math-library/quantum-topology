/-
Constructions of lattice data: the weight lattice in coordinates, root data in Lusztig's sense.
-/
import Canon.QuantumGroup.CartanDatum
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Module.NatInt

/-!
# Constructions of lattice data

* `LatticeDatum.weightLattice C`: the lattice data of the weight lattice, in the coordinates
  `λ ↦ (⟨λ, α_i^∨⟩)_i`.
* `LatticeDatum.ofCoroots C coroot weight h`: the lattice data of a root datum in Lusztig's sense.
-/

namespace QuantumGroup

namespace LatticeDatum

variable {I : Type*} (C : CartanDatum I)

/-- The weight lattice in coordinates: `Λ` is the group of integer functions `x` on `I`, read as
the weights `λ` with `⟨λ, α_i^∨⟩ = x i`; `root i` is the `i`-th simple root, with coordinates
`j ↦ a j i`, and the pairing is the invariant form `(α_i | λ) = d i * x i`.  A weight is recorded
by its values on the simple coroots only, so this is the weight lattice when the Cartan matrix is
invertible, and a quotient of it in general. -/
def weightLattice : LatticeDatum C (I → ℤ) :=
  LatticeDatum.mk (fun i j => C.cartan j i)
    (fun i =>
      { toFun := fun x => (C.d i : ℤ) * x i
        map_zero' := by simp
        map_add' := fun x y => by simp [mul_add] })
    (fun i j => C.symm j i)

/-- The coordinates of the simple roots in the weight lattice are the columns of the Cartan
matrix. -/
@[simp]
theorem weightLattice_root (i j : I) : (weightLattice C).root i j = C.cartan j i :=
  rfl

/-- The pairing with the `i`-th simple root in the weight lattice is `d i` times the `i`-th
coordinate. -/
@[simp]
theorem weightLattice_pairing (i : I) (x : I → ℤ) :
    (weightLattice C).pairing i x = (C.d i : ℤ) * x i :=
  rfl

/-- The lattice data of a root datum in Lusztig's sense: a group `Y` with simple coroots
`coroot i : Y` and simple roots `weight i : Y → ℤ` such that `weight j (coroot i) = a i j`.
Here `root i = d i • coroot i`, so that `K_(root i)` is Lusztig's `K̃_i`, and the lattice `X` of
the root datum enters only through the additive maps `Y → ℤ` that its simple roots induce. -/
def ofCoroots {Y : Type*} [AddCommGroup Y] (coroot : I → Y) (weight : I → Y →+ ℤ)
    (h : ∀ i j, weight j (coroot i) = C.cartan i j) : LatticeDatum C Y :=
  LatticeDatum.mk (fun i => C.d i • coroot i) weight (fun i j => by simp [h])

/-- The elements `root i` of Lusztig's lattice data are the multiples `d i • coroot i`. -/
@[simp]
theorem ofCoroots_root {Y : Type*} [AddCommGroup Y] (coroot : I → Y) (weight : I → Y →+ ℤ)
    (h : ∀ i j, weight j (coroot i) = C.cartan i j) (i : I) :
    (ofCoroots C coroot weight h).root i = C.d i • coroot i :=
  rfl

/-- The pairings of Lusztig's lattice data are the given simple roots. -/
@[simp]
theorem ofCoroots_pairing {Y : Type*} [AddCommGroup Y] (coroot : I → Y) (weight : I → Y →+ ℤ)
    (h : ∀ i j, weight j (coroot i) = C.cartan i j) :
    (ofCoroots C coroot weight h).pairing = weight :=
  rfl

end LatticeDatum

end QuantumGroup
