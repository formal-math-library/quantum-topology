/-
The periodic chains of lattices of the twist theorem.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.GoodPair
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Series

/-!
# Chains of lattices

The twist theorem interpolates between the ideals of a germ and those of its twist in the
parameter `t = j / D`, which places a cell of content `c` in degree `- t c`.  A chain is a
decreasing family of lattices in the algebra of the germ, indexed by the degrees in `(1 / D) ℤ`
and periodic under multiplication by `x`, on which `x y` raises the degree by `t`; lattices are
multiplied by `x ^ (n - 1)` and read modulo `x ^ L`.  It is good when its graded pair follows the
pattern of the diagram.  At `t = 0` these are the ideals of the twisted germ with a good pair, at
`t = (D - 1) / D` the level flags over the ideals of the germ.

## Main definitions

* `SkeinStructure.PlaneCurve.periodic`: the lattice of any degree.
* `SkeinStructure.PlaneCurve.goodChains`: the good chains.
-/

open Set Module Polynomial

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- A power of `x` which annihilates the quotients by all the lattices met. -/
def chainBound (n l : ℕ) : ℕ :=
  l + 3 * n * n + 2

/-- The lattice of degree `u / D` from those of degrees in `[0, 1)`. -/
def periodic (L n D : ℕ) (F : Fin D → Submodule ℂ (Fin L × Fin n → ℂ)) (u : ℕ) :
    Submodule ℂ (Fin L × Fin n → ℂ) :=
  if h : 0 < D then (F ⟨u % D, Nat.mod_lt u h⟩).map (mulX L n ^ (u / D)) else ⊥

/-- The residue of the degree of a cell. -/
def cellResidue (D j : ℕ) (p : ℕ × ℕ) : ℕ :=
  (-((j : ℤ) * content p) % D).toNat

/-- The total of the shifts of the cells. -/
def cellShift (μ : YoungDiagram) (D j : ℕ) : ℤ :=
  ∑ p ∈ μ.cells, -(-((j : ℤ) * content p) / D)

/-- The good chains at `t = j / D` of the index of the ideals of colength `l` of the twist. -/
def goodChains (f : Polynomial (PowerSeries ℂ)) (μ : YoungDiagram) (D j l : ℕ) :
    Set (Submodule ℂ (Fin D × (Fin (chainBound f.natDegree l) × Fin f.natDegree) → ℂ)) :=
  let n := f.natDegree
  let L := chainBound n l
  let E := periodic L n D
  let z := mulX L n * mulY f L n
  {P | ∃ F : Fin D → Submodule ℂ (Fin L × Fin n → ℂ), P = tupleSubspace F ∧
    (∀ u < D, E F (u + 1) ≤ E F u) ∧ (∀ u < D, (E F u).map z ≤ E F (u + j)) ∧
    (∀ u : Fin D, ∀ v ∈ F u, ∀ q : Fin L × Fin n, (q.2 : ℕ) + 1 = n →
      (q.1 : ℕ) + 1 < n + (if (u : ℕ) = 0 then 0 else 1) → v q = 0) ∧
    (finrank ℂ (E F 0) : ℤ) + l + (n.choose 2 : ℕ) + cellShift μ D j = L * n ∧
    ∃ b : μ.cells → Fin L × Fin n → ℂ,
      (∀ p : μ.cells, b p ∈ E F (cellResidue D j p.1)) ∧
      (∀ u < D, E F u =
        Submodule.span ℂ (b '' {p | cellResidue D j p.1 = u}) ⊔ E F (u + 1) ∧
          finrank ℂ (E F u) = finrank ℂ (E F (u + 1)) +
            (μ.cells.filter fun p => cellResidue D j p = u).card) ∧
      (∀ p : μ.cells, z (b p) -
          (mulX L n ^ ((cellResidue D j p.1 + j) / D)) (goodNext μ b p) ∈
        E F (cellResidue D j p.1 + j + 1)) ∧
      ∀ p : μ.cells, cellResidue D j p.1 = 0 → ∀ q : Fin L × Fin n,
        (q.1 : ℕ) + 1 = n → (q.2 : ℕ) + 1 = n → b p q = diagValue p.1}

end SkeinStructure.PlaneCurve

end
