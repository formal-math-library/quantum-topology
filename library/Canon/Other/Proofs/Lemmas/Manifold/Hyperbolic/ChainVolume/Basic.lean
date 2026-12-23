import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.BlochWigner
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.CrossRatio
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The volume of a representation on a bar chain

A peripheral chain is a bar 3-chain of a group whose boundary is, up to left translation, a
multiple of the cycle of a commuting pair. A representation and a vector send each simplex to
four points of the sphere at infinity; the Bloch–Wigner function of their cross ratios, summed
over the chain, is the volume of the representation.

## Main definitions

* `Canon.IsPeripheralChain`
* `Canon.chainVolume`
-/

noncomputable section

open Matrix
open scoped MatrixGroups

namespace Canon

open IdealTetrahedron

variable {G : Type*} [Group G]

/-- Tested on real functions invariant under left translation, the boundary of the chain `c` is
`N` times the cycle `(1, m, m l) - (1, l, l m)`. -/
def IsPeripheralChain (m l : G) (c : (Fin 4 → G) →₀ ℤ) (N : ℕ) : Prop :=
  ∀ f : (Fin 3 → G) → ℝ, (∀ g s, f (fun i => g * s i) = f s) →
    (c.sum fun s k => (k : ℝ) * ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * f (s ∘ i.succAbove)) =
      N * (f ![1, m, m * l] - f ![1, l, l * m])

/-- The Bloch–Wigner function of the cross ratio of four directions. -/
def idealVolume (w : Fin 4 → Fin 2 → ℂ) : ℝ :=
  blochWigner (crossRatio (w 0) (w 1) (w 2) (w 3))

/-- The volume of `ρ` on the chain `c`, with vertices in the orbit of the direction `v`. -/
def chainVolume (c : (Fin 4 → G) →₀ ℤ) (ρ : G →* SL(2, ℂ)) (v : Fin 2 → ℂ) : ℝ :=
  c.sum fun s k => (k : ℝ) * idealVolume fun i => (ρ (s i)).1 *ᵥ v

end Canon

end
