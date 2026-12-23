/-
The pairing of a torus is multiplied by the determinant.
-/
import Canon.Lemmas.LowDimensionalTopology.BoundarySign.CupPairing
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.EndModel
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The pairing of a torus

On a free abelian group of rank two the difference of the pull-back of a cup product by a matrix
and its multiple by the determinant is symmetrical, so it is the coboundary of half its square.
Hence endomorphisms multiply the pairing of a torus by their determinants.

## Main results

* `LowDimensionalTopology.BoundarySign.cupPairing_comp_torusMap`.
-/

open LowDimensionalTopology.GraphSystems LowDimensionalTopology.ListedGroup Matrix

namespace LowDimensionalTopology.BoundarySign

variable {T U : List (List ℕ)} {s : List Bool}

/-- Labels carried by a homomorphism are labels. -/
theorem IsLabelling.map {G H : Type*} [Group G] [Group H] {l : ℕ → ℕ → G} (hl : IsLabelling U l)
    (f : G →* H) : IsLabelling U fun x y => f (l x y) := fun u hu => by
  rw [← map_mul, hl u hu]

/-- The value of a multiple of a cochain. -/
theorem chainValue_smul {G : Type*} [Group G] {l : ℕ → ℕ → G} (k : ℤ) (w : G → G → ℤ) :
    chainValue T s U l (fun a b => k * w a b) = k * chainValue T s U l w := by
  rw [chainValue, chainValue]
  induction signedFaces T s with
  | nil => simp [chainEval]
  | cons q C ih =>
    simp only [chainEval, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    cases U.any fun v => decide (v = q.1) <;> simp only [cond_true, cond_false] <;> ring

/-- A homomorphism of the toral model to the integers in coordinates. -/
theorem exists_coordinates (c : TorusEnd →* Multiplicative ℤ) :
    ∃ p q : ℤ, ∀ a, (c a).toAdd = a.toAdd 0 * p + a.toAdd 1 * q := by
  refine ⟨(c (Multiplicative.ofAdd (Pi.single 0 1))).toAdd,
    (c (Multiplicative.ofAdd (Pi.single 1 1))).toAdd, fun a => ?_⟩
  conv_lhs => rw [show a = Multiplicative.ofAdd (Pi.single 0 1) ^ a.toAdd 0 *
    Multiplicative.ofAdd (Pi.single 1 1) ^ a.toAdd 1 from
    Multiplicative.toAdd.injective (funext fun i => by fin_cases i <;> simp)]
  rw [map_mul, map_zpow, map_zpow, toAdd_mul, toAdd_zpow, toAdd_zpow, smul_eq_mul, smul_eq_mul]

/-- **An endomorphism of a torus multiplies the pairing by its determinant.** -/
theorem cupPairing_comp_torusMap {l : ℕ → ℕ → TorusEnd} (h : boundsTest T s U = true)
    (hl : IsLabelling U l) (M : Matrix (Fin 2) (Fin 2) ℤ) (c e : TorusEnd →* Multiplicative ℤ) :
    cupPairing T s U l (c.comp (torusMap M)) (e.comp (torusMap M)) =
      M.det * cupPairing T s U l c e := by
  rw [cupPairing, cupPairing, ← chainValue_smul]
  let D : TorusEnd → TorusEnd → ℤ := fun a b =>
    cup (c.comp (torusMap M)) (e.comp (torusMap M)) a b - M.det * cup c e a b
  refine chainValue_eq_of_primitive (φ := fun a => (D a a : ℚ) / 2) h hl fun a b => ?_
  obtain ⟨p, q, hc⟩ := exists_coordinates c
  obtain ⟨p', q', he⟩ := exists_coordinates e
  simp only [D, cup, MonoidHom.comp_apply, hc, he, torusMap_apply, toAdd_ofAdd, toAdd_mul,
    Matrix.det_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply]
  push_cast
  ring

end LowDimensionalTopology.BoundarySign
