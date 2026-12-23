/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.GeneratorStagesCrossing
import Canon.Lemmas.OblomkovRozansky.InvariantCoordinates
import Canon.Lemmas.OblomkovRozansky.Parabolic

/-!
# The images of products of crossings

The convolution of crossings is supported on the points of `𝒳_2` whose `X̃` and `u = g₁⁻¹ g₂`
are the start and the product of a path of crossings. For two crossings this set is cut out by
the entries of `X̃` below the diagonal, those of `u`, or of `u⁻¹`, outside the two roots, and two
equations.

## Main definitions

* `OblomkovRozansky.pathLocus i w`: the image of the product along the word `i :: w`.
* `OblomkovRozansky.farPairRow`, `OblomkovRozansky.ascendingPairRow`,
  `OblomkovRozansky.descendingPairRow`: the equations of the images of two crossings.
-/

noncomputable section

open Matrix MatrixFactorization

namespace OblomkovRozansky

variable {A : Type*} [CommRing A] {n : ℕ}

/-- A scalar multiple of the start keeps a crossing. -/
theorem IsCrossing.smul {i : ℕ} {X g g' : Matrix (Fin n) (Fin n) A} (h : IsCrossing i X g g')
    (t : A) : IsCrossing i (t • X) g g' := by
  refine ⟨h.le, fun k l hkl => by rw [Matrix.smul_apply, h.upper hkl, smul_zero], h.mul_left,
    h.mul_right, h.parabolic, ?_⟩
  have e := h.eqn
  simp only [crossingEq, block_apply, Matrix.smul_apply, smul_eq_mul] at e ⊢
  linear_combination t * e

/-- A scalar multiple of the start keeps a path. -/
theorem IsPath.smul {w : List ℕ} {X c c' : Matrix (Fin n) (Fin n) A} (h : IsPath w X c c')
    (t : A) : IsPath w (t • X) c c' := by
  induction h with
  | nil hX => exact .nil fun k l hkl => by rw [Matrix.smul_apply, hX hkl, smul_zero]
  | @cons i w X g g' c c' hg _ ih =>
    refine .cons (hg.smul t) ?_
    rwa [Matrix.mul_smul, Matrix.smul_mul]

/-- The points of `𝒳_2` over the products of the paths along the word `i :: w`. -/
def pathLocus (i : ℕ) (w : List ℕ) :
    SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point where
  carrier := {z | IsPath (i :: w) (framedX z) (transition z) (transitionInv z)}
  smul_mem' s z hz := by
    have hu : ∀ b : borelSubgroup n, (b : GL (Fin n) ℂ).val.IsUpperTriangular ∧
        ((b : GL (Fin n) ℂ)⁻¹).val.IsUpperTriangular := fun b =>
      ⟨fun k l h => (borel_apply_eq_zero b).1 k l h, fun k l h => (borel_apply_eq_zero b).2 k l h⟩
    have h := (IsPath.smul hz ((s.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ)).mul_upper (List.cons_ne_nil _ _)
      (Units.inv_mul (s.2.1 1 : GL (Fin n) ℂ)) (Units.mul_inv _) (hu _).2
    have hX : (framedX (s • z)).IsUpperTriangular := by
      rw [framedX_smul]
      intro k l hkl
      rw [Matrix.smul_apply, (((hu _).1.mul (IsPath.upper hz)).mul (hu _).2) hkl, smul_zero]
    have e : ((s.2.1 0 : GL (Fin n) ℂ)⁻¹).val * framedX (s • z) * (s.2.1 0 : GL (Fin n) ℂ).val =
        ((s.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) • framedX z := by
      rw [framedX_smul, Matrix.mul_smul, Matrix.smul_mul]
      simp [Matrix.mul_assoc]
    rw [← e] at h
    have h' := h.upper_mul (List.cons_ne_nil _ _) hX (Units.mul_inv _) (Units.inv_mul _) (hu _).1
    have hg : ((s • z).g 0)⁻¹ * (s • z).g 1 =
        (s.2.1 0 : GL (Fin n) ℂ) * ((z.g 0)⁻¹ * z.g 1) * (s.2.1 1 : GL (Fin n) ℂ)⁻¹ := by
      rw [show (s • z).g 0 = _ from smul_g s z 0, show (s • z).g 1 = _ from smul_g s z 1]
      simp [mul_assoc]
    show IsPath _ (framedX (s • z)) ((((s • z).g 0)⁻¹ * (s • z).g 1).val)
      ((((s • z).g 0)⁻¹ * (s • z).g 1)⁻¹).val
    rw [hg]
    simpa [transition, transitionInv, Matrix.mul_assoc, mul_assoc] using h'

theorem mem_pathLocus {i : ℕ} {w : List ℕ} {z : (configurationSpace n 2).Point} :
    z ∈ pathLocus i w ↔ IsPath (i :: w) (framedX z) (transition z) (transitionInv z) :=
  Iff.rfl

/-- The locus does not depend on the `Y`'s. -/
theorem mem_pathLocus_of_eq {i : ℕ} {w : List ℕ} ⦃z z' : (configurationSpace n 2).Point⦄
    (hX : z.X = z'.X) (hg : z.g = z'.g) (h : z ∈ pathLocus i w) : z' ∈ pathLocus i w := by
  rw [mem_pathLocus] at h ⊢
  simpa [framedX, transition, transitionInv, hX, hg] using h

/-- The equations of the image of two crossings of disjoint pairs of strands. -/
def farPairRow (i j : Fin (n - 1)) (a : Root n 2) : (configurationSpace n 2).Point → ℂ :=
  if a = crossingRoot j then crossingRow j a else crossingRow i a

variable {i j : Fin (n - 1)}

/-- The root of the outer strands of two adjacent crossings. -/
def outerRoot (h : i.val + 1 = j.val) : Root n 2 :=
  ⟨1, leftStrand i, rightStrand j, Fin.mk_lt_mk.2 (by omega)⟩

/-- The equations of the image of the crossings of the strands `i, i + 1` and then `j, j + 1` for
`j = i + 1`. -/
def ascendingPairRow (i j : Fin (n - 1)) (a : Root n 2) (z : (configurationSpace n 2).Point) : ℂ :=
  if a = crossingRoot j then
    transitionInv z (rightStrand j) (rightStrand j) *
        (framedX z (rightStrand j) (rightStrand j) - framedX z (leftStrand i) (leftStrand i)) +
      transitionInv z (rightStrand j) (leftStrand j) * framedX z (leftStrand j) (rightStrand j) +
      transitionInv z (rightStrand j) (leftStrand i) * framedX z (leftStrand i) (rightStrand j)
  else crossingRow i a z

/-- The equations of the image of the crossings of the strands `j, j + 1` and then `i, i + 1` for
`j = i + 1`. -/
def descendingPairRow (h : i.val + 1 = j.val) (a : Root n 2)
    (z : (configurationSpace n 2).Point) : ℂ :=
  if a = crossingRoot i then
    transition z (leftStrand i) (leftStrand i) *
        (framedX z (leftStrand i) (leftStrand i) - framedX z (rightStrand j) (rightStrand j)) +
      transition z (leftStrand j) (leftStrand i) * framedX z (leftStrand i) (leftStrand j) +
      transition z (rightStrand j) (leftStrand i) * framedX z (leftStrand i) (rightStrand j)
  else if a = crossingRoot j then
    transitionInv z (rightStrand j) (rightStrand j) *
        (framedX z (rightStrand j) (rightStrand j) - framedX z (leftStrand j) (leftStrand j)) +
      transitionInv z (rightStrand j) (leftStrand j) * framedX z (leftStrand j) (rightStrand j)
  else if a = outerRoot h then transitionInv z (rightStrand j) (leftStrand i)
  else unitRow a z

end OblomkovRozansky
