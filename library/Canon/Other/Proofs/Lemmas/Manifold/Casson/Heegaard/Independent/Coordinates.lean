import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.WordDegree.Quaternion
import Canon.Other.Proofs.Lemmas.Manifold.Casson.WordDifferential
import Mathlib.Data.Matrix.Block

/-!
# Coordinates for the equation of a meeting

A meeting of two maps on tuples in genus `g` is a zero of a square system once one has divided by
conjugation. Its unknowns are two tuples of `g` quaternions, `2g` scalars and a vector of three
coordinates, multiplying the normals of the representations of the surface; its equations are `2g`
quaternions and `2g` scalars. Conjugation acts on both by the rotations of the quaternions and of
the vector.

## Main definitions

* `Canon.CassonHeegaard.Unknown`, `Canon.CassonHeegaard.Equation`
* `Canon.CassonHeegaard.systemAct`, `Canon.CassonHeegaard.systemEqAct`
* `Canon.CassonHeegaard.systemOrbit`, `Canon.CassonHeegaard.systemDomain`
-/

noncomputable section

open Matrix Quaternion
open scoped Quaternion

namespace Canon.CassonHeegaard

variable {g : ℕ}

/-- The unknowns: two tuples of quaternions, one scalar for each slot of the surface and a vector
of three coordinates. -/
abbrev Unknown (g : ℕ) : Type := ((Fin g ⊕ Fin g) × Fin 4) ⊕ ((Fin g × Fin 2) ⊕ Fin 3)

/-- The equations: one quaternion for each slot of the surface and one scalar for each member of
the two tuples. -/
abbrev Equation (g : ℕ) : Type := ((Fin g × Fin 2) × Fin 4) ⊕ (Fin g ⊕ Fin g)

/-- The four coordinates of a quaternion. -/
def quatCoords : ℍ[ℝ] ≃ₗ[ℝ] Fin 4 → ℝ where
  toFun q := ![q.re, q.imI, q.imJ, q.imK]
  invFun v := ⟨v 0, v 1, v 2, v 3⟩
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c q := by ext i; fin_cases i <;> simp
  left_inv q := by ext <;> simp
  right_inv v := by ext i; fin_cases i <;> simp

theorem quatCoords_apply (q : ℍ[ℝ]) : quatCoords q = ![q.re, q.imI, q.imJ, q.imK] := rfl

theorem quatCoords_symm_apply (v : Fin 4 → ℝ) : quatCoords.symm v = ⟨v 0, v 1, v 2, v 3⟩ := rfl

/-- A member of the two tuples of quaternions of a vector of unknowns. -/
def member (i : Fin g ⊕ Fin g) : (Unknown g → ℝ) →ₗ[ℝ] ℍ[ℝ] where
  toFun z := quatCoords.symm fun r => z (Sum.inl (i, r))
  map_add' z z' := by rw [← map_add]; rfl
  map_smul' c z := by rw [RingHom.id_apply, ← map_smul]; rfl

/-- The scalar of a slot. -/
def scale (z : Unknown g → ℝ) (j : Fin g × Fin 2) : ℝ := z (Sum.inr (Sum.inl j))

/-- The vector multiplying the normals. -/
def multiplier (z : Unknown g → ℝ) : Fin 3 → ℝ := fun l => z (Sum.inr (Sum.inr l))

/-- Conjugation of quaternions by an element of `SU(2)`. -/
def rotateQuaternion (k : SUTwoGroup) : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
  LinearMap.mulLeft ℝ (toQuaternion k) ∘ₗ LinearMap.mulRight ℝ (star (toQuaternion k))

/-- Conjugation of quaternions in their four coordinates. -/
def rotateMatrix (k : SUTwoGroup) : Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix'
    (quatCoords.toLinearMap ∘ₗ rotateQuaternion k ∘ₗ quatCoords.symm.toLinearMap)

/-- One matrix in each block of a product. -/
def repeatBlock (ι : Type*) [DecidableEq ι] {m : Type*} (A : Matrix m m ℝ) :
    Matrix (ι × m) (ι × m) ℝ :=
  Matrix.of fun p q => if p.1 = q.1 then A p.2 q.2 else 0

/-- Conjugation of the unknowns. -/
def systemAct (g : ℕ) (k : SUTwoGroup) : Matrix (Unknown g) (Unknown g) ℝ :=
  fromBlocks (repeatBlock (Fin g ⊕ Fin g) (rotateMatrix k)) 0 0 (fromBlocks 1 0 0 (adMatrix k))

/-- Conjugation of the equations. -/
def systemEqAct (g : ℕ) (k : SUTwoGroup) : Matrix (Equation g) (Equation g) ℝ :=
  fromBlocks (repeatBlock (Fin g × Fin 2) (rotateMatrix k)) 0 0 1

theorem toQuaternion_inv (k : SUTwoGroup) : toQuaternion k⁻¹ = star (toQuaternion k) := by
  rw [toQuaternion_apply, toQuaternion_apply, coe_inv]
  obtain ⟨h11, h10⟩ := CharacterVariety.suTwo_apply k
  ext <;> simp [matrixQuaternion, Matrix.star_apply, h10]

theorem rotateQuaternion_apply (k : SUTwoGroup) (q : ℍ[ℝ]) :
    rotateQuaternion k q = toQuaternion k * q * star (toQuaternion k) := by
  simp [rotateQuaternion, mul_assoc]

theorem rotateMatrix_mulVec (k : SUTwoGroup) (q : ℍ[ℝ]) :
    rotateMatrix k *ᵥ quatCoords q = quatCoords (rotateQuaternion k q) := by
  simp [rotateMatrix, LinearMap.toMatrix'_mulVec]

theorem repeatBlock_mulVec {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]
    (A : Matrix m m ℝ) (v : ι × m → ℝ) (i : ι) (r : m) :
    (repeatBlock ι A *ᵥ v) (i, r) = (A *ᵥ fun s => v (i, s)) r := by
  simp only [repeatBlock, mulVec, dotProduct, of_apply, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp

/-- Conjugation rotates the quaternions. -/
@[simp]
theorem member_systemAct (k : SUTwoGroup) (i : Fin g ⊕ Fin g) (z : Unknown g → ℝ) :
    member i (systemAct g k *ᵥ z) = toQuaternion k * member i z * star (toQuaternion k) := by
  rw [← rotateQuaternion_apply, ← LinearEquiv.symm_apply_apply quatCoords
    (rotateQuaternion k (member i z)), ← rotateMatrix_mulVec]
  refine congrArg quatCoords.symm (funext fun r => ?_)
  simp [systemAct, fromBlocks_mulVec, repeatBlock_mulVec, member, Function.comp_def]

/-- Conjugation keeps the scalars. -/
@[simp]
theorem scale_systemAct (k : SUTwoGroup) (z : Unknown g → ℝ) :
    scale (systemAct g k *ᵥ z) = scale z := by
  funext j
  simp [systemAct, fromBlocks_mulVec, scale]

/-- Conjugation rotates the vector multiplying the normals. -/
@[simp]
theorem multiplier_systemAct (k : SUTwoGroup) (z : Unknown g → ℝ) :
    multiplier (systemAct g k *ᵥ z) = adMatrix k *ᵥ multiplier z := by
  funext l
  simp [systemAct, fromBlocks_mulVec, multiplier, Function.comp_def]
  rfl

/-- Conjugation of the equations rotates the quaternions and keeps the scalars. -/
theorem systemEqAct_mulVec (k : SUTwoGroup) (E : Fin g × Fin 2 → ℍ[ℝ]) (s : Fin g ⊕ Fin g → ℝ) :
    systemEqAct g k *ᵥ Sum.elim (fun p => quatCoords (E p.1) p.2) s =
      Sum.elim (fun p => quatCoords (toQuaternion k * E p.1 * star (toQuaternion k)) p.2) s := by
  funext i
  rcases i with ⟨j, r⟩ | i
  · simp [systemEqAct, fromBlocks_mulVec, repeatBlock_mulVec, ← rotateQuaternion_apply,
      ← rotateMatrix_mulVec]
  · simp [systemEqAct, fromBlocks_mulVec]

/-- The velocities of the unknowns under conjugation along the quaternion units. -/
def systemOrbit (z : Unknown g → ℝ) : Matrix (Unknown g) (Fin 3) ℝ :=
  Matrix.of fun i l =>
    let e : ℍ[ℝ] := imQuaternion (Pi.single l 1)
    match i with
    | Sum.inl (i, r) => quatCoords (e * member i z - member i z * e) r
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr m) =>
      imCoords (e * imQuaternion (multiplier z) - imQuaternion (multiplier z) * e) m

/-- The unknowns whose quaternions do not vanish and of which either tuple has two members that do
not commute. -/
def systemDomain (g : ℕ) : Set (Unknown g → ℝ) :=
  {z | (∀ i, member i z ≠ 0) ∧
    (∃ i j, member (Sum.inl i) z * member (Sum.inl j) z ≠
      member (Sum.inl j) z * member (Sum.inl i) z) ∧
    ∃ i j, member (Sum.inr i) z * member (Sum.inr j) z ≠
      member (Sum.inr j) z * member (Sum.inr i) z}

/-- The surface slots as the members of two tuples. -/
def slotSum (g : ℕ) : Fin g × Fin 2 ≃ Fin g ⊕ Fin g where
  toFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  invFun := Sum.elim (fun i => (i, 0)) fun i => (i, 1)
  left_inv := by rintro ⟨i, b⟩; fin_cases b <;> simp
  right_inv := by rintro (i | i) <;> simp

/-- The order in which the equations, completed by three rows, are read as unknowns. -/
def systemFrame (g : ℕ) : Equation g ⊕ Fin 3 ≃ Unknown g :=
  (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr
    ((slotSum g).prodCongr (Equiv.refl _)) (Equiv.sumCongr (slotSum g).symm (Equiv.refl _)))

end Canon.CassonHeegaard

end
