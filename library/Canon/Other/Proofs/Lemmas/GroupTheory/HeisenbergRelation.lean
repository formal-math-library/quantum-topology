import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.Standard
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# A surface relation in a Heisenberg group

In the Heisenberg group of a commutative ring a commutator is central, with the determinant of
the two projections as its coordinate. So a homomorphism to it from a group in which
`∏ [aᵢ, bᵢ] = 1` makes the sum of these determinants vanish.

## Main definitions

* `Canon.HeisenbergTriple`: the Heisenberg group of a commutative ring.

## Main results

* `Canon.HeisenbergTriple.sum_det_eq_zero`
-/

noncomputable section

open scoped commutatorElement

namespace Canon

/-- A triple of elements, multiplied as in the Heisenberg group:
`(x, y, z) (x', y', z') = (x + x', y + y', z + z' + x y')`. -/
@[ext]
structure HeisenbergTriple (R : Type*) where
  /-- The first projection. -/
  x : R
  /-- The second projection. -/
  y : R
  /-- The central coordinate. -/
  z : R

namespace HeisenbergTriple

variable {R : Type*} [CommRing R]

instance : Mul (HeisenbergTriple R) :=
  ⟨fun p q => ⟨p.x + q.x, p.y + q.y, p.z + q.z + p.x * q.y⟩⟩
instance : One (HeisenbergTriple R) := ⟨⟨0, 0, 0⟩⟩
instance : Inv (HeisenbergTriple R) := ⟨fun p => ⟨-p.x, -p.y, -p.z + p.x * p.y⟩⟩

@[simp] theorem mul_x (p q : HeisenbergTriple R) : (p * q).x = p.x + q.x := rfl
@[simp] theorem mul_y (p q : HeisenbergTriple R) : (p * q).y = p.y + q.y := rfl
@[simp] theorem mul_z (p q : HeisenbergTriple R) : (p * q).z = p.z + q.z + p.x * q.y := rfl
@[simp] theorem one_x : (1 : HeisenbergTriple R).x = 0 := rfl
@[simp] theorem one_y : (1 : HeisenbergTriple R).y = 0 := rfl
@[simp] theorem one_z : (1 : HeisenbergTriple R).z = 0 := rfl
@[simp] theorem inv_x (p : HeisenbergTriple R) : p⁻¹.x = -p.x := rfl
@[simp] theorem inv_y (p : HeisenbergTriple R) : p⁻¹.y = -p.y := rfl
@[simp] theorem inv_z (p : HeisenbergTriple R) : p⁻¹.z = -p.z + p.x * p.y := rfl

instance : Group (HeisenbergTriple R) where
  mul_assoc p q r := by ext <;> simp <;> ring
  one_mul p := by ext <;> simp
  mul_one p := by ext <;> simp
  inv_mul_cancel p := by ext <;> simp

/-- A commutator is central, with the determinant of the projections as coordinate. -/
theorem commutator_eq (p q : HeisenbergTriple R) : ⁅p, q⁆ = ⟨0, 0, p.x * q.y - p.y * q.x⟩ := by
  ext <;> simp [commutatorElement_def]
  ring

private theorem prod_central : ∀ l : List R,
    (l.map fun c => (⟨0, 0, c⟩ : HeisenbergTriple R)).prod = ⟨0, 0, l.sum⟩
  | [] => rfl
  | c :: l => by
    rw [List.map_cons, List.prod_cons, prod_central l, List.sum_cons]
    ext <;> simp

/-- A homomorphism to the Heisenberg group makes the determinants over the pairs of a surface
relation sum to zero. -/
theorem sum_det_eq_zero {G : Type*} [Group G] {n : ℕ} (φ : G →* HeisenbergTriple R)
    (w : Fin n × Fin 2 → G)
    (h : FreeGroup.lift w (SurfaceWord.orientableWord n) = 1) :
    ∑ i, ((φ (w (i, 0))).x * (φ (w (i, 1))).y - (φ (w (i, 1))).x * (φ (w (i, 0))).y) = 0 := by
  have hφ := congrArg φ h
  rw [map_one, SurfaceWord.orientableWord, map_list_prod, map_list_prod, List.map_ofFn,
    List.map_ofFn] at hφ
  have hprod : (fun i : Fin n => (⟨0, 0, (φ (w (i, 0))).x * (φ (w (i, 1))).y -
      (φ (w (i, 0))).y * (φ (w (i, 1))).x⟩ : HeisenbergTriple R)) = φ ∘ FreeGroup.lift w ∘
        fun i => ⁅FreeGroup.of (i, (0 : Fin 2)), FreeGroup.of (i, (1 : Fin 2))⁆ := by
    funext i
    simp [map_commutatorElement, commutator_eq]
  rw [← hprod] at hφ
  have hz := prod_central (List.ofFn fun i : Fin n =>
    (φ (w (i, 0))).x * (φ (w (i, 1))).y - (φ (w (i, 0))).y * (φ (w (i, 1))).x)
  rw [List.map_ofFn] at hz
  have h0 := congrArg HeisenbergTriple.z (hφ.symm.trans hz)
  simp only [one_z, List.sum_ofFn] at h0
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h0.symm
  ring

end HeisenbergTriple

end Canon

end
