import Canon.Lemmas.MainEquivalence.OpenCell.Minors

/-!
# Coefficients of the attractor

Let `c` be the matrix of a representation with a basis of weight vectors of a torus.  Points of the
attractor of a cocharacter do not lower its values on the weights.

## Main results

* `MainEquivalence.pointHom_of_attractor`
-/

universe u

open HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic
open Multiplicative (ofAdd)

namespace MainEquivalence

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {n : ℕ} {c : Fin n → Fin n → H} {χ : Fin n → X}
  (hc : FDComod.IsComatrix (k := k) c)
  (hχ : ∀ i j, φ (c i j) = if i = j then AddMonoidAlgebra.single (χ i) 1 else 0)

include hc hχ

/-- The coefficients are homogeneous for the conjugation action of the torus. -/
theorem comatrix_mem_grading (i j : Fin n) : c i j ∈ (innerAction φ).grading (χ i - χ j) := by
  let M (g : Points k H (AddMonoidAlgebra H X)) := (Matrix.of c).map g.val.ofConv
  have hM (g h) : M (g * h) = M g * M h := map_comatrix_convMul hc g.val h.val
  let t := torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) (AddMonoidAlgebra.of H X)
  have ht : M t = Matrix.diagonal fun i => AddMonoidAlgebra.single (χ i) 1 := by
    refine Matrix.ext fun i j => ?_
    change Points.toAlgHom (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X)
      (AddMonoidAlgebra.of H X)) (c i j) = _
    rw [torusPoint, Points.toAlgHom_ofAlgHom, AlgHom.comp_apply, BialgHom.coe_toAlgHom, hχ,
      Matrix.diagonal_apply]
    split_ifs <;> simp
  have ht' : M t⁻¹ = Matrix.diagonal fun i => AddMonoidAlgebra.single (-χ i) 1 := by
    refine left_inv_eq_right_inv (a := M t) ?_ ?_
    · rw [← hM, inv_mul_cancel]
      exact map_comatrix_convOne hc
    · rw [ht, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      exact congrArg Matrix.diagonal (funext fun i => by
        rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one, AddMonoidAlgebra.one_def])
  rw [CharacterAction.mem_grading]
  change M (t * CharacterAction.genericPoint * t⁻¹) i j = _
  rw [hM, hM, ht, ht', Matrix.mul_diagonal, Matrix.diagonal_mul]
  change AddMonoidAlgebra.single (χ i) (1 : H) * AddMonoidAlgebra.single 0 (c i j) *
    AddMonoidAlgebra.single (-χ j) 1 = _
  rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, add_zero, one_mul,
    mul_one, sub_eq_add_neg]

/-- **Points of the attractor** do not lower the weights. -/
theorem pointHom_of_attractor {ν : X →+ ℤ} {B : Type u} [CommRing B] [Algebra k B] {i j : Fin n}
    {g : Points k H B} :
    ((∀ a ∈ attractorIdeal (innerAction φ) ν, pointHom g a = 0) → ν (χ i) < ν (χ j) →
      pointHom g (c i j) = 0) ∧
    ((∀ a ∈ unipotentIdeal (innerAction φ) (-ν), pointHom g a = 0) → ν (χ j) ≤ ν (χ i) →
      pointHom g (c i j) = if i = j then 1 else 0) := by
  refine ⟨fun hg h => pointHom_eq_zero_of_neg (innerAction φ) ν hg (by rw [map_sub]; omega)
    (comatrix_mem_grading hc hχ i j), fun hg h => ?_⟩
  rw [← levelIdeal_one] at hg
  refine ((forall_levelIdeal_iff (innerAction φ) (-ν) 1 g).1 hg _ (by
    rw [AddMonoidHom.neg_apply, map_sub]; push_cast; omega) _
      (comatrix_mem_grading hc hχ i j)).trans ?_
  rw [pointHom_one, hc.2]
  split_ifs <;> simp

end MainEquivalence
