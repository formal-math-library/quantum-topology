/-
The vector representation of quantum `sl₃` at `q = 2` by explicit rational matrices.
-/
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.Sl3VectorModule

/-!
# The vector representation of `U_q(𝔰𝔩₃)` at `q = 2`

The vector representation of the quantum group of type `A₂` over the rational numbers at
`q = 2`, with the values on the generators written as explicit matrices, and the compatibility
of algebra maps with the evaluation of a free algebra on four families of symbols.  Both serve
to compute, in a representation, elements of a quantized enveloping algebra that are given as
values of words in the generators.

## Main statements

* `QuantumGroup.map_lift_sumElim`: an algebra map after the evaluation at four families is the
  evaluation at their images.
* `QuantumGroup.Sl3Vector.exists_algHom_two`: the vector representation at `q = 2`.
-/

namespace QuantumGroup

/-- An algebra map applied to the value of an element of the free algebra at four families of
elements is the value at the images of the four families. -/
theorem map_lift_sumElim {I k B B' : Type*} [CommRing k] [Ring B] [Algebra k B] [Ring B']
    [Algebra k B'] (φ : B →ₐ[k] B') (e f g ginv : I → B) (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) :
    φ (FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv))) x) =
      FreeAlgebra.lift k (Sum.elim (fun i => φ (e i))
        (Sum.elim (fun i => φ (f i)) (Sum.elim (fun i => φ (g i)) (fun i => φ (ginv i))))) x := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine FreeAlgebra.hom_ext (funext fun y => ?_)
  rcases y with i | i | i | i <;> simp

namespace Sl3Vector

open Finsupp

/-- The vector representation of `U_q(𝔰𝔩₃)` over the rational numbers at `q = 2`: an algebra map
to the matrices of size three that sends `E_0`, `E_1` and `F_0`, `F_1` to the matrix units above
and below the diagonal, and `K_0`, `K_1` and their inverses to the diagonal matrices with
entries `2, 1/2, 1` and `1, 2, 1/2` and their inverses. -/
theorem exists_algHom_two :
    ∃ φ : Uq ℚ (Units.mk0 2 two_ne_zero) (RootDatum.rootLattice (CartanDatum.typeA 2)) →ₐ[ℚ]
        Matrix (Fin 3) (Fin 3) ℚ,
      (fun i => φ (Uq.E ℚ (Units.mk0 2 two_ne_zero)
          (RootDatum.rootLattice (CartanDatum.typeA 2)) i)) =
        ![!![0, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 1; 0, 0, 0]] ∧
      (fun i => φ (Uq.F ℚ (Units.mk0 2 two_ne_zero)
          (RootDatum.rootLattice (CartanDatum.typeA 2)) i)) =
        ![!![0, 0, 0; 1, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 0; 0, 1, 0]] ∧
      (fun i => φ (Uq.K ℚ (Units.mk0 2 two_ne_zero)
          (RootDatum.rootLattice (CartanDatum.typeA 2)) (single i 1))) =
        ![!![2, 0, 0; 0, 1 / 2, 0; 0, 0, 1], !![1, 0, 0; 0, 2, 0; 0, 0, 1 / 2]] ∧
      (fun i => φ (Uq.K ℚ (Units.mk0 2 two_ne_zero)
          (RootDatum.rootLattice (CartanDatum.typeA 2)) (single i (-1)))) =
        ![!![1 / 2, 0, 0; 0, 2, 0; 0, 0, 1], !![1, 0, 0; 0, 1 / 2, 0; 0, 0, 2]] := by
  let q2 : ℚˣ := Units.mk0 2 two_ne_zero
  have hinv : ((q2⁻¹ : ℚˣ) : ℚ) = 1 / 2 := by
    rw [Units.val_inv_eq_inv_val, Units.val_mk0]
    norm_num
  have hq : (q2 : ℚ) - ((q2⁻¹ : ℚˣ) : ℚ) ≠ 0 := by
    rw [hinv, Units.val_mk0]
    norm_num
  have hK : ∀ i : Fin 2, rep q2 hq (Uq.K ℚ q2 _ (single i (-1))) = Kinv q2 i := by
    intro i
    have h1 := Uq.K_mul_K (k := ℚ) (q := q2)
      (R := RootDatum.rootLattice (CartanDatum.typeA 2)) (single i (-1)) (single i 1)
    rw [← single_add, neg_add_cancel, single_zero, Uq.K_zero] at h1
    have h2 := congrArg (rep q2 hq) h1
    rw [map_mul, map_one, rep_K] at h2
    calc rep q2 hq (Uq.K ℚ q2 _ (single i (-1)))
        = rep q2 hq (Uq.K ℚ q2 _ (single i (-1))) * (K q2 i * Kinv q2 i) := by
            rw [K_mul_Kinv, mul_one]
      _ = Kinv q2 i := by rw [← mul_assoc, h2, one_mul]
  refine ⟨rep q2 hq, ?_, ?_, ?_, ?_⟩
  · funext i
    rw [rep_E]
    rfl
  · funext i
    rw [rep_F]
    rfl
  · funext i
    rw [rep_K]
    fin_cases i <;> simp [K, hinv, q2]
  · funext i
    rw [hK]
    fin_cases i <;> simp [Kinv, hinv, q2]

end Sl3Vector

end QuantumGroup
