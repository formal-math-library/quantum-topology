/-
Polynomial values of words at tuples of square matrices.
-/
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Values of words with adjugates in place of inverses

A word in free generators has, at a tuple of square matrices over a commutative ring, a value in
which every inverse letter is read as the adjugate.  It is polynomial in the entries and commutes
with ring homomorphisms, and at multiples of invertible matrices it is a multiple of the value of
the word in the general linear group.

## Main results

* `LowDimensionalTopology.SUnKernel.map_adjWord`: compatibility with ring homomorphisms.
* `LowDimensionalTopology.SUnKernel.exists_adjWord_eq_smul`: the value at multiples of invertible matrices.
-/

open Matrix

namespace LowDimensionalTopology.SUnKernel

variable {ι κ R S : Type*} [DecidableEq ι] [Fintype κ] [DecidableEq κ] [CommRing R] [CommRing S]

/-- The value of a word at a tuple of matrices, inverse letters read as adjugates. -/
def adjWord (Z : ι → Matrix κ κ R) (w : FreeGroup ι) : Matrix κ κ R :=
  (w.toWord.map fun p => cond p.2 (Z p.1) (Z p.1).adjugate).prod

/-- The value of a word commutes with maps of rings. -/
theorem map_adjWord (f : R →+* S) (Z : ι → Matrix κ κ R) (w : FreeGroup ι) :
    (adjWord Z w).map f = adjWord (fun i => (Z i).map f) w := by
  change f.mapMatrix _ = _
  rw [adjWord, adjWord, map_list_prod, List.map_map]
  congr 2
  funext p
  obtain ⟨i, b⟩ := p
  cases b
  · exact RingHom.map_adjugate f (Z i)
  · rfl

variable {k : Type*} [Field k]

/-- At multiples of invertible matrices the value of a word is a non-zero multiple of its value in
the general linear group. -/
theorem exists_adjWord_eq_smul {Z : ι → Matrix κ κ k} (u : ι → GL κ k) (a : ι → k)
    (ha : ∀ i, a i ≠ 0) (hZ : ∀ i, Z i = a i • (u i : Matrix κ κ k)) (w : FreeGroup ι) :
    ∃ c : k, c ≠ 0 ∧ adjWord Z w = c • (FreeGroup.lift u w : GL κ k).1 := by
  conv in FreeGroup.lift u w => rw [← FreeGroup.mk_toWord (x := w)]
  rw [FreeGroup.lift_mk, adjWord]
  induction w.toWord with
  | nil => exact ⟨1, one_ne_zero, by simp⟩
  | cons p L ih =>
    obtain ⟨c, hc, e⟩ := ih
    obtain ⟨i, b⟩ := p
    simp only [List.map_cons, List.prod_cons, Units.val_mul, e]
    cases b
    · refine ⟨a i ^ (Fintype.card κ - 1) * (u i).1.det * c,
        mul_ne_zero (mul_ne_zero (pow_ne_zero _ (ha i)) ?_) hc, ?_⟩
      · exact ((Matrix.isUnit_iff_isUnit_det _).1 (u i).isUnit).ne_zero
      · have h : (u i).1.adjugate = (u i).1.det • (((u i)⁻¹ : GL κ k) : Matrix κ κ k) := by
          have := congrArg (fun N => (((u i)⁻¹ : GL κ k) : Matrix κ κ k) * N)
            (Matrix.mul_adjugate (u i).1)
          simpa [← mul_assoc, ← Units.val_mul] using this
        simp [hZ, Matrix.adjugate_smul, h, smul_smul]
        congr 1
        exact mul_comm _ _
    · refine ⟨a i * c, mul_ne_zero (ha i) hc, ?_⟩
      simp [hZ, smul_smul, mul_comm]

/-- At invertible matrices the value of a word is a non-zero multiple of its value in the
general linear group. -/
theorem exists_adjWord_eq_smul_units (u : ι → GL κ k) (w : FreeGroup ι) :
    ∃ c : k, c ≠ 0 ∧
      adjWord (fun i => (u i : Matrix κ κ k)) w = c • (FreeGroup.lift u w : GL κ k).1 :=
  exists_adjWord_eq_smul u (fun _ => 1) (fun _ => one_ne_zero) (fun _ => (one_smul _ _).symm) w

end LowDimensionalTopology.SUnKernel
