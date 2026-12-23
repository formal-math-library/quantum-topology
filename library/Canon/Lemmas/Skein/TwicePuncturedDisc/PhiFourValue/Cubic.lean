/-
A relation of two curves of the once-punctured torus which cross once.
-/
import Canon.Lemmas.Skein.Punctured.RelatorSign

/-!
# A relation of two curves of the once-punctured torus

## Main results

* `Skein.Punctured.slopeClass_cubic`: a curve and the square of a curve which crosses it once.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

/-- **The cubic relation of two curves which cross once.**  In the skein algebra of the
once-punctured torus the classes `x` and `z` of the curves of slopes `(0, 1)` and `(1, 1)` satisfy
`x² z + z x² + (A² - A⁻²)² z = (A² + A⁻²) x z x`. -/
theorem slopeClass_cubic {o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus}
    (hp : o'.Preserves Surface.torusOrientation
      (Subtype.val : Surface.puncturedTorus → Circle × Circle)) {R : Type*} [CommRing R] (A : Rˣ) :
    slopeClass o' R A (0, 1) * (slopeClass o' R A (0, 1) * slopeClass o' R A (1, 1)) +
        slopeClass o' R A (1, 1) * slopeClass o' R A (0, 1) * slopeClass o' R A (0, 1) +
        ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2 • slopeClass o' R A (1, 1) =
      ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) •
        (slopeClass o' R A (0, 1) * slopeClass o' R A (1, 1) * slopeClass o' R A (0, 1)) := by
  have hneg : ∀ n : ℤ, slopeClass o' R A (-1, n) = slopeClass o' R A (1, -n) := fun n => by
    simpa using slopeClass_neg o' R A (u := (1, -n)) isCoprime_one_left
  -- the products of the first curve with the curves of slopes `(1, k)`
  have hleft : ∀ k : ℤ, slopeClass o' R A (0, 1) * slopeClass o' R A (1, k) =
      (A : R) • slopeClass o' R A (1, k - 1) +
        ((A⁻¹ : Rˣ) : R) • slopeClass o' R A (1, k + 1) := fun k => by
    have h := slopeClass_mul_slopeClass_of_preserves R A hp (u := (0, 1)) (v := (-1, -k))
      (by norm_num)
    simpa [hneg, sub_eq_add_neg, add_comm] using h
  have hright : ∀ k : ℤ, slopeClass o' R A (1, k) * slopeClass o' R A (0, 1) =
      (A : R) • slopeClass o' R A (1, k + 1) +
        ((A⁻¹ : Rˣ) : R) • slopeClass o' R A (1, k - 1) := fun k => by
    simpa using slopeClass_mul_slopeClass_of_preserves R A hp (u := (1, k)) (v := (0, 1))
      (by norm_num)
  have hAB : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  rw [hleft, hright, mul_add, add_mul, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
    smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, hleft, hleft, hright, hright]
  simp only [sub_self, zero_add, add_sub_cancel_right]
  match_scalars
  · linear_combination (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) * hAB
  · linear_combination (-4 * (A : R) * ((A⁻¹ : Rˣ) : R)) * hAB
  · linear_combination (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) * hAB

end Skein.Punctured
