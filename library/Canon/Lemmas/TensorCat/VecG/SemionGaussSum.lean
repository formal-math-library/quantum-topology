/-
The Gauss sums of the semion.
-/
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.VecG.TwistSum
import Canon.TensorCat.GaussSum

/-!
# The Gauss sums of the semion

The semion category `TensorCat.VecG ℂ (toCocycle TensorCat.VecG.semion)` has two simple
objects, of twists `1` and `i` and of dimension `1`.  The sums `∑ θ^(±1) d^2` over its classes
of simple objects are therefore `1 + i` and `1 - i`
(`TensorCat.VecG.gaussSumAux_semion`), with quotient `i`.
-/

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

open groupCohomology groupCohomology.mulAbelianCocycles₃

/-- The semion: the sum `∑ θ^ε d^2` over the classes of simple objects is `1 + i^ε`. -/
theorem gaussSumAux_semion (ε : ℤˣ) :
    gaussSumAux ℂ (twist semion) ε = 1 + Complex.I ^ (ε : ℤ) := by
  have huniv : (Finset.univ : Finset (Multiplicative (ZMod 2))) = {1, genTwo} := by decide
  rw [gaussSumAux, finsum_simpleClass_twist semion fun t d => t ^ (ε : ℤ) * d ^ 2, huniv,
    Finset.sum_pair one_ne_genTwo, semion_braid, semion_braid,
    if_neg (fun h => one_ne_genTwo h.1), if_pos ⟨rfl, rfl⟩]
  simp [imagUnit]

/-- The semion: the quotient of the sums `∑ θ d^2` and `∑ θ⁻¹ d^2` over the classes of simple
objects is `(1 + i) / (1 - i) = i`. -/
theorem gaussSumAux_semion_div :
    gaussSumAux ℂ (twist semion) 1 / gaussSumAux ℂ (twist semion) (-1) = Complex.I := by
  rw [gaussSumAux_semion, gaussSumAux_semion]
  simp only [Units.val_one, zpow_one, Units.val_neg, zpow_neg, Complex.inv_I]
  have h : (1 : ℂ) + -Complex.I ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    simp at h1
  rw [div_eq_iff h]
  ring_nf
  rw [Complex.I_sq]
  ring

end VecG

end TensorCat
