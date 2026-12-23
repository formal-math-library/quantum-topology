/-
The toric code and the semion category as unitary modular categories.
-/
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.VecG.ToricModularData
import Canon.Lemmas.TensorCat.VecG.Unitary

/-!
# The toric code and the semion category are unitary modular

The abelian 3-cocycles of the toric code and of the semion have values of absolute value one
and non-degenerate pairings, so the two categories of graded vector spaces, with the conjugate
transpose, are unitary modular categories.

* `TensorCat.VecG.isUnitaryModular_toricCode`, `TensorCat.VecG.isUnitaryModular_semion`: the
  two instances.
* `TensorCat.VecG.semion_nondegenerate`: the pairing of the semion is non-degenerate.
-/

namespace TensorCat

namespace VecG

open groupCohomology groupCohomology.mulAbelianCocycles₃

/-- The abelian 3-cocycle of the toric code has values of absolute value one. -/
instance isUnitaryAbelianCocycle_toricCode : IsUnitaryAbelianCocycle ToricCode.cocycle where
  norm_assoc_eq_one _ _ _ := by
    change ‖((1 : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_one, norm_one]
  norm_braid_eq_one a b := by
    rw [toricCode_cocycle_apply]
    rcases Int.units_eq_one_or (ToricCode.sign (Multiplicative.toAdd a) (Multiplicative.toAdd b))
      with h | h <;> rw [h] <;> simp

/-- The toric code, with the conjugate transpose, is a unitary modular category. -/
instance isUnitaryModular_toricCode : IsUnitaryModular (VecG ℂ (toCocycle ToricCode.cocycle)) :=
  isUnitaryModular toricCode_cocycle_nondegenerate

/-- The abelian 3-cocycle of the semion has values of absolute value one. -/
instance isUnitaryAbelianCocycle_semion : IsUnitaryAbelianCocycle semion where
  norm_assoc_eq_one a b c := by
    change ‖((if a = genTwo ∧ b = genTwo ∧ c = genTwo then (-1 : ℂˣ) else 1 : ℂˣ) : ℂ)‖ = 1
    split_ifs <;> simp
  norm_braid_eq_one a b := by
    rw [semion_braid]
    split_ifs <;> simp [imagUnit]

/-- Only the trivial element has double braiding scalar `1` with every element of the group of
the semion. -/
theorem semion_nondegenerate (g : Multiplicative (ZMod 2))
    (hg : ∀ h, semion.1.2 g h * semion.1.2 h g = 1) : g = 1 := by
  rcases eq_one_or_eq_genTwo g with rfl | rfl
  · rfl
  · exfalso
    have h := hg genTwo
    rw [semion_braid, if_pos ⟨rfl, rfl⟩] at h
    have h2 := congrArg Units.val h
    simp [imagUnit] at h2
    norm_num at h2

/-- The semion category, with the conjugate transpose, is a unitary modular category. -/
instance isUnitaryModular_semion : IsUnitaryModular (VecG ℂ (toCocycle semion)) :=
  isUnitaryModular semion_nondegenerate

end VecG

end TensorCat
