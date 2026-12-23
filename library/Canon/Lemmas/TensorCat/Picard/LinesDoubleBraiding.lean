/-
The double braidings of the two braidings of the lines of ℤ/3.
-/
import Canon.Lemmas.TensorCat.Picard.InversionExample
import Canon.Lemmas.TensorCat.Picard.InversionHom

/-!
# Double braidings of the lines of `ℤ/3`

* `TensorCat.InversionExample.doubleBraiding_single_ne_id`: with the braiding by a cube root of
  unity the double braiding of a non-trivial line is not the identity.
* `TensorCat.InversionHom.doubleBraiding_eq_id`: with the trivial braiding all are identities.
-/

noncomputable section

open CategoryTheory MonoidalCategory groupCohomology

namespace TensorCat

/-- The double braiding of a non-trivial line is not the identity. -/
theorem InversionExample.doubleBraiding_single_ne_id :
    (β_ (VecG.single ℂ (mulAbelianCocycles₃.toCocycle InversionExample.cocycle)
          (Multiplicative.ofAdd (1 : ZMod 3)))
        (VecG.single ℂ (mulAbelianCocycles₃.toCocycle InversionExample.cocycle)
          (Multiplicative.ofAdd (1 : ZMod 3)))).hom ≫
      (β_ (VecG.single ℂ (mulAbelianCocycles₃.toCocycle InversionExample.cocycle)
          (Multiplicative.ofAdd (1 : ZMod 3)))
        (VecG.single ℂ (mulAbelianCocycles₃.toCocycle InversionExample.cocycle)
          (Multiplicative.ofAdd (1 : ZMod 3)))).hom ≠ 𝟙 _ := by
  intro e
  rw [VecG.double_braiding_eq] at e
  have e' : InversionExample.character ((1 : ZMod 3) * 1) *
      InversionExample.character (1 * 1) = 1 :=
    Units.ext ((VecG.mono_refl_eq_id_iff _ _).1 e (PUnit.unit, PUnit.unit))
  rw [mul_one, ← AddChar.map_add_eq_mul, InversionExample.character, AddChar.zmodChar_apply,
    InversionExample.isPrimitiveRoot_root.pow_eq_one_iff_dvd] at e'
  revert e'
  decide

/-- The trivial braiding is symmetric. -/
theorem InversionHom.doubleBraiding_eq_id (X Y : InversionHom.Lines) :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  rw [VecG.double_braiding_eq]
  exact (VecG.mono_refl_eq_id_iff _ _).2 fun p => Units.ext_iff.1 (mul_one 1)

end TensorCat

end
