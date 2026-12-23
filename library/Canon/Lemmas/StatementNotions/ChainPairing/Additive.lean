/-
The tensor product of chain complexes is additive.
-/
import Canon.Lemmas.FieldTheoryResults.BlobAction.Pairing
import Mathlib.Algebra.Homology.Additive
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The tensor product of chain complexes is additive

## Main results

* `StatementNotions.ChainPairing.monoidalPreadditive`: tensoring with a complex is additive on chain
  maps.
-/

open CategoryTheory MonoidalCategory FieldTheoryResults.BlobAction

universe u

noncomputable section

namespace StatementNotions.ChainPairing

variable {R : Type u} [CommRing R]

/-- Tensoring with a complex is additive on chain maps. -/
theorem monoidalPreadditive : MonoidalPreadditive (ChainComplex (ModuleCat.{u} R) ℕ) where
  whiskerLeft_zero {X Y Z} := pairing_ext fun h x y => by
    have e := pairing_whiskerLeft (X := X) (0 : Y ⟶ Z) (𝟙 _) h x y
    rw [Category.comp_id] at e
    exact e.trans (map_zero _)
  zero_whiskerRight {X Y Z} := pairing_ext fun h x y => by
    have e := pairing_tensorHom (0 : Y ⟶ Z) (𝟙 X) (𝟙 _) h x y
    rw [Category.comp_id, tensorHom_id] at e
    exact e.trans (by rw [HomologicalComplex.zero_f]; exact LinearMap.map_zero₂ _ _)
  whiskerLeft_add {X Y Z} f g := pairing_ext fun h x y => by
    have e (f : Y ⟶ Z) := pairing_whiskerLeft (X := X) f (𝟙 _) h x y
    simp only [Category.comp_id] at e
    exact (e (f + g)).trans ((map_add _ _ _).trans (congrArg₂ (· + ·) (e f) (e g)).symm)
  add_whiskerRight {X Y Z} f g := pairing_ext fun h x y => by
    have e (f : Y ⟶ Z) := pairing_tensorHom f (𝟙 X) (𝟙 _) h x y
    simp only [Category.comp_id, tensorHom_id] at e
    exact (e (f + g)).trans ((LinearMap.map_add₂ _ _ _ _).trans
      (congrArg₂ (· + ·) (e f) (e g)).symm)

end StatementNotions.ChainPairing

end
