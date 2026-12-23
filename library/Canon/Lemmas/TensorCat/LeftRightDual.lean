/-
Left and right duals of simple objects of a multifusion category.
-/
import Canon.Lemmas.Semisimple.Fusion
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SemisimpleHom
import Canon.Lemmas.TensorCat.SimpleDual

/-!
# The two duals of a simple object of a multifusion category are isomorphic

In a semisimple multitensor category, in particular in a multifusion category, a right dual
`Y` and a left dual `Z` of a simple object `X` are isomorphic
(`TensorCat.IsMultitensor.nonempty_iso_of_exactPairing`,
`TensorCat.IsMultifusion.nonempty_iso_of_exactPairing`). The coevaluation
`𝟙 ⟶ X ⊗ Y` is not zero, so by semisimplicity there is a nonzero morphism `X ⊗ Y ⟶ 𝟙`;
by the duality between `Z` and `X` it corresponds to a nonzero morphism `Y ⟶ Z` of simple
objects, an isomorphism by Schur's lemma.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- In a semisimple multitensor category, a right dual `Y` and a left dual `Z` of a simple
object `X` are isomorphic. -/
theorem IsMultitensor.nonempty_iso_of_exactPairing [IsMultitensor k C] [IsSemisimple C]
    (X Y Z : C) [Simple X] [ExactPairing X Y] [ExactPairing Z X] : Nonempty (Y ≅ Z) := by
  let := IsLocallyFinite.toAbelian k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hη : η_ X Y ≠ 0 := Semisimple.coevaluation_ne_zero X Y (id_nonzero X)
  obtain ⟨g, hg⟩ := IsSemisimpleObject.exists_ne_zero_symm (exists_bicone_simple k (𝟙_ C))
    (exists_bicone_simple k (X ⊗ Y)) hη
  have hφ : Semisimple.tensorLeftHomLinearEquiv (k := k) Y Z X (𝟙_ C) g ≫ (ρ_ Z).hom ≠ 0 := by
    intro h0
    apply hg
    apply (Semisimple.tensorLeftHomLinearEquiv (k := k) Y Z X (𝟙_ C)).injective
    rw [map_zero, ← cancel_mono (ρ_ Z).hom, h0, zero_comp]
  have := IsMultitensor.simple_of_exactPairing k X Y
  have := IsMultitensor.simple_of_exactPairing_right k Z X
  have := isIso_of_hom_simple hφ
  exact ⟨asIso (Semisimple.tensorLeftHomLinearEquiv (k := k) Y Z X (𝟙_ C) g ≫ (ρ_ Z).hom)⟩

/-- In a multifusion category, a right dual `Y` and a left dual `Z` of a simple object `X`
are isomorphic. -/
theorem IsMultifusion.nonempty_iso_of_exactPairing [IsMultifusion k C] (X Y Z : C) [Simple X]
    [ExactPairing X Y] [ExactPairing Z X] : Nonempty (Y ≅ Z) :=
  IsMultitensor.nonempty_iso_of_exactPairing k X Y Z

end TensorCat
