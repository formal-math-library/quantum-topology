import Canon.Lemmas.TensorCat.Centralizer
import Canon.Lemmas.TensorCat.ThickMonoidal

/-!
# Centralizers are fusion subcategories

In a braided monoidal category whose tensor product is additive, the centralizer of any
class of objects contains the unit object and is closed under tensor products, direct sums
and retracts, so it is a fusion subcategory. The Müger centre is the centralizer of the
class of all objects.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C]

/-- The centralizer of a class of objects of a braided monoidal preadditive category is a
fusion subcategory. -/
instance isThickMonoidal_centralizer (P : ObjectProperty C) :
    IsThickMonoidal (centralizer P) where
  prop_unit := centralizer_unit P
  prop_tensor _ _ h₁ h₂ := centralizer_tensor h₁ h₂
  of_retract r h := centralizer_of_retract r h
  prop_biprod b hb hX hY := by
    have h := centralizer_of_isBilimit (P := P) (b.toBiconeIsBilimit.symm hb)
      (fun j => by rcases j with _ | _ <;> assumption)
    exact h

/-- The Müger centre of a braided monoidal preadditive category is a fusion subcategory. -/
instance isThickMonoidal_mugerCenter : IsThickMonoidal (mugerCenter C) :=
  isThickMonoidal_centralizer ⊤

end TensorCat
