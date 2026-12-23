import Canon.Lemmas.BraidedDualizability.ProductExtension.Glue
import Canon.Lemmas.DeligneProduct.ProductFunctor
import Canon.Lemmas.FurtherTheory.RTDefect.MonoidalExtension
import Canon.Lemmas.ModularExtension.Relative.MonoidalIso
import Canon.TensorCat.DeligneProduct

/-!
# Braided functors out of a Deligne product

Let `P` be a Deligne product of the braided categories `C` and `D` by a functor `T` that is braided
for the product braiding. Braided functors `K : C ⥤ Z` and `L : D ⥤ Z` whose values centralize each
other extend to a braided functor `Φ : P ⥤ Z`, and `Φ (T (X, Y))` is `K X ⊗ L Y` as a monoidal
functor of the pair: `TensorCat.IsDeligneProduct.exists_extension_monoidallyIso`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct
open CategoryTheory.Functor (MonoidallyIso)

universe w v u₁ u₂ u₃ u₄

attribute [local instance] BraidedDualizability.ProductExtension.pairBraiding

namespace TensorCat

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]
  {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear k P]
  {Z : Type u₄} [Category.{v} Z] [Preadditive Z] [Linear k Z] [MonoidalCategory Z]
  [BraidedCategory Z] [MonoidalPreadditive Z] [MonoidalLinear k Z] [HasFiniteBiproducts Z]

/-- **Extension to the Deligne product.** Braided functors `K` and `L` on the factors whose values
centralize each other extend to a braided functor on the product. -/
theorem IsDeligneProduct.exists_extension_monoidallyIso {T : C × D ⥤ P} [T.Monoidal]
    (hT : IsDeligneProduct k T) (hb : IsProdBraided T) (K : C ⥤ Z) [K.Braided] [K.Additive]
    [K.Linear k] (L : D ⥤ Z) [L.Braided] [L.Additive] [L.Linear k]
    (h : ∀ X Y, Centralize (K.obj X) (L.obj Y)) :
    ∃ (Φ : P ⥤ Z) (_ : Φ.Braided), Φ.Additive ∧ Φ.Linear k ∧
      MonoidallyIso (T ⋙ Φ) (K.prod L ⋙ tensor Z) := by
  have := hT.hasFiniteBiproducts
  let _ : T.Braided := { braided := fun p q => hb p.1 q.1 p.2 q.2 }
  let _ : (K.prod L ⋙ tensor Z).Braided :=
    { braided := fun p q => isProdBraided_prod_comp_tensor K L h p.1 q.1 p.2 q.2 }
  have hS : FurtherTheory.RTDefect.IsBilinear k (K.prod L ⋙ tensor Z) := fun X X' Y Y' =>
    ⟨TensorProduct.lift ((tensorHomₗ k (K.obj X) (K.obj X') (L.obj Y) (L.obj Y')).compl₁₂
      (K.mapLinearMap k) (L.mapLinearMap k)), fun f g => TensorProduct.lift.tmul f g⟩
  obtain ⟨Φ, hΦ, hadd, hlin, e, he⟩ := hT.generates.exists_braided_extension (hS.isLinearOver hT)
  exact ⟨Φ, hΦ, hadd, hlin, e, he⟩

end TensorCat
