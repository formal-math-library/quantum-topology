import Canon.Lemmas.SatakeTheory.Tori.Mates.IdempotentWords

/-!
# Invertible words

A word that is isomorphic to a product of words is a product.  A word acts by an equivalence if its
products with another word, in both orders, do so.

See more: Lurie, *Higher algebra*, Section 4.2.1.

## Main definitions and results

* `SatakeTheory.WordProduct.ofIso`: products up to isomorphism.
* `SatakeTheory.isEquivalence_act_of_products`: invertible words act by equivalences.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Functor SegalAction

noncomputable section

namespace SatakeTheory

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] {𝒜 : Type u₂} [Category.{v₂} 𝒜]
  {𝒳 : Type u₃} [Category.{v₃} 𝒳]
  {q : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜} {o : 𝒟} {T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop}

/-- A word that is isomorphic to a product is a product. -/
def WordProduct.ofIso {W W' W₁ W₂ : Word q o T} (P : WordProduct W W₁ W₂) (i : W ≅ W') :
    WordProduct W' W₁ W₂ where
  pair := P.pair
  cut := P.cut
  toProduct := P.toProduct ≫ i.hom
  cocartesian := by
    have := P.cocartesian
    have : IsIso i.hom.hom := ⟨i.inv.hom, congrArg WordHom.hom i.hom_inv_id,
      congrArg WordHom.hom i.inv_hom_id⟩
    have := IsStronglyCocartesian.of_isIso q (q.map i.hom.hom) i.hom.hom
    exact (q.map_comp P.toProduct.hom i.hom.hom) ▸ (inferInstance : q.IsStronglyCocartesian
      (q.map P.toProduct.hom ≫ q.map i.hom.hom) (P.toProduct.hom ≫ i.hom.hom))

/-- **Invertible words act by equivalences**: a word acts by an equivalence if its products with
another word, in both orders, do so. -/
theorem isEquivalence_act_of_products (hr : IsTensored q r o T) {V W A B : Word q o T}
    (P : WordProduct A V W) (Q : WordProduct B W V) [(act hr A).IsEquivalence]
    [(act hr B).IsEquivalence] : (act hr V).IsEquivalence := by
  have h₁ : (act hr W ⋙ act hr V).IsEquivalence := isEquivalence_of_iso (P.actIso hr)
  have h₂ : (act hr V ⋙ act hr W).IsEquivalence := isEquivalence_of_iso (Q.actIso hr)
  have := Faithful.of_comp (act hr V) (act hr W)
  have := Faithful.of_comp (act hr W) (act hr V)
  have := Full.of_comp_faithful (act hr V) (act hr W)
  have : (act hr V).EssSurj := ⟨fun x => ⟨_, ⟨(act hr W ⋙ act hr V).objObjPreimageIso x⟩⟩⟩
  exact { }

end SatakeTheory
