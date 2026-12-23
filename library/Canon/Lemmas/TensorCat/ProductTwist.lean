/-
The twist of a Deligne product is determined by the twists of the factors.
-/
import Canon.Lemmas.TensorCat.DeligneCharge

/-!
# The twist of a Deligne product

Every object of a Deligne product is a direct summand of a sum of objects `X ⊠ Y`. So the rule
`θ_{X ⊠ Y} = θ_X ⊠ θ_Y` determines an automorphism of the identity functor.

* `TensorCat.IsProdTwist.iff_eq`
-/

open CategoryTheory

universe w v u₁ u₂ u₃

namespace TensorCat

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] {T : C × D ⥤ E}

/-- `TensorCat.IsProdTwist` determines the twist of a Deligne product: of all automorphisms of its
identity functor one alone is the product of `θ` and `θ'`. There is one by
`TensorCat.IsDeligneProduct.exists_isProdTwist`. -/
theorem IsProdTwist.iff_eq {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {θE ζ : 𝟭 E ≅ 𝟭 E}
    (h : IsProdTwist T θ θ' θE) (hT : IsDeligneProduct k T) :
    IsProdTwist T θ θ' ζ ↔ ζ = θE :=
  ⟨fun hζ => Iso.ext (hT.natTrans_ext fun X Y => (hζ X Y).trans (h X Y).symm), fun e => e ▸ h⟩

end TensorCat
