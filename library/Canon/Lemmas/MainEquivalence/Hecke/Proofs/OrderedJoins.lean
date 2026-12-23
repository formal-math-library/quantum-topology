import Canon.Lemmas.MainEquivalence.Commutators.LabelledJoins
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.GraphColours

/-!
# Joining three sheaves

Let two sheaves have the same labels, and a third one these and further ones.  Their product is that
of the first sheaf with the product of the last two, and that of the product of the first two with
the last one.

## Main definitions

* `SatakeTheory.SheafColours.JoinsInOrder`: the colours of the two products agree.
-/

universe v₁ v₂ u₁ u₂ u

open CategoryTheory Opposite MonoidalCategory AlgebraicGeometry DerivedGeometry LanglandsStatement
  SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.SheafColours

open NewLabels FactorisationOperad SatakeTheory.MainEquivalence
open Functor.LaxMonoidal (μ)

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {𝒜 : Prestack k → Type u₂} [∀ A, Category.{v₂} (𝒜 A)] [∀ A, MonoidalCategory (𝒜 A)]
  [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜} {𝒳 : Type*} [Category* 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}}
  (K : SheafColours P F (labelledSpreads X W) (firstLabels X W) (secondLabels X W))

/-- **Three sheaves are joined in their order**, either the first two or the last two at first. -/
def JoinsInOrder : Prop := ∀ {r : ℕ} {Q : NewLabels.{u + 1} (r + 1)}
    {A V A₁ : 𝒜 ((labelledSpreads X W).obj (op ⟨r, Fin.elim0⟩))}
    {B B₁ D : 𝒜 ((labelledSpreads X W).obj (op ((forgetMarks (r + 1)).obj Q)))}
    {e₁ : A ⊗ V ≅ A₁} {e₂ : B ⊗ (F.map (graphSpread X W Q)).obj V ≅ B₁}
    {e₃ : B₁ ⊗ (F.map (graphSpread X W Q)).obj A ≅ D}
    {e₄ : B ⊗ (F.map (graphSpread X W Q)).obj A₁ ≅ D}
    (_ : e₂.hom ▷ _ ≫ e₃.hom = (α_ _ _ _).hom ≫ B ◁ (μ (F.map (graphSpread X W Q)) V A ≫
      (F.map (graphSpread X W Q)).map ((β_ V A).hom ≫ e₁.hom)) ≫ e₄.hom)
    -- the three colours
    {T : 𝒳} {a : T ⟶ (K.colour ⟨r, Fin.elim0⟩).obj A} {v : T ⟶ (K.colour ⟨r, Fin.elim0⟩).obj V}
    {b : T ⟶ (K.colour ((forgetMarks (r + 1)).obj Q)).obj B}
    (_ : P.IsStronglyCocartesian (positionMap (tripleColours r r Q.card) (0 : Fin 3)) a)
    (_ : P.IsStronglyCocartesian (positionMap (tripleColours r r Q.card) (1 : Fin 3)) v)
    (_ : P.IsStronglyCocartesian (positionMap (tripleColours r r Q.card) (2 : Fin 3)) b)
    -- the first two
    {T₁ : 𝒳} {a₁ : T₁ ⟶ _} {v₁ : T₁ ⟶ _}
    (ha₁ : P.IsStronglyCocartesian (keepLabels.app ((withFirst r).obj (allMarked r))) a₁)
    (hv₁ : P.IsStronglyCocartesian (keepFurther.app ((withFirst r).obj (allMarked r))) v₁)
    {p₁ : T ⟶ T₁} (_ : p₁ ≫ a₁ = a) (_ : p₁ ≫ v₁ = v)
    -- the last two
    {T₂ : 𝒳} {v₂ : T₂ ⟶ _} {b₂ : T₂ ⟶ _}
    (hv₂ : P.IsStronglyCocartesian (keepLabels.app ((withFirst r).obj Q)) v₂)
    (hb₂ : P.IsStronglyCocartesian (keepFurther.app ((withFirst r).obj Q)) b₂)
    {p₂ : T ⟶ T₂} (_ : p₂ ≫ v₂ = v) (_ : p₂ ≫ b₂ = b)
    -- the first one, and the last two joined
    {T₃ : 𝒳} {a₃ : T₃ ⟶ _} {b₃ : T₃ ⟶ _}
    (ha₃ : P.IsStronglyCocartesian (keepLabels.app ((withFirst r).obj Q)) a₃)
    (hb₃ : P.IsStronglyCocartesian (keepFurther.app ((withFirst r).obj Q)) b₃)
    {p₃ : T ⟶ T₃} (_ : p₃ ≫ a₃ = a) (_ : p₃ ≫ b₃ = p₂ ≫ K.join (graphColour F V B ≪≫ e₂) hv₂ hb₂)
    -- the first two joined, and the last one
    {T₄ : 𝒳} {a₄ : T₄ ⟶ _} {b₄ : T₄ ⟶ _}
    (ha₄ : P.IsStronglyCocartesian (keepLabels.app ((withFirst r).obj Q)) a₄)
    (hb₄ : P.IsStronglyCocartesian (keepFurther.app ((withFirst r).obj Q)) b₄)
    {p₄ : T ⟶ T₄} (_ : p₄ ≫ a₄ = p₁ ≫ K.inTurn ha₁ hv₁ ≫ (K.colour ⟨r, Fin.elim0⟩).map e₁.hom)
    (_ : p₄ ≫ b₄ = b),
    p₃ ≫ K.join (graphColour F A B₁ ≪≫ e₃) ha₃ hb₃ = p₄ ≫ K.join (graphColour F A₁ B ≪≫ e₄) ha₄ hb₄

end SatakeTheory.SheafColours

end
