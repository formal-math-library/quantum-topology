import Canon.Other.Proofs.Category.DeligneProduct
import Canon.Other.Proofs.Lemmas.Category.RightExactLinear
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Deligne products and linear equivalences

A Deligne product followed by a linear equivalence of the target is a Deligne product.

See more: Deligne, *Catégories tannakiennes*, Section 5.
-/

open CategoryTheory Limits

namespace Canon

universe w

variable {k : Type w} [Field k]
  {C D P P' : Type w} [Category.{w} C] [Abelian C] [Linear k C] [Category.{w} D] [Abelian D]
  [Linear k D] [Category.{w} P] [Abelian P] [Linear k P] [Category.{w} P'] [Abelian P']
  [Linear k P']

/-- A Deligne product followed by a linear equivalence is a Deligne product. -/
theorem IsDeligneProduct.comp_equivalence {B : C ⥤ D ⥤ P} (h : IsDeligneProduct k B)
    (G : P ⥤ P') [G.IsEquivalence] (hG : IsRightExactLinear k G) :
    IsDeligneProduct k (B ⋙ (Functor.whiskeringRight D P P').obj G) where
  isRightExactBilinear :=
    ⟨fun X ↦ (h.isRightExactBilinear.rightExactLinear_left X).comp hG,
      fun Y ↦ ((h.isRightExactBilinear.rightExactLinear_right Y).comp hG).of_iso (Iso.refl _)⟩
  exists_iso A _ _ _ F hF := by
    obtain ⟨H, hH, ⟨α⟩⟩ := h.exists_iso A F hF
    let e := G.asEquivalence
    have : e.functor.Additive := hG.additive
    have : e.functor.Linear k := hG.linear
    have he : IsRightExactLinear k e.inverse := ⟨inferInstance, inferInstance, inferInstance⟩
    let i : G ⋙ e.inverse ⋙ H ≅ H := (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight e.unitIso.symm H ≪≫ H.leftUnitor
    exact ⟨e.inverse ⋙ H, he.comp hH,
      ⟨Functor.isoWhiskerLeft B ((Functor.whiskeringRight D P A).mapIso i) ≪≫ α⟩⟩
  map_bijective A _ _ _ H H' hH hH' :=
    (h.map_bijective A (G ⋙ H) (G ⋙ H') (hG.comp hH) (hG.comp hH')).comp
      ((Functor.FullyFaithful.ofFullyFaithful
        ((Functor.whiskeringLeft P P' A).obj G)).map_bijective H H')

end Canon
