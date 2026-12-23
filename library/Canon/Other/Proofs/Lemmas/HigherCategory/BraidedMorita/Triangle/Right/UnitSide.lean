import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Triangle.Right.UnitTranslation
import Canon.Other.Proofs.HigherCategory.BraidedMorita.AlgebraAdjunction

/-!
# The unit side of the second triangle

For a pairing of `C` with `D`, let `T` be the composite of `D`, `C` and `D`, formed in the two
orders and matched by associativity. In a horizontal composite of the identity of `D` with the
unit, acting on the pair of units by the outer copy of `D` and by `C` is pairing the unit of `D`
with the image of `D` in `C`, respectively with `C` itself.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon.CentralAlgebra.MopPairing

universe w

attribute [local instance] endofunctorMonoidalCategory CenteredBimodule.outerRightAction
  CenteredBimodule.outerLeftAction

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, w, w + 1} k}
  {C : CentralAlgebra A B} {D T : CentralAlgebra B A} (h : MopPairing C D)
  {P : CentralAlgebra A A} {Q : CentralAlgebra B B}
  {γP : CentralAlgebraComposition C D P} {γQ : CentralAlgebraComposition D C Q}
  {γT : CentralAlgebraComposition Q D T} {γT' : CentralAlgebraComposition D P T}
  {r : CentralAlgebraComposition D (CentralAlgebra.id A) D}
  (G : P.carrier ⥤ CocontinuousLinearFunctor k C.carrier C.carrier) [G.Monoidal]
  (α : γP.proj ⋙ G ≅ h.pairAction) [NatTrans.IsMonoidal α.hom]
  (hG : ∀ m, IsCocontinuousLinear k ((rightEndofunctor G).flip.obj m))

/-- The images of the last algebra in the two composites correspond by associativity. -/
theorem nonempty_inclRight_assoc (hassoc : CentralAlgebraComposition.AreAssociated γQ γT γP γT') :
    Nonempty (inclRight Q.carrier D.carrier ⋙ γT.proj ≅
      (inclRight C.carrier D.carrier ⋙ γP.proj) ⋙ inclRight D.carrier P.carrier ⋙ γT'.proj) := by
  obtain ⟨a, ha⟩ := hassoc
  exact ⟨NatIso.ofComponents (fun d ↦ γT.proj.mapIso
    (Iso.prod (Functor.Monoidal.εIso γQ.proj) (Iso.refl d)) ≪≫ a (𝟙_ _) (𝟙_ _) d) fun {x y} g ↦ by
    have hn := ha.naturality (𝟙 (𝟙_ D.carrier)) (𝟙 (𝟙_ C.carrier)) g
    change γT.proj.map (𝟙 (𝟙_ Q.carrier) ×ₘ g) ≫
        γT.proj.map (ε γQ.proj ×ₘ 𝟙 y) ≫ (a (𝟙_ _) (𝟙_ _) y).hom =
      (γT.proj.map (ε γQ.proj ×ₘ 𝟙 x) ≫ (a (𝟙_ _) (𝟙_ _) x).hom) ≫
        γT'.proj.map (𝟙 (𝟙_ D.carrier) ×ₘ γP.proj.map (𝟙 (𝟙_ C.carrier) ×ₘ g))
    rw [Category.assoc, ← hn, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
    congr 2
    ext <;> simp⟩

/-- The images of the middle algebra in the two composites correspond by associativity. -/
theorem nonempty_inclLeft_assoc (hassoc : CentralAlgebraComposition.AreAssociated γQ γT γP γT') :
    Nonempty ((inclRight D.carrier C.carrier ⋙ γQ.proj) ⋙ inclLeft Q.carrier D.carrier ⋙ γT.proj ≅
      (inclLeft C.carrier D.carrier ⋙ γP.proj) ⋙ inclRight D.carrier P.carrier ⋙ γT'.proj) := by
  obtain ⟨a, ha⟩ := hassoc
  exact ⟨NatIso.ofComponents (fun c ↦ a (𝟙_ _) c (𝟙_ _)) fun {x y} g ↦ by
    exact ha.naturality (𝟙 (𝟙_ D.carrier)) g (𝟙 (𝟙_ D.carrier))⟩

omit [NatTrans.IsMonoidal α.hom] in
include α in
/-- The images of `D` move the unit of `C` to their images under the pairing. -/
theorem nonempty_unit_inclRight :
    letI := actionOfMonoidalFunctorToEndofunctor (rightEndofunctor G)
    Nonempty ((inclRight C.carrier D.carrier ⋙ γP.proj) ⋙
        MonoidalRightAction.actionLeft P.carrier (𝟙_ C.carrier) ≅
      h.functor ⋙ unmopFunctor C.carrier) :=
  letI := actionOfMonoidalFunctorToEndofunctor (rightEndofunctor G)
  ⟨NatIso.ofComponents (fun d ↦
    ((ObjectProperty.ι _).mapIso (α.app (𝟙_ C.carrier, d))).app (𝟙_ C.carrier) ≪≫
      ρ_ _ ≪≫ ρ_ (h.functor.obj d).unmop) fun {x y} g ↦ by
    have hn := congrArg (fun t ↦ t.hom.app (𝟙_ C.carrier))
      (α.hom.naturality (𝟙 (𝟙_ C.carrier) ×ₘ g))
    have key : ∀ {X₀ X₁ X₂ : C.carrier} (u : X₀ ⟶ (X₁ ⊗ 𝟙_ C.carrier) ⊗ 𝟙_ C.carrier)
        (f : X₁ ⟶ X₂),
        (u ≫ (f ▷ 𝟙_ C.carrier ⊗ₘ 𝟙 (𝟙_ C.carrier))) ≫ (ρ_ _).hom ≫ (ρ_ _).hom =
          (u ≫ (ρ_ _).hom ≫ (ρ_ _).hom) ≫ f := by
      intros
      simp
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hn)).trans
      (key ((α.hom.app (𝟙_ C.carrier, x)).hom.app (𝟙_ C.carrier)) (h.functor.map g).unmop)⟩

variable {DU : CenteredBimodule D T}
  (nU : HorizontalComposition r γT' D.identityBimodule (h.unit G α hG) DU)

/-- Acting on the pair of units by the image of the composite acts on the second unit. -/
theorem nonempty_generator_inclRight :
    letI := actionOfMonoidalFunctorToEndofunctor (rightEndofunctor G)
    Nonempty (inclRight D.carrier P.carrier ⋙ γT'.proj ⋙ MonoidalRightAction.actionLeft T.carrier
        ((nU.toFunctor.obj (𝟙_ D.carrier)).obj (𝟙_ C.carrier)) ≅
      MonoidalRightAction.actionLeft P.carrier (𝟙_ C.carrier) ⋙
        nU.toFunctor.obj (𝟙_ D.carrier)) :=
  letI := actionOfMonoidalFunctorToEndofunctor (rightEndofunctor G)
  let l : 𝟙_ D.carrier ⊗ 𝟙_ D.carrier ≅ 𝟙_ D.carrier := λ_ (𝟙_ D.carrier)
  ⟨NatIso.ofComponents (fun p ↦ nU.rightIso (𝟙_ D.carrier) (𝟙_ C.carrier) (𝟙_ D.carrier, p) ≪≫
    (nU.toFunctor.mapIso l).app _) fun {x y} g ↦ by
    have hn := nU.rightIso_naturality (𝟙 (𝟙_ D.carrier)) (𝟙 (𝟙_ C.carrier))
      (𝟙 (𝟙_ D.carrier) ×ₘ g)
    erw [nU.toFunctor.map_id, NatTrans.id_app, (nU.toFunctor.obj _).map_id, Category.comp_id,
      MonoidalRightAction.id_actionHom, MonoidalRightAction.id_actionHom,
      MonoidalRightAction.id_actionHom, MonoidalRightAction.actionHomRight_id,
      nU.toFunctor.map_id, NatTrans.id_app, Category.id_comp] at hn
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        ((nU.toFunctor.map l.hom).naturality _)).trans
        (Category.assoc _ _ _).symm)))⟩

/-- Acting on the generator by the images of `D` gives its pairing with the image in `C`. -/
theorem nonempty_rightGenerator_inclRight
    (hassoc : CentralAlgebraComposition.AreAssociated γQ γT γP γT') :
    Nonempty (inclRight Q.carrier D.carrier ⋙ γT.proj ⋙ MonoidalRightAction.actionLeft T.carrier
        ((nU.toFunctor.obj (𝟙_ D.carrier)).obj (𝟙_ C.carrier)) ≅
      (h.functor ⋙ unmopFunctor C.carrier) ⋙ nU.toFunctor.obj (𝟙_ D.carrier)) := by
  let := actionOfMonoidalFunctorToEndofunctor (rightEndofunctor G)
  obtain ⟨a⟩ := nonempty_inclRight_assoc hassoc
  obtain ⟨b⟩ := h.nonempty_generator_inclRight G α hG nU
  obtain ⟨e⟩ := h.nonempty_unit_inclRight G α
  exact ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight a _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ b ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e _⟩

/-- The pairing with `C` is acting on the generator by the images of `C` in the first composite. -/
theorem nonempty_rightGenerator_inclLeft
    (hassoc : CentralAlgebraComposition.AreAssociated γQ γT γP γT') :
    Nonempty ((inclRight D.carrier C.carrier ⋙ γQ.proj) ⋙ inclLeft Q.carrier D.carrier ⋙ γT.proj ⋙
        MonoidalRightAction.actionLeft T.carrier
          ((nU.toFunctor.obj (𝟙_ D.carrier)).obj (𝟙_ C.carrier)) ≅
      nU.toFunctor.obj (𝟙_ D.carrier)) := by
  let := actionOfMonoidalFunctorToEndofunctor (rightEndofunctor G)
  obtain ⟨a⟩ := nonempty_inclLeft_assoc hassoc
  obtain ⟨b⟩ := h.nonempty_generator_inclRight G α hG nU
  let e : (inclLeft C.carrier D.carrier ⋙ γP.proj) ⋙
      MonoidalRightAction.actionLeft P.carrier (𝟙_ C.carrier) ≅ 𝟭 C.carrier :=
    NatIso.ofComponents (fun c ↦ h.translateIso G α (𝟙_ C.carrier) c ≪≫ λ_ c) fun {x y} g ↦ by
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (h.translateIso_naturality_right G α (𝟙_ C.carrier) g)).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (leftUnitor_naturality g)).trans
            (Category.assoc _ _ _).symm)))
  exact ⟨Functor.isoWhiskerLeft _ (Functor.associator _ _ _).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight a _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ b ≪≫
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e _ ≪≫ Functor.leftUnitor _⟩

end Canon.CentralAlgebra.MopPairing
