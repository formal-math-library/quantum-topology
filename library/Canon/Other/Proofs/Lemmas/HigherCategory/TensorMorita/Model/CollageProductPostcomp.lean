import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.CompEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageHom
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Level

/-!
# Products of collages followed by morphisms of collages

A product of collages followed by a morphism out of its target is a product, and one of Deligne
products if the first is and the morphism consists of equivalences.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory

namespace Canon

universe w

variable {k : Type w} [Field k] {P : Type} [Preorder P] {A B C C' : Collage k P}

namespace CollageProduct

variable (Φ : CollageProduct A B C) (G : CollageHom C C')

/-- The bifunctors of a product followed by a morphism of collages act by its functors. -/
theorem bimap_whiskeringRight {i j : P} (h : i ≤ j) {X X' : A.Cell i j h} (f : X ⟶ X')
    {Y Y' : B.Cell i j h} (g : Y ⟶ Y') :
    bimap (Φ.functor i j h ⋙ (Functor.whiskeringRight _ _ _).obj (G.app i j h)) f g =
      (G.app i j h).map (Φ.map h f g) :=
  ((G.app i j h).map_comp _ _).symm

/-- A product followed by a morphism of collages. -/
def postcomp : CollageProduct A B C' where
  functor i j h := Φ.functor i j h ⋙ (Functor.whiskeringRight _ _ _).obj (G.app i j h)
  rightExactLinear_left i j h X :=
    (Φ.rightExactLinear_left i j h X).comp (G.rightExactLinear i j h)
  rightExactLinear_right i j h Y :=
    ((Φ.rightExactLinear_right i j h Y).comp (G.rightExactLinear i j h)).of_iso (Iso.refl _)
  interchange {i j l} h h' X Y X' Y' :=
    G.μ h h' (Φ.obj h X Y) (Φ.obj h' X' Y') ≪≫
      (G.app i l (h.trans h')).mapIso (Φ.interchange h h' X Y X' Y')
  unitIso i := G.ε i ≪≫ (G.app i i le_rfl).mapIso (Φ.unitIso i)
  interchange_naturality {i j l} h h' {X₁ X₂} f {Y₁ Y₂} g {X₁' X₂'} f' {Y₁' Y₂'} g' := by
    rw [bimap_whiskeringRight, bimap_whiskeringRight, bimap_whiskeringRight]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, ← Functor.map_comp]
    rw [← Φ.interchange_naturality, Functor.map_comp]
    exact (reassoc_of% G.μ_naturality h h' (Φ.map h f g) (Φ.map h' f' g')) _
  interchange_assoc {i j l p} h h' h'' X Y X' Y' X'' Y'' := by
    rw [bimap_whiskeringRight]
    simp only [Functor.comp_obj, Functor.whiskeringRight_obj_obj, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc, Functor.map_comp, Collage.mulRight_comp_assoc]
    rw [reassoc_of% G.μ_naturality_left (h.trans h') h'' (Φ.interchange h h' X Y X' Y').hom,
      ← Functor.map_comp, ← Functor.map_comp, Φ.interchange_assoc]
    simp only [Functor.map_comp]
    rw [reassoc_of%
      G.μ_naturality_right h (h'.trans h'') _ (Φ.interchange h' h'' X' Y' X'' Y'').hom]
    exact (reassoc_of% G.μ_assoc h h' h'' (Φ.obj h X Y) (Φ.obj h' X' Y')
      (Φ.obj h'' X'' Y'')) _
  interchange_lu {i j} h X Y := by
    rw [bimap_whiskeringRight]
    simp only [Functor.comp_obj, Functor.whiskeringRight_obj_obj, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc, Collage.mulRight_comp_assoc]
    rw [reassoc_of% G.μ_naturality_left le_rfl h (Φ.unitIso i).hom, ← Functor.map_comp,
      ← Functor.map_comp, Φ.interchange_lu]
    exact G.μ_lu h (Φ.obj h X Y)
  interchange_ru {i j} h X Y := by
    rw [bimap_whiskeringRight]
    simp only [Functor.comp_obj, Functor.whiskeringRight_obj_obj, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc, Functor.map_comp]
    rw [reassoc_of% G.μ_naturality_right h le_rfl _ (Φ.unitIso j).hom, ← Functor.map_comp,
      ← Functor.map_comp, Φ.interchange_ru]
    exact G.μ_ru h (Φ.obj h X Y)

/-- A Deligne product followed by an equivalence of collages is a Deligne product. -/
theorem isDeligneProduct_postcomp {i j : P} {h : i ≤ j}
    (hΦ : IsDeligneProduct k (Φ.functor i j h)) (hG : (G.app i j h).IsEquivalence) :
    IsDeligneProduct k ((Φ.postcomp G).functor i j h) :=
  hΦ.comp_equivalence (G.app i j h) (G.rightExactLinear i j h)

end CollageProduct

end Canon

end
