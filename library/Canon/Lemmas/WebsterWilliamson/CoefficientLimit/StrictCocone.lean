import Canon.Lemmas.ComplementaryLemmas.DirectedPseudoColimit.Criterion
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-!
# Strict cocones of categories

A system of categories whose transition functors compose strictly is a diagram in the sense of
bicategories, and a strict cocone of it is a cocone.

## Main definition

* `WebsterWilliamson.strictCocone F t h`: the cocone.
-/

open CategoryTheory Bicategory Published2 ComplementaryLemmas.DirectedPseudoColimit
open scoped Pseudofunctor.StrongTrans

noncomputable section

universe w

namespace WebsterWilliamson

variable {I B : Type*} [Category* I] [Bicategory B] [Strict B] {a b c D : B}

theorem eqToHom_comp_whiskerLeft {t : a ⟶ D} {f : a ⟶ a} (h : f = 𝟙 a) (h' : f ≫ t = t ≫ 𝟙 D) :
    eqToHom h' ≫ t ◁ 𝟙 (𝟙 D) = eqToHom h ▷ t ≫ (λ_ t).hom ≫ (ρ_ t).inv := by
  subst h
  simp [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso]

theorem eqToHom_comp_whiskerLeft_leftUnitor {t : a ⟶ D} {t' : b ⟶ D} {t'' : c ⟶ D} {f : a ⟶ b}
    {g : b ⟶ c} {k : a ⟶ c} (h : k = f ≫ g) (h₁ : k ≫ t'' = t ≫ 𝟙 D) (h₂ : f ≫ t' = t ≫ 𝟙 D)
    (h₃ : g ≫ t'' = t' ≫ 𝟙 D) : eqToHom h₁ ≫ t ◁ (λ_ (𝟙 D)).inv =
      eqToHom h ▷ t'' ≫ (α_ f g t'').hom ≫ f ◁ eqToHom h₃ ≫ (α_ f t' (𝟙 D)).inv ≫
        eqToHom h₂ ▷ 𝟙 D ≫ (α_ t (𝟙 D) (𝟙 D)).hom := by
  subst h
  simp [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso, Strict.associator_eqToIso]

/-- A strict cocone of a system in a strict bicategory. -/
def strictCocone (F : I ⥤ B) (t : ∀ i, F.obj i ⟶ D)
    (h : ∀ ⦃i j : I⦄ (f : i ⟶ j), F.map f ≫ t j = t i ≫ 𝟙 D) :
    F.toPseudofunctor' ⟶ Bicolimit.constant (LocallyDiscrete I) D where
  app i := t i.as
  naturality f := eqToIso (h f.as)
  naturality_naturality {_ _ f _} η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
    have key {a b : B} {t : a ⟶ D} {t' : b ⟶ D} {f : a ⟶ b} (h : f ≫ t' = t ≫ 𝟙 D) :
        𝟙 f ▷ t' ≫ eqToHom h = eqToHom h ≫ t ◁ 𝟙 (𝟙 D) := by simp
    exact key (h f.as)
  naturality_id i := eqToHom_comp_whiskerLeft (F.map_id i.as) (h _)
  naturality_comp f g :=
    eqToHom_comp_whiskerLeft_leftUnitor (F.map_comp f.as g.as) (h _) (h _) (h _)

theorem legIso_strictCocone_hom_app {I : Type w} [Preorder I] (F : I ⥤ Cat.{w, w}) {D : Cat.{w, w}}
    (t : ∀ i, F.obj i ⟶ D) (h : ∀ ⦃i j : I⦄ (f : i ⟶ j), F.map f ≫ t j = t i ≫ 𝟙 D) {i j : I}
    (hij : i ≤ j) (x : F.obj i) : (legIso (strictCocone F t h) hij).hom.app x =
      eqToHom congr(($(h (homOfLE hij))).toFunctor.obj x) :=
  Cat.eqToHom_app _ _ _ x

end WebsterWilliamson
