/-
Functors as transformations of constant pseudofunctors.
-/
import Canon.CategoryTheory.Bicategory.Biequivalence
import Canon.Lemmas.Tricategory.UnitPseudofunctor
import Mathlib.CategoryTheory.Category.Cat

/-!
# Functors as transformations of constant pseudofunctors

A functor is a transformation between the constant pseudofunctors at its two categories. It is a
pseudonatural equivalence when it is an equivalence of categories.

## Main definitions

* `StatementNotions.constantTrans f`: a 1-morphism as a transformation of constant pseudofunctors.
-/

universe w v u

noncomputable section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace StatementNotions

/-- A 1-morphism as a transformation of constant pseudofunctors. -/
def constantTrans {B : Type u} [Bicategory.{w, v} B] {x y : B} (f : x ⟶ y) :
    Pseudofunctor.constPt x ⟶ Pseudofunctor.constPt y where
  app _ := f
  naturality _ := λ_ f ≪≫ (ρ_ f).symm
  naturality_naturality _ := by
    change 𝟙 (𝟙 x) ▷ f ≫ (λ_ f ≪≫ (ρ_ f).symm).hom = (λ_ f ≪≫ (ρ_ f).symm).hom ≫ f ◁ 𝟙 (𝟙 y)
    simp
  naturality_id _ := by
    change (λ_ f ≪≫ (ρ_ f).symm).hom ≫ f ◁ 𝟙 (𝟙 y) = 𝟙 (𝟙 x) ▷ f ≫ (λ_ f).hom ≫ (ρ_ f).inv
    simp
  naturality_comp _ _ := by
    change (λ_ f ≪≫ (ρ_ f).symm).hom ≫ f ◁ (ρ_ (𝟙 y)).inv = (ρ_ (𝟙 x)).inv ▷ f ≫
      (α_ (𝟙 x) (𝟙 x) f).hom ≫ 𝟙 x ◁ (λ_ f ≪≫ (ρ_ f).symm).hom ≫ (α_ (𝟙 x) f (𝟙 y)).inv ≫
        (λ_ f ≪≫ (ρ_ f).symm).hom ▷ 𝟙 y ≫ (α_ f (𝟙 y) (𝟙 y)).hom
    simp only [Iso.trans_hom, Iso.symm_hom]
    bicategory

/-- A functor is a pseudonatural equivalence if and only if it is an equivalence of categories. -/
theorem isPseudonaturalEquivalence_constantTrans_iff {X Y : Type u} [Category.{v} X]
    [Category.{v} Y] (f : X ⥤ Y) :
    Pseudofunctor.StrongTrans.IsPseudonaturalEquivalence (constantTrans f.toCatHom) ↔
      f.IsEquivalence := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := h ⟨⟨⟨⟩⟩⟩
    obtain rfl : e.hom.toFunctor = f := congrArg Cat.Hom.toFunctor he
    exact (CategoryTheory.Equivalence.mk e.hom.toFunctor e.inv.toFunctor
      (Cat.Hom.toNatIso e.unit) (Cat.Hom.toNatIso e.counit)).isEquivalence_functor
  · intro h _
    exact ⟨.mkOfAdjointifyCounit (f := f.toCatHom) (g := f.inv.toCatHom)
      (Cat.Hom.isoMk f.asEquivalence.unitIso) (Cat.Hom.isoMk f.asEquivalence.counitIso), rfl⟩

end StatementNotions
