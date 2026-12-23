import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.BimoduleCode

/-!
# The code of a regular bimodule category

A right exact linear monoidal functor is a bimodule functor between regular bimodule categories,
the target restricted along it, so the code of a finite tensor category, as a bimodule category
over itself, is equivalent to the code of the regular bimodule category.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe w v u v₁ v₂ u₁ u₂

attribute [local instance] BimoduleCategory.regular

/-- A right exact linear monoidal functor, as a bimodule functor out of the regular bimodule
category into the restriction of the regular one. -/
def BimoduleFunctor.regularMap {k : Type w} [CommRing k]
    {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] [Preadditive A] [Linear k A]
    [MonoidalPreadditive A] [MonoidalLinear k A]
    [∀ X : A, PreservesFiniteColimits (tensorLeft X)]
    [∀ X : A, PreservesFiniteColimits (tensorRight X)]
    {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C]
    [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
    [∀ X : C, PreservesFiniteColimits (tensorRight X)]
    (J : A ⥤ C) [J.Monoidal] (hJ : IsRightExactLinear k J) :
    letI := restrictLeftAction J C
    letI := restrictRightAction J C
    letI := BimoduleCategory.restrict (M := C) J J hJ hJ
    BimoduleFunctor k A A A C :=
  letI := restrictLeftAction J C
  letI := restrictRightAction J C
  letI := BimoduleCategory.restrict (M := C) J J hJ hJ
  { toFunctor := J
    rightExactLinear := hJ
    leftLinear := leftLinearOfIso (fun a x ↦ Functor.Monoidal.μIso J a x)
      (fun f x ↦ μ_natural_left J f x) (fun a _ _ f ↦ μ_natural_right J a f)
      (fun a a' x ↦ by
        change μ J (a ⊗ a') x ≫ J.map (α_ a a' x).hom =
          (δ J a a' ▷ J.obj x ≫ (α_ (J.obj a) (J.obj a') (J.obj x)).hom) ≫
            J.obj a ◁ μ J a' x ≫ μ J a (a' ⊗ x)
        rw [Category.assoc, ← Functor.LaxMonoidal.associativity, ← comp_whiskerRight_assoc,
          Functor.Monoidal.δ_μ, id_whiskerRight, Category.id_comp])
      (fun x ↦ by
        change η J ▷ J.obj x ≫ (λ_ (J.obj x)).hom = μ J (𝟙_ A) x ≫ J.map (λ_ x).hom
        rw [Functor.LaxMonoidal.left_unitality, ← comp_whiskerRight_assoc,
          Functor.Monoidal.η_ε, id_whiskerRight, Category.id_comp])
    rightLinear := rightLinearOfIso (fun x a ↦ Functor.Monoidal.μIso J x a)
      (fun x _ _ f ↦ μ_natural_right J x f) (fun f a ↦ μ_natural_left J f a)
      (fun x a a' ↦ by
        change μ J x (a ⊗ a') ≫ J.map (α_ x a a').inv =
          (J.obj x ◁ δ J a a' ≫ (α_ (J.obj x) (J.obj a) (J.obj a')).inv) ≫
            μ J x a ▷ J.obj a' ≫ μ J (x ⊗ a) a'
        rw [Category.assoc, ← Functor.LaxMonoidal.associativity_inv, ← whiskerLeft_comp_assoc,
          Functor.Monoidal.δ_μ, MonoidalCategory.whiskerLeft_id, Category.id_comp])
      (fun x ↦ by
        change J.obj x ◁ η J ≫ (ρ_ (J.obj x)).hom = μ J x (𝟙_ A) ≫ J.map (ρ_ x).hom
        rw [Functor.LaxMonoidal.right_unitality, ← whiskerLeft_comp_assoc,
          Functor.Monoidal.η_ε, MonoidalCategory.whiskerLeft_id, Category.id_comp])
    μ_middle := fun a x b ↦ Functor.LaxMonoidal.associativity (F := J) a x b }

namespace FiniteTensorCat

variable {k : Type w} [Field k] (S : FiniteTensorCat.{w, v, u} k)

/-- The code of a finite tensor category, encoded in that of its regular bimodule category. -/
def encodeRegular :
    BimoduleFunctor k S.code.Obj S.code.Obj S.code.Obj (regularBimodule k S).code.Obj :=
  let G : BimoduleFunctor k S.code.Obj S.code.Obj S.code.Obj (regularBimodule k S).carrier :=
    BimoduleFunctor.regularMap S.decode S.isRightExactLinear_decode
  G.comp (regularBimodule k S).encode

instance : S.encodeRegular.toFunctor.IsEquivalence :=
  @Functor.isEquivalence_trans _ _ _ _ _ _ S.decode
    (regularBimodule k S).codeEquivalence.inverse inferInstance
    (regularBimodule k S).codeEquivalence.isEquivalence_inverse

end FiniteTensorCat

end Canon

end
