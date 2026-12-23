import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Monoidal
import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear.Endofunctors
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Multiplying from both sides

A tensor category acts on itself from both sides: the pair of `c` and `mop e` sends `x` to
`(e ⊗ x) ⊗ c`. This is a monoidal functor from pairs of `C` and `Cᴹᵒᵖ` to cocontinuous linear
endofunctors of `C`, and read in the other order, from pairs of `Cᴹᵒᵖ` and `C` to their opposite.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

attribute [local instance] endofunctorMonoidalCategory

namespace TensorCat

variable {k : Type w} [CommRing k] (C : TensorCat.{w, v, u} k)

/-- Multiplication by `c` on the right and by `e` on the left, as a cocontinuous linear
endofunctor. -/
def twoSidedObj (e c : C.carrier) : CocontinuousLinearFunctor k C.carrier C.carrier :=
  ⟨tensorLeft e ⋙ tensorRight c,
    (C.isCocontinuousLinear_tensorLeft e).comp (C.isCocontinuousLinear_tensorRight c)⟩

/-- Pairs of `C` and `Cᴹᵒᵖ` act on `C` from the right by multiplication from both sides. -/
def twoSidedTensor :
    C.carrier × C.carrierᴹᵒᵖ ⥤ CocontinuousLinearFunctor k C.carrier C.carrier where
  obj p := C.twoSidedObj p.2.unmop p.1
  map {p q} f := ObjectProperty.homMk
    { app := fun x ↦ (f.2.unmop ▷ x) ⊗ₘ f.1
      naturality := fun x y g ↦ by
        change (p.2.unmop ◁ g) ▷ p.1 ≫ ((f.2.unmop ▷ y) ⊗ₘ f.1) =
          ((f.2.unmop ▷ x) ⊗ₘ f.1) ≫ (q.2.unmop ◁ g) ▷ q.1
        simp only [tensorHom_def, Category.assoc]
        rw [← comp_whiskerRight_assoc, whisker_exchange, comp_whiskerRight_assoc,
          whisker_exchange] }
  map_id p := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x ↦ by
    simp [twoSidedObj]))
  map_comp f g := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x ↦ by
    exact (congrArg (· ⊗ₘ (f.1 ≫ g.1)) (comp_whiskerRight f.2.unmop g.2.unmop x)).trans
      (tensorHom_comp_tensorHom _ _ _ _).symm))

/-- Multiplication from both sides is monoidal. -/
instance twoSidedTensorMonoidal : C.twoSidedTensor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := ObjectProperty.isoMk _ (NatIso.ofComponents
        (fun x ↦ (λ_ x).symm ≪≫ (ρ_ _).symm) fun {x y} g ↦ by
          simp [twoSidedTensor, twoSidedObj])
      μIso := fun p q ↦ ObjectProperty.isoMk _ (NatIso.ofComponents
        (fun x ↦ whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso (α_ _ _ _).symm _) _ ≪≫
          α_ _ _ _) fun {x y} g ↦ by
          simp [twoSidedTensor, twoSidedObj])
      μIso_hom_natural_left := fun {p p'} f q ↦ ObjectProperty.hom_ext _
        (NatTrans.ext (funext fun x ↦ by
          simp [twoSidedTensor, twoSidedObj, tensorHom_def]
          monoidal))
      μIso_hom_natural_right := fun {q q'} p f ↦ ObjectProperty.hom_ext _
        (NatTrans.ext (funext fun x ↦ by
          simp [twoSidedTensor, twoSidedObj, tensorHom_def]
          monoidal))
      associativity := fun p q r ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x ↦ by
        simp [twoSidedTensor, twoSidedObj]
        monoidal))
      left_unitality := fun p ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x ↦ by
        change 𝟙 ((p.2.unmop ⊗ x) ⊗ p.1) =
          (p.2.unmop ◁ ((λ_ x).inv ≫ (ρ_ _).inv)) ▷ p.1 ≫
            (((α_ _ _ _).inv ≫ (α_ _ _ _).inv ▷ _) ▷ p.1 ≫ (α_ _ _ _).hom) ≫
              ((ρ_ p.2.unmop).hom ▷ x ⊗ₘ (λ_ p.1).hom)
        simp only [tensorHom_def]
        monoidal))
      right_unitality := fun p ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x ↦ by
        simp [twoSidedTensor, twoSidedObj, tensorHom_def])) }

/-- Pairs of `Cᴹᵒᵖ` and `C` act on `C` from the left by multiplication from both sides. -/
def twoSidedTensorMop :
    C.carrierᴹᵒᵖ × C.carrier ⥤ (CocontinuousLinearFunctor k C.carrier C.carrier)ᴹᵒᵖ where
  obj p := mop (C.twoSidedTensor.obj (p.1.unmop, mop p.2))
  map f := (C.twoSidedTensor.map (f.1.unmop ×ₘ f.2.mop)).mop
  map_id p := MonoidalOpposite.hom_ext (C.twoSidedTensor.map_id (p.1.unmop, mop p.2))
  map_comp {p q r} f g := MonoidalOpposite.hom_ext
    (C.twoSidedTensor.map_comp (X := (p.1.unmop, mop p.2)) (Y := (q.1.unmop, mop q.2))
      (Z := (r.1.unmop, mop r.2)) (f.1.unmop ×ₘ f.2.mop) (g.1.unmop ×ₘ g.2.mop))

/-- Multiplication from both sides, read in the other order, is monoidal. -/
noncomputable instance twoSidedTensorMopMonoidal : C.twoSidedTensorMop.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (Functor.Monoidal.εIso C.twoSidedTensor).mop
      μIso := fun p q ↦ (Functor.Monoidal.μIso C.twoSidedTensor (q.1.unmop, mop q.2)
        (p.1.unmop, mop p.2)).mop
      μIso_hom_natural_left := fun {p p'} f q ↦ MonoidalOpposite.hom_ext
        (Functor.LaxMonoidal.μ_natural_right C.twoSidedTensor (q.1.unmop, mop q.2)
          (X := (p.1.unmop, mop p.2)) (Y := (p'.1.unmop, mop p'.2)) (f.1.unmop ×ₘ f.2.mop))
      μIso_hom_natural_right := fun {q q'} p f ↦ MonoidalOpposite.hom_ext
        (Functor.LaxMonoidal.μ_natural_left C.twoSidedTensor
          (X := (q.1.unmop, mop q.2)) (Y := (q'.1.unmop, mop q'.2)) (f.1.unmop ×ₘ f.2.mop)
          (p.1.unmop, mop p.2))
      associativity := fun p q r ↦ MonoidalOpposite.hom_ext
        (Functor.LaxMonoidal.associativity_inv C.twoSidedTensor (r.1.unmop, mop r.2)
          (q.1.unmop, mop q.2) (p.1.unmop, mop p.2))
      left_unitality := fun p ↦ MonoidalOpposite.hom_ext
        (Functor.LaxMonoidal.right_unitality C.twoSidedTensor (p.1.unmop, mop p.2))
      right_unitality := fun p ↦ MonoidalOpposite.hom_ext
        (Functor.LaxMonoidal.left_unitality C.twoSidedTensor (p.1.unmop, mop p.2)) }

end TensorCat

end Canon
