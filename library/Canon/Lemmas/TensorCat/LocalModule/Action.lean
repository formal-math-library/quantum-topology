import Canon.TensorCat.LocalModule
import Mathlib.CategoryTheory.Monoidal.Bimod

/-!
# The left action on a local module, and projections of bimodule tensor products

A right module `M` over a commutative algebra `A` of a braided monoidal category becomes a left
module through the braiding, `A ⊗ M ⟶ M ⊗ A ⟶ M`, and the two actions commute.  This file proves
the laws of that left action for local modules, in the form in which
`Mathlib.CategoryTheory.Monoidal.Bimod` asks for them, and describes the associator and the
unitors of Mathlib's bimodules on the projections from the plain tensor products.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj BraidedCategory Limits

namespace TensorCat

namespace LocalMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A]

/-- The underlying morphism of a composite of morphisms of local modules. -/
theorem comp_val {M N K : LocalMod A} (f : M ⟶ N) (g : N ⟶ K) : (f ≫ g).1 = f.1 ≫ g.1 :=
  rfl

/-- The underlying morphism of an identity of local modules. -/
theorem id_val (M : LocalMod A) : (𝟙 M : M ⟶ M).1 = 𝟙 M.X :=
  rfl

/-- Morphisms of local modules with the same underlying morphism are equal. -/
theorem hom_ext {M N : LocalMod A} {f g : M ⟶ N} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

/-- The unit of `A` acts trivially from the left. -/
theorem lact_one (M : LocalMod A) :
    η[A] ▷ M.X ≫ (β_ A M.X).hom ≫ M.act = (λ_ M.X).hom := by
  rw [← Category.assoc, braiding_naturality_left, Category.assoc, M.act_one, braiding_rightUnitor]

/-- Morphisms of local modules commute with the left actions. -/
theorem hom_lact {M N : LocalMod A} (f : M ⟶ N) :
    ((β_ A M.X).hom ≫ M.act) ≫ f.1 = A ◁ f.1 ≫ (β_ A N.X).hom ≫ N.act := by
  rw [Category.assoc, f.2, braiding_naturality_right_assoc]

/-- On a local module the left action through the braiding `c_{A,M}` is also the left action
through the inverse braiding `c_{M,A}⁻¹`. -/
theorem lact_eq_inv (M : LocalMod A) :
    (β_ A M.X).hom ≫ M.act = (β_ M.X A).inv ≫ M.act := by
  rw [← cancel_epi (β_ M.X A).hom, M.act_local, Iso.hom_inv_id_assoc]

variable [IsCommMonObj A]

/-- Acting twice is insensitive to the order of the two factors of `A`. -/
theorem act_comm (M : LocalMod A) :
    M.X ◁ (β_ A A).hom ≫ (α_ M.X A A).inv ≫ M.act ▷ A ≫ M.act =
      (α_ M.X A A).inv ≫ M.act ▷ A ≫ M.act := by
  rw [← M.act_mul, ← Category.assoc, ← whiskerLeft_comp, IsCommMonObj.mul_comm]

/-- The left action is associative. -/
theorem lact_mul (M : LocalMod A) :
    μ[A] ▷ M.X ≫ (β_ A M.X).hom ≫ M.act =
      (α_ A A M.X).hom ≫ A ◁ ((β_ A M.X).hom ≫ M.act) ≫ (β_ A M.X).hom ≫ M.act := by
  rw [← Category.assoc (μ ▷ M.X), braiding_naturality_left, Category.assoc, M.act_mul]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [braiding_naturality_right_assoc, braiding_tensor_left_hom, braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [act_comm, Iso.hom_inv_id_assoc]

/-- The left and the right action commute. -/
theorem lact_act (M : LocalMod A) :
    ((β_ A M.X).hom ≫ M.act) ▷ A ≫ M.act =
      (α_ A M.X A).hom ≫ A ◁ M.act ≫ (β_ A M.X).hom ≫ M.act := by
  rw [braiding_naturality_right_assoc, braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight]
  rw [act_comm, Iso.hom_inv_id_assoc]

end LocalMod

section Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The associator of bimodules on the projections from the plain tensor products. -/
theorem bimod_π_associator_hom {R S T U : Mon C} (P : Bimod R S) (Q : Bimod S T)
    (L : Bimod T U) :
    (coequalizer.π (P.actRight ▷ Q.X) ((α_ _ _ _).hom ≫ P.X ◁ Q.actLeft)) ▷ L.X ≫
      coequalizer.π ((P.tensorBimod Q).actRight ▷ L.X)
        ((α_ _ _ _).hom ≫ (P.tensorBimod Q).X ◁ L.actLeft) ≫
      Bimod.AssociatorBimod.hom P Q L =
    (α_ P.X Q.X L.X).hom ≫
      P.X ◁ coequalizer.π (Q.actRight ▷ L.X) ((α_ _ _ _).hom ≫ Q.X ◁ L.actLeft) ≫
      coequalizer.π (P.actRight ▷ (Q.tensorBimod L).X)
        ((α_ _ _ _).hom ≫ P.X ◁ (Q.tensorBimod L).actLeft) := by
  have h1 : coequalizer.π ((P.tensorBimod Q).actRight ▷ L.X)
        ((α_ _ _ _).hom ≫ (P.tensorBimod Q).X ◁ L.actLeft) ≫
      Bimod.AssociatorBimod.hom P Q L = Bimod.AssociatorBimod.homAux P Q L :=
    coequalizer.π_desc _ _
  have h2 : (coequalizer.π (P.actRight ▷ Q.X) ((α_ _ _ _).hom ≫ P.X ◁ Q.actLeft)) ▷ L.X ≫
      Bimod.AssociatorBimod.homAux P Q L = (α_ P.X Q.X L.X).hom ≫
      P.X ◁ coequalizer.π (Q.actRight ▷ L.X) ((α_ _ _ _).hom ≫ Q.X ◁ L.actLeft) ≫
      coequalizer.π (P.actRight ▷ (Q.tensorBimod L).X)
        ((α_ _ _ _).hom ≫ P.X ◁ (Q.tensorBimod L).actLeft) :=
    π_tensor_id_preserves_coequalizer_inv_desc _ _ _ _
  exact (congrArg (_ ≫ ·) h1).trans h2

omit [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The left unitor of bimodules on the projection from the plain tensor product. -/
theorem bimod_π_leftUnitor_hom {R S : Mon C} (P : Bimod R S) :
    coequalizer.π ((Bimod.regular R).actRight ▷ P.X)
        ((α_ _ _ _).hom ≫ (Bimod.regular R).X ◁ P.actLeft) ≫
      Bimod.LeftUnitorBimod.hom P = P.actLeft :=
  coequalizer.π_desc _ _

omit [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The right unitor of bimodules on the projection from the plain tensor product. -/
theorem bimod_π_rightUnitor_hom {R S : Mon C} (P : Bimod R S) :
    coequalizer.π (P.actRight ▷ (Bimod.regular S).X)
        ((α_ _ _ _).hom ≫ P.X ◁ (Bimod.regular S).actLeft) ≫
      Bimod.RightUnitorBimod.hom P = P.actRight :=
  coequalizer.π_desc _ _

end Bimod

end TensorCat
