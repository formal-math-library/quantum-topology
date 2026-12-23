import Canon.Other.Proofs.Category.Bicolimit
import Canon.Other.Proofs.Category.PresentableLinearCategory
import Mathlib.CategoryTheory.EqToHom

/-!
# Components of 2-morphisms of presentable linear categories

The components of composite, identity and structural 2-morphisms.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace Canon

universe w' v' u' w v u

namespace PresentableLinearCategory

variable {k : Type w} [CommRing k] {C D E : PresentableLinearCategory.{w, v, u} k}

theorem comp₂_iso_app {F G H : C ⟶ D} (η : F ⟶ G) (θ : G ⟶ H) (X : C) :
    (η ≫ θ).iso.hom.app X = η.iso.hom.app X ≫ θ.iso.hom.app X := rfl

theorem rightUnitor_inv_iso_app (F : C ⟶ D) (X : C) : (ρ_ F).inv.iso.hom.app X = 𝟙 _ := rfl

theorem isoMk_eqToIso_app {F G : C ⟶ D} (h : F.functor = G.functor) (X : C) :
    (isoMk (eqToIso h)).hom.iso.hom.app X =
      eqToHom (congrArg (fun L : C ⥤ D => L.obj X) h) :=
  eqToHom_app h X

theorem associator_inv_iso_app {E' : PresentableLinearCategory.{w, v, u} k} (F : C ⟶ D)
    (H : D ⟶ E) (K : E ⟶ E') (X : C) : (α_ F H K).inv.iso.hom.app X = 𝟙 _ := rfl

/-- The naturality of a cocone composed with a morphism out of its apex is the image of the
naturality of the cocone. -/
theorem postcomp_naturality_app {J : Type u'} [Bicategory.{w', v'} J]
    {F : J ⥤ᵖ PresentableLinearCategory.{w, v, u} k} (σ : F ⟶ constPseudofunctor J D) (f : D ⟶ E)
    {a b : J} (h : a ⟶ b) (X : F.obj a) :
    ((σ ≫ constPseudofunctorMap f).naturality h).hom.iso.hom.app X =
      f.functor.map ((σ.naturality h).hom.iso.hom.app X) := by
  rw [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom]
  show 𝟙 _ ≫ f.functor.map _ ≫ 𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = _
  simp

end PresentableLinearCategory

end Canon
