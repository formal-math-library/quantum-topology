import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddAmbient.Inclusion
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddAmbient.Monoidal

/-!
# The inclusion into the extension is monoidal

Products with an object coming from `B` are not deformed, so the inclusion of `B` into the
extension is monoidal with the comparisons of the inclusion into the ambient category.
-/

open CategoryTheory MonoidalCategory Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace Canon

universe v u

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [RigidCategory B]

namespace OddAmbient.Coefficients

variable {A : OddAmbient B} (K : A.Coefficients)

instance : K.inclExtension.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := ObjectProperty.isoMk _ (Functor.Monoidal.εIso A.incl)
      μIso := fun b c => ObjectProperty.isoMk _
        (show A.prodObj (A.incl.obj b) (A.incl.obj c) ≅ A.incl.obj (b ⊗ c) from
        { hom := A.prodι (A.incl.obj b) (A.incl.obj c) ≫ μ A.incl b c
          inv := δ A.incl b c ≫ A.prodπ (A.incl.obj b) (A.incl.obj c)
          hom_inv_id := by
            rw [Category.assoc, Functor.Monoidal.μ_δ_assoc, A.prodι_π]
          inv_hom_id := by
            rw [Category.assoc, A.prodπ_ι_assoc, A.prodProj_of_even_left (A.even_prop_obj b),
              Category.id_comp, Functor.Monoidal.δ_μ] })
      μIso_hom_natural_left := fun f c => K.hom_ext <| by
        show A.prodHom (A.incl.map f) (𝟙 _) ≫ A.prodι _ _ ≫ μ A.incl _ _ =
          (A.prodι _ _ ≫ μ A.incl _ _) ≫ A.incl.map (f ▷ c)
        simp [A.prodHom_prodι_assoc]
      μIso_hom_natural_right := fun b f => K.hom_ext <| by
        show A.prodHom (𝟙 _) (A.incl.map f) ≫ A.prodι _ _ ≫ μ A.incl _ _ =
          (A.prodι _ _ ≫ μ A.incl _ _) ≫ A.incl.map (b ◁ f)
        simp [A.prodHom_prodι_assoc]
      associativity := fun a b c => K.hom_ext <| by
        show A.prodHom (A.prodι _ _ ≫ μ A.incl a b) (𝟙 _) ≫ (A.prodι _ _ ≫ μ A.incl _ c) ≫
            A.incl.map (α_ a b c).hom =
          K.assocHom (A.incl.obj a) (A.incl.obj b) (A.incl.obj c) ≫
            A.prodHom (𝟙 _) (A.prodι _ _ ≫ μ A.incl b c) ≫ A.prodι _ _ ≫ μ A.incl a _
        have ha := A.even_prop_obj a
        simp only [Category.assoc, A.prodHom_prodι_assoc, tensorHom_id, id_tensorHom,
          comp_whiskerRight, assocHom, A.oddScale₃_of_even _ (Or.inl ha), Category.id_comp,
          A.prodπ_ι_assoc, A.prodProj_of_even_left ha, Functor.LaxMonoidal.associativity]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, A.prodπ_ι_assoc,
          A.prodProj_of_even_left (A.even_prop_obj b), Category.id_comp]
      left_unitality := fun b => K.hom_ext <| by
        show K.leftUnitorHom (A.incl.obj b) = A.prodHom (ε A.incl) (𝟙 _) ≫
          (A.prodι _ _ ≫ μ A.incl _ _) ≫ A.incl.map (λ_ b).hom
        simp [leftUnitorHom, A.prodHom_prodι_assoc, Functor.LaxMonoidal.left_unitality]
      right_unitality := fun b => K.hom_ext <| by
        show K.rightUnitorHom (A.incl.obj b) = A.prodHom (𝟙 _) (ε A.incl) ≫
          (A.prodι _ _ ≫ μ A.incl _ _) ≫ A.incl.map (ρ_ b).hom
        simp [rightUnitorHom, A.prodHom_prodι_assoc, Functor.LaxMonoidal.right_unitality] }

end OddAmbient.Coefficients

end Canon

end
