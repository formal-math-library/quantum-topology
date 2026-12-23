import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Equivalence

/-!
# Braided equivalences

The quasi-inverse of a braided monoidal equivalence is braided. Hence braided linear equivalences
under a fixed category can be inverted and composed.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]

/-- The quasi-inverse of a braided monoidal equivalence is braided. -/
@[instance_reducible]
def inverseBraided (e : C ≌ D) [e.functor.Braided] [e.inverse.Monoidal] [e.IsMonoidal] :
    e.inverse.Braided where
  braided X Y := by
    apply e.functor.map_injective
    rw [Functor.map_comp, Functor.map_comp, ← cancel_mono (e.counitIso.hom.app (Y ⊗ X))]
    simp only [Category.assoc]
    have h := e.counitIso.hom.naturality (β_ X Y).hom
    simp only [Functor.comp_map, Functor.id_map] at h
    rw [h, Equivalence.functor_map_μ_inverse_comp_counitIso_hom_app_tensor_assoc,
      Equivalence.functor_map_μ_inverse_comp_counitIso_hom_app_tensor,
      Functor.map_braiding e.functor]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
    rw [BraidedCategory.braiding_naturality]

variable (R : Type*) [Semiring R] [Preadditive C] [CategoryTheory.Linear R C]
  [Preadditive D] [CategoryTheory.Linear R D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] [BraidedCategory E] [Preadditive E]
  [CategoryTheory.Linear R E]

universe w w'

variable {B : Type w} [Category.{w'} B] [MonoidalCategory B]

set_option backward.isDefEq.respectTransparency false in
/-- The quasi-inverse of a braided linear equivalence under `B` is again one. -/
theorem exists_braidedEquivalenceUnder_symm_aux {ι : B ⥤ C} {ι' : B ⥤ D} [ι.Monoidal]
    [ι'.Monoidal] (e : C ≌ D) [e.functor.Braided] [e.functor.Additive] [e.functor.Linear R]
    (i : ι ⋙ e.functor ≅ ι') [NatTrans.IsMonoidal i.hom] :
    ∃ (G : D ⥤ C) (_ : G.Braided) (_ : G.Additive) (_ : G.Linear R) (_ : G.IsEquivalence)
      (j : ι' ⋙ G ≅ ι), NatTrans.IsMonoidal j.hom := by
  let _ := e.inverseMonoidal
  have : e.IsMonoidal := inferInstance
  let _ := inverseBraided e
  have : NatTrans.IsMonoidal e.unitIso.hom :=
    inferInstanceAs (NatTrans.IsMonoidal e.toAdjunction.unit)
  let j : ι' ⋙ e.inverse ≅ ι :=
    Functor.isoWhiskerRight i.symm e.inverse ≪≫ Functor.associator ι e.functor e.inverse ≪≫
      Functor.isoWhiskerLeft ι e.unitIso.symm ≪≫ ι.rightUnitor
  refine ⟨e.inverse, inverseBraided e, inferInstance, inferInstance, inferInstance, j, ?_⟩
  dsimp only [j, Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Iso.symm_hom]
  infer_instance

/-- A braided linear equivalence under `B` has an inverse of the same kind. -/
theorem exists_braidedEquivalenceUnder_symm {ι : B ⥤ C} {ι' : B ⥤ D} [ι.Monoidal] [ι'.Monoidal]
    (F : C ⥤ D) [hb : F.Braided] [ha : F.Additive] [hl : F.Linear R] [F.IsEquivalence]
      (i : ι ⋙ F ≅ ι')
    [hi : NatTrans.IsMonoidal i.hom] :
    ∃ (G : D ⥤ C) (_ : G.Braided) (_ : G.Additive) (_ : G.Linear R) (_ : G.IsEquivalence)
      (j : ι' ⋙ G ≅ ι), NatTrans.IsMonoidal j.hom :=
  @exists_braidedEquivalenceUnder_symm_aux C _ _ _ D _ _ _ R _ _ _ _ _ B _ _ ι ι' _ _
    F.asEquivalence hb ha hl i hi

/-- Braided linear equivalences under `B` compose. -/
theorem exists_braidedEquivalenceUnder_trans {ι : B ⥤ C} {ι' : B ⥤ D} {ι'' : B ⥤ E}
    [ι.Monoidal] [ι'.Monoidal] [ι''.Monoidal]
    (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear R] [F.IsEquivalence] (i : ι ⋙ F ≅ ι')
    [NatTrans.IsMonoidal i.hom]
    (G : D ⥤ E) [G.Braided] [G.Additive] [G.Linear R] [G.IsEquivalence] (j : ι' ⋙ G ≅ ι'')
    [NatTrans.IsMonoidal j.hom] :
    ∃ (H : C ⥤ E) (_ : H.Braided) (_ : H.Additive) (_ : H.Linear R) (_ : H.IsEquivalence)
      (k : ι ⋙ H ≅ ι''), NatTrans.IsMonoidal k.hom := by
  refine ⟨F ⋙ G, inferInstance, inferInstance, inferInstance, inferInstance,
    (Functor.associator ι F G).symm ≪≫ Functor.isoWhiskerRight i G ≪≫ j, ?_⟩
  simp only [Iso.trans_hom, Functor.isoWhiskerRight_hom, Iso.symm_hom]
  infer_instance

end Canon
