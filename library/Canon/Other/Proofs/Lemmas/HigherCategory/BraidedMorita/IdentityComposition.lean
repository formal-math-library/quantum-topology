import Canon.Other.Proofs.HigherCategory.BraidedMorita.AlgebraComposition
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Identity
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.OfIso
import Canon.Other.Proofs.Lemmas.Category.Braided.UnitPairs
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.UnitLaw.Basic

/-!
# A braided tensor category as the composite of two of its identities

The tensor product of pairs, monoidal by the inverse braiding of the middle factors, carries the
data of a composite of two copies of the identity central algebra. It is such a composite as soon
as it has the universal property over the braided category.
-/

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

section

open scoped CategoryTheory.Prod

universe w v w' v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- The comparison maps of the two inclusions into pairs. -/
theorem incl_μ (x y : C) (z t : D) :
    μ (inclLeft C D) x y = Prod.mkHom (𝟙 (x ⊗ y)) (λ_ (𝟙_ D)).hom ∧
      μ (inclRight C D) z t = Prod.mkHom (λ_ (𝟙_ C)).hom (𝟙 (z ⊗ t)) :=
  ⟨Prod.hom_ext (Functor.prod'_μ_fst _ _ x y) (Functor.prod'_μ_snd _ _ x y),
    Prod.hom_ext (Functor.prod'_μ_fst _ _ z t) (Functor.prod'_μ_snd _ _ z t)⟩

/-- The unit comparisons of the two inclusions into pairs. -/
theorem incl_ε :
    ε (inclLeft C D) = Prod.mkHom (𝟙 (𝟙_ C)) (𝟙 (𝟙_ D)) ∧
      ε (inclRight C D) = Prod.mkHom (𝟙 (𝟙_ C)) (𝟙 (𝟙_ D)) :=
  ⟨Prod.hom_ext (Functor.prod'_ε_fst _ _) (Functor.prod'_ε_snd _ _),
    Prod.hom_ext (Functor.prod'_ε_fst _ _) (Functor.prod'_ε_snd _ _)⟩

variable {k : Type w} [CommRing k] (A : BraidedTensorCat.{w, v, w'} k)

namespace CentralAlgebra

/-- The algebra of the identity, braided by the inverse braiding. -/
@[instance_reducible]
noncomputable def idBraided : BraidedCategory (CentralAlgebra.id A).carrier :=
  reverseBraidedCategory A.carrier

attribute [local instance] idBraided

/-- The tensor product of pairs of objects of the algebra of the identity. -/
noncomputable def idPairs :
    (CentralAlgebra.id A).carrier × (CentralAlgebra.id A).carrier ⥤
      (CentralAlgebra.id A).carrier :=
  tensor (CentralAlgebra.id A).carrier

/-- The tensor product of pairs is monoidal, the middle factors being interchanged by the inverse
braiding. -/
noncomputable instance idPairsMonoidal : (idPairs A).Monoidal :=
  tensorMonoidal (C := (CentralAlgebra.id A).carrier)

/-- The two images of the middle copy in a tensor product agree by the unitors. -/
noncomputable def idMiddle :
    (CentralAlgebra.id A).rightFunctor ⋙
        inclLeft (CentralAlgebra.id A).carrier (CentralAlgebra.id A).carrier ⋙ idPairs A ≅
      (CentralAlgebra.id A).leftFunctor ⋙
        inclRight (CentralAlgebra.id A).carrier (CentralAlgebra.id A).carrier ⋙ idPairs A :=
  NatIso.ofComponents
    (fun b ↦ (ρ_ (b : A.carrier) ≪≫ (λ_ (b : A.carrier)).symm :))
    (fun {a b} f ↦ by
      change (f ⊗ₘ 𝟙 (𝟙_ A.carrier)) ≫ (ρ_ b).hom ≫ (λ_ b).inv =
        ((ρ_ a).hom ≫ (λ_ a).inv) ≫ (𝟙 (𝟙_ A.carrier) ⊗ₘ f)
      simp [tensorHom_id, id_tensorHom])

instance idMiddle_isMonoidal : NatTrans.IsMonoidal (idMiddle A).hom where
  unit := by
    simp only [Functor.LaxMonoidal.comp_ε, id_leftFunctor_ε A, id_rightFunctor_ε A,
      incl_ε.1, incl_ε.2]
    change (((λ_ (𝟙_ A.carrier)).inv ≫ (𝟙 (𝟙_ A.carrier) ⊗ₘ 𝟙 (𝟙_ A.carrier))) ≫
        (𝟙 (𝟙_ A.carrier) ⊗ₘ 𝟙 (𝟙_ A.carrier))) ≫ (ρ_ (𝟙_ A.carrier)).hom ≫
          (λ_ (𝟙_ A.carrier)).inv =
      ((λ_ (𝟙_ A.carrier)).inv ≫ (𝟙 (𝟙_ A.carrier) ⊗ₘ 𝟙 (𝟙_ A.carrier))) ≫
        (𝟙 (𝟙_ A.carrier) ⊗ₘ 𝟙 (𝟙_ A.carrier))
    simp [← unitors_equal]
  tensor a b := by
    simp only [Functor.LaxMonoidal.comp_μ, id_leftFunctor_μ A, id_rightFunctor_μ A]
    rw [(incl_μ _ _ (D := (CentralAlgebra.id A).carrier) (𝟙_ _) (𝟙_ _)).1,
      (incl_μ (C := (CentralAlgebra.id A).carrier) (𝟙_ _) (𝟙_ _) _ _).2]
    let := reverseBraidedCategory A.carrier
    change ((tensorμ (a : A.carrier) (𝟙_ _) (b : A.carrier) (𝟙_ _) ≫
        (𝟙 (a ⊗ b : A.carrier) ⊗ₘ (λ_ (𝟙_ A.carrier)).hom)) ≫
          (𝟙 (a ⊗ b : A.carrier) ⊗ₘ 𝟙 (𝟙_ A.carrier))) ≫
            (ρ_ (a ⊗ b : A.carrier)).hom ≫ (λ_ (a ⊗ b : A.carrier)).inv =
      ((ρ_ (a : A.carrier)).hom ≫ (λ_ _).inv ⊗ₘ (ρ_ (b : A.carrier)).hom ≫ (λ_ _).inv) ≫
        (tensorμ (𝟙_ _) (a : A.carrier) (𝟙_ _) (b : A.carrier) ≫
          ((λ_ (𝟙_ A.carrier)).hom ⊗ₘ 𝟙 (a ⊗ b : A.carrier))) ≫
            (𝟙 (𝟙_ A.carrier) ⊗ₘ 𝟙 (a ⊗ b : A.carrier))
    simp only [id_tensorHom, tensorHom_id, id_whiskerRight, Category.comp_id, Category.assoc]
    exact unitPair_tensor _ _

/-- The iso placing an object in the first slot next to the unit. -/
noncomputable def idLeftIso :
    (CentralAlgebra.id A).leftFunctor ≅ (CentralAlgebra.id A).leftFunctor ⋙
      inclLeft (CentralAlgebra.id A).carrier (CentralAlgebra.id A).carrier ⋙ idPairs A :=
  NatIso.ofComponents (fun a ↦ ((ρ_ (a : A.carrier)).symm :))
    (fun {a b} f ↦ by
      change f ≫ (ρ_ b).inv = (ρ_ a).inv ≫ (f ⊗ₘ 𝟙 (𝟙_ A.carrier))
      simp [tensorHom_id])

/-- The iso placing an object in the second slot next to the unit. -/
noncomputable def idRightIso :
    (CentralAlgebra.id A).rightFunctor ≅ (CentralAlgebra.id A).rightFunctor ⋙
      inclRight (CentralAlgebra.id A).carrier (CentralAlgebra.id A).carrier ⋙ idPairs A :=
  NatIso.ofComponents (fun a ↦ ((λ_ (a : A.carrier)).symm :))
    (fun {a b} f ↦ by
      change f ≫ (λ_ b).inv = (λ_ a).inv ≫ (𝟙 (𝟙_ A.carrier) ⊗ₘ f)
      simp [id_tensorHom])

instance idLeftIso_isMonoidal : NatTrans.IsMonoidal (idLeftIso A).hom where
  unit := by
    simp only [Functor.LaxMonoidal.comp_ε, id_leftFunctor_ε A, incl_ε.1]
    change 𝟙 (𝟙_ A.carrier) ≫ (ρ_ (𝟙_ A.carrier)).inv =
      ((λ_ (𝟙_ A.carrier)).inv ≫ (𝟙 (𝟙_ A.carrier) ⊗ₘ 𝟙 (𝟙_ A.carrier))) ≫
        (𝟙 (𝟙_ A.carrier) ⊗ₘ 𝟙 (𝟙_ A.carrier))
    simp [unitors_inv_equal]
  tensor a b := by
    simp only [Functor.LaxMonoidal.comp_μ, id_leftFunctor_μ A]
    rw [(incl_μ _ _ (D := (CentralAlgebra.id A).carrier) (𝟙_ _) (𝟙_ _)).1]
    let := reverseBraidedCategory A.carrier
    change 𝟙 (a ⊗ b : A.carrier) ≫ (ρ_ (a ⊗ b : A.carrier)).inv =
      ((ρ_ (a : A.carrier)).inv ⊗ₘ (ρ_ (b : A.carrier)).inv) ≫
        (tensorμ (a : A.carrier) (𝟙_ _) (b : A.carrier) (𝟙_ _) ≫
          (𝟙 (a ⊗ b : A.carrier) ⊗ₘ (λ_ (𝟙_ A.carrier)).hom)) ≫
            (𝟙 (a ⊗ b : A.carrier) ⊗ₘ 𝟙 (𝟙_ A.carrier))
    rw [← cancel_mono (ρ_ (a ⊗ b : A.carrier)).hom]
    simp only [id_tensorHom, tensorHom_id, id_whiskerRight, Category.id_comp, Category.comp_id,
      Category.assoc, Iso.inv_hom_id]
    rw [← rightUnitor_monoidal, tensorHom_comp_tensorHom]
    simp

instance idRightIso_isMonoidal : NatTrans.IsMonoidal (idRightIso A).hom where
  unit := by
    simp only [Functor.LaxMonoidal.comp_ε, id_rightFunctor_ε A, incl_ε.2]
    change 𝟙 (𝟙_ A.carrier) ≫ (λ_ (𝟙_ A.carrier)).inv =
      ((λ_ (𝟙_ A.carrier)).inv ≫ (𝟙 (𝟙_ A.carrier) ⊗ₘ 𝟙 (𝟙_ A.carrier))) ≫
        (𝟙 (𝟙_ A.carrier) ⊗ₘ 𝟙 (𝟙_ A.carrier))
    simp
  tensor a b := by
    simp only [Functor.LaxMonoidal.comp_μ, id_rightFunctor_μ A]
    rw [(incl_μ (C := (CentralAlgebra.id A).carrier) (𝟙_ _) (𝟙_ _) _ _).2]
    let := reverseBraidedCategory A.carrier
    change 𝟙 (a ⊗ b : A.carrier) ≫ (λ_ (a ⊗ b : A.carrier)).inv =
      ((λ_ (a : A.carrier)).inv ⊗ₘ (λ_ (b : A.carrier)).inv) ≫
        (tensorμ (𝟙_ _) (a : A.carrier) (𝟙_ _) (b : A.carrier) ≫
          ((λ_ (𝟙_ A.carrier)).hom ⊗ₘ 𝟙 (a ⊗ b : A.carrier))) ≫
            (𝟙 (𝟙_ A.carrier) ⊗ₘ 𝟙 (a ⊗ b : A.carrier))
    rw [← cancel_mono (λ_ (a ⊗ b : A.carrier)).hom]
    simp only [tensorHom_id, id_whiskerRight, Category.id_comp, Category.comp_id, Category.assoc,
      Iso.inv_hom_id]
    rw [← leftUnitor_monoidal, tensorHom_comp_tensorHom]
    simp

theorem idMiddle_crossing (b : A.carrier)
    (p : (CentralAlgebra.id A).carrier × (CentralAlgebra.id A).carrier) :
    pairCrossing (idPairs A) ((CentralAlgebra.id A).central.right.obj b) (𝟙_ _) p ≫
        (idPairs A).obj p ◁ (idMiddle A).hom.app b =
      (idMiddle A).hom.app b ▷ (idPairs A).obj p ≫
        pairCrossing (idPairs A) (𝟙_ _) ((CentralAlgebra.id A).central.left.obj b) p := by
  let := reverseBraidedCategory A.carrier
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
    (unitPair_middle_crossing (b : A.carrier) p.1 p.2))

theorem idLeftIso_crossing (a : A.carrier)
    (p : (CentralAlgebra.id A).carrier × (CentralAlgebra.id A).carrier) :
    (((CentralAlgebra.id A).central.left.obj a).2.β ((idPairs A).obj p)).hom ≫
        (idPairs A).obj p ◁ (idLeftIso A).hom.app a =
      (idLeftIso A).hom.app a ▷ (idPairs A).obj p ≫
        pairCrossing (idPairs A) ((CentralAlgebra.id A).central.left.obj a) (𝟙_ _) p := by
  let := reverseBraidedCategory A.carrier
  exact unitPair_left_crossing (a : A.carrier) p.1 p.2

theorem idRightIso_crossing (a : A.carrier)
    (p : (CentralAlgebra.id A).carrier × (CentralAlgebra.id A).carrier) :
    (((CentralAlgebra.id A).central.right.obj a).2.β ((idPairs A).obj p)).hom ≫
        (idPairs A).obj p ◁ (idRightIso A).hom.app a =
      (idRightIso A).hom.app a ▷ (idPairs A).obj p ≫
        pairCrossing (idPairs A) (𝟙_ _) ((CentralAlgebra.id A).central.right.obj a) p := by
  let := reverseBraidedCategory A.carrier
  exact unitPair_right_crossing (a : A.carrier) p.1 p.2

/-- The tensor product on pairs, curried, is the curried tensor product. -/
noncomputable def idCurryIso :
    curriedTensor (CentralAlgebra.id A).carrier ≅ Functor.curry.obj (idPairs A) :=
  NatIso.ofComponents (fun X ↦ NatIso.ofComponents (fun Y ↦ Iso.refl _)
    (fun f ↦ (Category.comp_id _).trans ((id_tensorHom X f).symm.trans (Category.id_comp _).symm)))
    (fun f ↦ by
      refine NatTrans.ext (funext fun Y ↦ ?_)
      exact (Category.comp_id _).trans ((tensorHom_id f Y).symm.trans (Category.id_comp _).symm))

/-- The tensor product of a tensor category is linear and cocontinuous in each variable. -/
theorem isCocontinuousBilinear_curriedTensor :
    IsCocontinuousBilinear k (curriedTensor (CentralAlgebra.id A).carrier) where
  cocontinuousLinear_left X :=
    ⟨inferInstanceAs (tensorLeft X).Additive, inferInstanceAs ((tensorLeft X).Linear k),
      (CentralAlgebra.id A).preservesColimits_tensorLeft X⟩
  cocontinuousLinear_right Y :=
    ⟨inferInstanceAs (tensorRight Y).Additive, inferInstanceAs ((tensorRight Y).Linear k),
      (CentralAlgebra.id A).preservesColimits_tensorRight Y⟩

/-- The tensor product on pairs is linear and cocontinuous in each variable. -/
theorem isCocontinuousBilinear_idPairs :
    IsCocontinuousBilinear k (Functor.curry.obj (idPairs A)) :=
  (isCocontinuousBilinear_curriedTensor A).of_iso (idCurryIso A)

/-- A braided tensor category is the composite of two copies of its identity, once the tensor
product is known to be the balanced product over it. -/
noncomputable def idComposition
    (h : letI := restrictRightAction (CentralAlgebra.id A).rightFunctor (CentralAlgebra.id A).carrier
      letI := restrictLeftAction (CentralAlgebra.id A).leftFunctor (CentralAlgebra.id A).carrier
      (middleBalancedFunctor (idMiddle A)
        (fun c ↦ ((isCocontinuousBilinear_idPairs A).cocontinuousLinear_left c).isRightExactLinear)
        (fun d ↦ ((isCocontinuousBilinear_idPairs A).cocontinuousLinear_right d).isRightExactLinear)
        ).IsBalancedDeligneKellyProduct) :
    CentralAlgebraComposition (CentralAlgebra.id A) (CentralAlgebra.id A)
      (CentralAlgebra.id A) where
  proj := idPairs A
  monoidal := idPairsMonoidal A
  cocontinuousBilinear := isCocontinuousBilinear_idPairs A
  middle := idMiddle A
  middle_isMonoidal := idMiddle_isMonoidal A
  middle_crossing := idMiddle_crossing A
  leftIso := idLeftIso A
  leftIso_isMonoidal := idLeftIso_isMonoidal A
  leftIso_crossing := idLeftIso_crossing A
  rightIso := idRightIso A
  rightIso_isMonoidal := idRightIso_isMonoidal A
  rightIso_crossing := idRightIso_crossing A
  universal := h

end CentralAlgebra

end

end Canon
