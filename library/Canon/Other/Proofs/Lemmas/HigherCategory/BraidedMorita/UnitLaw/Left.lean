import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.FreeFactor
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.UnitLaw.Basic

/-!
# The left unit law for composites of central algebras

An `A`-`B`-central algebra `C` is the composite of the identity of `A` with itself: a pair `(a, c)`
goes to `L a ⊗ c` for the central functor `L` of `A`.
-/

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k} (C : CentralAlgebra A B)

namespace CentralAlgebra

/-- The central functor of `A`, on the category underlying the identity of `A`. -/
noncomputable def leftOnId : (CentralAlgebra.id A).carrier ⥤ DrinfeldCenter C.carrier :=
  C.central.left

noncomputable instance : C.leftOnId.Monoidal :=
  inferInstanceAs C.central.left.Monoidal

/-- The projection `(a, c) ↦ L a ⊗ c`. -/
noncomputable abbrev leftUnitProj : (CentralAlgebra.id A).carrier × C.carrier ⥤ C.carrier :=
  DrinfeldCenter.leftPair C.leftOnId

/-- The restriction of the projection to the second factor is the identity. -/
noncomputable def leftUnitRestrict :
    inclRight (CentralAlgebra.id A).carrier C.carrier ⋙ C.leftUnitProj ≅ 𝟭 C.carrier :=
  (DrinfeldCenter.inclRightLeftPairIso C.leftOnId).symm

instance leftUnitRestrict_isMonoidal : NatTrans.IsMonoidal C.leftUnitRestrict.hom :=
  inferInstanceAs (NatTrans.IsMonoidal (DrinfeldCenter.inclRightLeftPairIso C.leftOnId).inv)

/-- The central functor of `A` is the restriction of the projection to the first factor. -/
noncomputable def leftUnitLeftIso :
    C.leftFunctor ≅ (CentralAlgebra.id A).leftFunctor ⋙
      inclLeft (CentralAlgebra.id A).carrier C.carrier ⋙ C.leftUnitProj :=
  NatIso.ofComponents (fun a ↦ (DrinfeldCenter.inclLeftLeftPairIso C.leftOnId).app a)
    fun f ↦ (DrinfeldCenter.inclLeftLeftPairIso C.leftOnId).hom.naturality f

instance : NatTrans.IsMonoidal C.leftUnitLeftIso.hom where
  unit := by
    refine (NatTrans.IsMonoidal.unit
      (τ := (DrinfeldCenter.inclLeftLeftPairIso C.leftOnId).hom)).trans ?_
    rw [Functor.LaxMonoidal.comp_ε (F := (CentralAlgebra.id A).leftFunctor), id_leftFunctor_ε A]
    exact ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)).symm
  tensor x y := by
    refine (NatTrans.IsMonoidal.tensor
      (τ := (DrinfeldCenter.inclLeftLeftPairIso C.leftOnId).hom) x y).trans ?_
    refine congrArg (_ ≫ ·) ?_
    rw [Functor.LaxMonoidal.comp_μ (F := (CentralAlgebra.id A).leftFunctor), id_leftFunctor_μ]
    exact ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)).symm

/-- The two restrictions of the projection to images of `A` agree. -/
noncomputable def leftUnitMiddleAux :
    inclLeft (CentralAlgebra.id A).carrier C.carrier ⋙ C.leftUnitProj ≅
      (C.leftOnId ⋙ DrinfeldCenter.forget C.carrier) ⋙
        inclRight (CentralAlgebra.id A).carrier C.carrier ⋙ C.leftUnitProj :=
  (DrinfeldCenter.inclLeftLeftPairIso C.leftOnId).symm ≪≫ (Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft _ C.leftUnitRestrict.symm

instance : NatTrans.IsMonoidal C.leftUnitMiddleAux.hom := by
  unfold leftUnitMiddleAux
  dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom]
  infer_instance

/-- The two images of `A` in the pairs agree. -/
noncomputable def leftUnitMiddle :
    (CentralAlgebra.id A).rightFunctor ⋙
        inclLeft (CentralAlgebra.id A).carrier C.carrier ⋙ C.leftUnitProj ≅
      C.leftFunctor ⋙ inclRight (CentralAlgebra.id A).carrier C.carrier ⋙ C.leftUnitProj :=
  NatIso.ofComponents (fun b ↦ C.leftUnitMiddleAux.app b)
    fun f ↦ C.leftUnitMiddleAux.hom.naturality f

instance : NatTrans.IsMonoidal C.leftUnitMiddle.hom where
  unit := by
    refine Eq.trans ?_ (NatTrans.IsMonoidal.unit (τ := C.leftUnitMiddleAux.hom))
    refine congrArg (· ≫ _) ?_
    rw [Functor.LaxMonoidal.comp_ε (F := (CentralAlgebra.id A).rightFunctor), id_rightFunctor_ε A]
    exact (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)
  tensor x y := by
    refine Eq.trans ?_ (NatTrans.IsMonoidal.tensor (τ := C.leftUnitMiddleAux.hom) x y)
    refine congrArg (· ≫ _) ?_
    rw [Functor.LaxMonoidal.comp_μ (F := (CentralAlgebra.id A).rightFunctor), id_rightFunctor_μ]
    exact (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)

/-- The central functor of the reverse of `B` is the restriction of the projection through `C`. -/
noncomputable def leftUnitRightIso :
    C.rightFunctor ≅
      C.rightFunctor ⋙ inclRight (CentralAlgebra.id A).carrier C.carrier ⋙ C.leftUnitProj :=
  (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ C.leftUnitRestrict.symm

instance : NatTrans.IsMonoidal C.leftUnitRightIso.hom := by
  unfold leftUnitRightIso
  dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom]
  infer_instance

/-- The projection is linear and cocontinuous in each variable. -/
theorem isCocontinuousBilinear_leftUnitProj :
    IsCocontinuousBilinear k (Functor.curry.obj C.leftUnitProj) where
  cocontinuousLinear_left a := by
    let e : tensorLeft (C.leftOnId.obj a).1 ≅ (Functor.curry.obj C.leftUnitProj).obj a :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
        simp
    have := C.preservesColimits_tensorLeft (C.leftOnId.obj a).1
    exact ⟨Functor.additive_of_iso e, Functor.linear_of_iso k e, preservesColimits_of_natIso e⟩
  cocontinuousLinear_right c := by
    let e : C.leftFunctor ⋙ tensorRight c ≅ (Functor.curry.obj C.leftUnitProj).flip.obj c :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
        change (C.central.left.map f).f ▷ c ≫ 𝟙 _ = 𝟙 _ ≫ ((C.central.left.map f).f ⊗ₘ 𝟙 c)
        simp
    have := C.preservesColimits_tensorRight c
    have : C.leftFunctor.Additive := C.central.left_additive
    have : C.leftFunctor.Linear k := C.central.left_linear
    have : PreservesColimitsOfSize.{v, v} C.leftFunctor := C.central.left_preservesColimits
    have h₁ := Functor.additive_of_iso e
    have h₂ := Functor.linear_of_iso k e
    have h₃ : PreservesColimitsOfSize.{v, v} _ := preservesColimits_of_natIso e
    exact ⟨h₁, h₂, h₃⟩

/-- Tensoring with the unit makes the identity algebra free of rank one over `A`. -/
theorem isEquivalence_unit_action_left :
    letI := restrictRightAction (CentralAlgebra.id A).rightFunctor (CentralAlgebra.id A).carrier
    ((MonoidalRightAction.curriedAction A.carrier (CentralAlgebra.id A).carrier).flip.obj
      (𝟙_ (CentralAlgebra.id A).carrier)).IsEquivalence :=
  letI := restrictRightAction (CentralAlgebra.id A).rightFunctor (CentralAlgebra.id A).carrier
  Functor.isEquivalence_of_iso (F := 𝟭 A.carrier)
    (NatIso.ofComponents (G := (MonoidalRightAction.curriedAction A.carrier
        (CentralAlgebra.id A).carrier).flip.obj (𝟙_ (CentralAlgebra.id A).carrier))
      (fun a ↦ (λ_ a).symm) fun f ↦ by
        change f ≫ (λ_ _).inv = (λ_ _).inv ≫ 𝟙_ A.carrier ◁ f
        simp)

/-- The projection is the balanced Deligne–Kelly product of the identity of `A` and `C`. -/
theorem isBalancedDeligneKellyProduct_leftUnit :
    letI := restrictRightAction (CentralAlgebra.id A).rightFunctor (CentralAlgebra.id A).carrier
    letI := restrictLeftAction C.leftFunctor C.carrier
    (middleBalancedFunctor C.leftUnitMiddle
      (fun a ↦ (C.isCocontinuousBilinear_leftUnitProj.cocontinuousLinear_left a).isRightExactLinear)
      (fun c ↦ (C.isCocontinuousBilinear_leftUnitProj.cocontinuousLinear_right
          c).isRightExactLinear)
      ).IsBalancedDeligneKellyProduct := by
  let := restrictRightAction (CentralAlgebra.id A).rightFunctor (CentralAlgebra.id A).carrier
  let := restrictLeftAction C.leftFunctor C.carrier
  have := C.isLocallyPresentable
  have := isEquivalence_unit_action_left (A := A)
  let P := middleBalancedFunctor C.leftUnitMiddle
    (fun a ↦ (C.isCocontinuousBilinear_leftUnitProj.cocontinuousLinear_left a).isRightExactLinear)
    (fun c ↦ (C.isCocontinuousBilinear_leftUnitProj.cocontinuousLinear_right c).isRightExactLinear)
  have : (P.toFunctor.obj (𝟙_ (CentralAlgebra.id A).carrier)).IsEquivalence :=
    Functor.isEquivalence_of_iso (F := 𝟭 C.carrier)
      (NatIso.ofComponents (fun c ↦ C.leftUnitRestrict.symm.app c)
        fun f ↦ C.leftUnitRestrict.inv.naturality f)
  exact BalancedFunctor.isBalancedDeligneKellyProduct_of_isEquivalence_left (B := P)
    (𝟙_ (CentralAlgebra.id A).carrier) C.isCocontinuousBilinear_leftUnitProj

end CentralAlgebra

namespace CentralAlgebraComposition

open CentralAlgebra

/-- The composite of the identity of `A` with `C` is `C`. -/
noncomputable def leftUnit : CentralAlgebraComposition (CentralAlgebra.id A) C C where
  proj := C.leftUnitProj
  cocontinuousBilinear := C.isCocontinuousBilinear_leftUnitProj
  middle := C.leftUnitMiddle
  middle_isMonoidal := inferInstance
  middle_crossing b p := by
    obtain ⟨x, c⟩ := p
    have h := DrinfeldCenter.leftPair_crossing_snd (X := A.carrier) C.central.left
      (C.central.left.obj b) x c
    refine (congrArg (· ≫ _)
      (DrinfeldCenter.leftPair_crossing_fst_inv (X := A.carrier) C.central.left b x c)).trans ?_
    change _ ≫ ((C.central.left.obj x).1 ⊗ c) ◁ ((ρ_ (C.central.left.obj b).1).hom ≫ 𝟙 _ ≫
        ((λ_ (C.central.left.obj b).1).inv ≫
          (DrinfeldCenter.unitImageIso C.central.left).hom ▷ (C.central.left.obj b).1)) =
      ((ρ_ (C.central.left.obj b).1).hom ≫ 𝟙 _ ≫
        ((λ_ (C.central.left.obj b).1).inv ≫
          (DrinfeldCenter.unitImageIso C.central.left).hom ▷ (C.central.left.obj b).1)) ▷
        ((C.central.left.obj x).1 ⊗ c) ≫ _
    simp only [Category.id_comp]
    refine Eq.trans ?_ ((congrArg (· ≫ _) (comp_whiskerRight _ _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h))).symm
    monoidal
  leftIso := C.leftUnitLeftIso
  leftIso_isMonoidal := inferInstance
  leftIso_crossing a p := by
    obtain ⟨x, c⟩ := p
    exact (DrinfeldCenter.leftPair_crossing_fst (X := A.carrier) C.central.left a x c).symm
  rightIso := C.leftUnitRightIso
  rightIso_isMonoidal := inferInstance
  rightIso_crossing e p := by
    obtain ⟨x, c⟩ := p
    have h := DrinfeldCenter.leftPair_crossing_snd (X := A.carrier) C.central.left
      (C.central.right.obj e) x c
    have hc : ((C.central.left.obj x).2.β (C.central.right.obj e).1).inv =
        ((C.central.right.obj e).2.β (C.central.left.obj x).1).hom :=
      (cancel_epi ((C.central.left.obj x).2.β (C.central.right.obj e).1).hom).1
        ((Iso.hom_inv_id _).trans (congrArg (fun f ↦ f.f) (C.central.centralize x e)).symm)
    change ((C.central.right.obj e).2.β ((C.central.left.obj x).1 ⊗ c)).hom ≫
        ((C.central.left.obj x).1 ⊗ c) ◁ (𝟙 _ ≫ ((λ_ (C.central.right.obj e).1).inv ≫
          (DrinfeldCenter.unitImageIso C.central.left).hom ▷ (C.central.right.obj e).1)) =
      (𝟙 _ ≫ ((λ_ (C.central.right.obj e).1).inv ≫
          (DrinfeldCenter.unitImageIso C.central.left).hom ▷ (C.central.right.obj e).1)) ▷
        ((C.central.left.obj x).1 ⊗ c) ≫ _
    simp only [Category.id_comp]
    refine Eq.trans ?_ h.symm
    rw [hc, (C.central.right.obj e).2.monoidal]
    monoidal
  universal := C.isBalancedDeligneKellyProduct_leftUnit

end CentralAlgebraComposition

end Canon
