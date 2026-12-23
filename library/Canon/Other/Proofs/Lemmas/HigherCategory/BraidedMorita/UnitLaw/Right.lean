import Canon.Other.Proofs.Category.ReverseBraided
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.FreeFactor
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.UnitLaw.Basic

/-!
# The right unit law for composites of central algebras

An `A`-`B`-central algebra `C` is the composite of itself with the identity of `B`: a pair `(c, b)`
goes to `c ⊗ R b` for the central functor `R` of the reverse of `B`.
-/

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k} (C : CentralAlgebra A B)

/-- Crossings which agree after two restrictions intertwine the composite of one with the inverse
of the other. -/
theorem crossing_comp_restrictions {T : Type*} [Category T] [MonoidalCategory T] {Y Z Z' p : T}
    (w : Y ≅ Z) (l : Y ⟶ Z') {M : Z ⊗ p ⟶ p ⊗ Z} {N : Z' ⊗ p ⟶ p ⊗ Z'} {K : Y ⊗ p ⟶ p ⊗ Y}
    (h₁ : w.hom ▷ p ≫ M = K ≫ p ◁ w.hom) (h₂ : l ▷ p ≫ N = K ≫ p ◁ l) :
    M ≫ p ◁ (w.inv ≫ l) = (w.inv ≫ l) ▷ p ≫ N := by
  rw [← cancel_epi (w.hom ▷ p), reassoc_of% h₁, ← MonoidalCategory.whiskerLeft_comp,
    Iso.hom_inv_id_assoc, ← h₂, ← comp_whiskerRight_assoc, Iso.hom_inv_id_assoc]

namespace CentralAlgebra

/-- The central functor on the reverse of `B` is braided. -/
@[instance_reducible]
noncomputable def rightBraidedOnRev :
    @Functor.Braided B.carrier _ _ (reverseBraidedCategory B.carrier) _ _ _ _ C.central.right :=
  @Functor.Braided.mk B.carrier _ _ (reverseBraidedCategory B.carrier) _ _ _ _ C.central.right
    C.central.rightMonoidal fun x y ↦ C.central.right_braided x y

/-- The central functor of the reverse of `B`, on the category underlying the identity of `B`. -/
noncomputable def rightOnId : (CentralAlgebra.id B).carrier ⥤ DrinfeldCenter C.carrier :=
  C.central.right

noncomputable instance : C.rightOnId.Monoidal :=
  inferInstanceAs C.central.right.Monoidal

/-- The projection `(c, b) ↦ c ⊗ R b`. -/
noncomputable abbrev rightUnitProj : C.carrier × (CentralAlgebra.id B).carrier ⥤ C.carrier :=
  DrinfeldCenter.rightPair C.rightOnId

/-- The restriction of the projection to the first factor is the identity. -/
noncomputable def rightUnitRestrict :
    inclLeft C.carrier (CentralAlgebra.id B).carrier ⋙ C.rightUnitProj ≅ 𝟭 C.carrier :=
  (DrinfeldCenter.inclLeftRightPairIso C.rightOnId).symm

instance rightUnitRestrict_isMonoidal : NatTrans.IsMonoidal C.rightUnitRestrict.hom :=
  inferInstanceAs (NatTrans.IsMonoidal (DrinfeldCenter.inclLeftRightPairIso C.rightOnId).inv)

/-- The central functor of the reverse of `B` is the restriction of the projection to the second
factor. -/
noncomputable def rightUnitRightIso :
    C.rightFunctor ≅ (CentralAlgebra.id B).rightFunctor ⋙
      inclRight C.carrier (CentralAlgebra.id B).carrier ⋙ C.rightUnitProj :=
  NatIso.ofComponents (fun b ↦ (DrinfeldCenter.inclRightRightPairIso C.rightOnId).app b)
    fun f ↦ (DrinfeldCenter.inclRightRightPairIso C.rightOnId).hom.naturality f

instance : NatTrans.IsMonoidal C.rightUnitRightIso.hom where
  unit := by
    refine (NatTrans.IsMonoidal.unit
      (τ := (DrinfeldCenter.inclRightRightPairIso C.rightOnId).hom)).trans ?_
    rw [Functor.LaxMonoidal.comp_ε (F := (CentralAlgebra.id B).rightFunctor), id_rightFunctor_ε B]
    exact ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)).symm
  tensor x y := by
    refine (NatTrans.IsMonoidal.tensor
      (τ := (DrinfeldCenter.inclRightRightPairIso C.rightOnId).hom) x y).trans ?_
    refine congrArg (_ ≫ ·) ?_
    rw [Functor.LaxMonoidal.comp_μ (F := (CentralAlgebra.id B).rightFunctor), id_rightFunctor_μ]
    exact ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)).symm

/-- The two restrictions of the projection to images of `B` agree. -/
noncomputable def rightUnitMiddleAux :
    (C.rightOnId ⋙ DrinfeldCenter.forget C.carrier) ⋙
        inclLeft C.carrier (CentralAlgebra.id B).carrier ⋙ C.rightUnitProj ≅
      inclRight C.carrier (CentralAlgebra.id B).carrier ⋙ C.rightUnitProj :=
  Functor.isoWhiskerLeft _ C.rightUnitRestrict ≪≫ Functor.rightUnitor _ ≪≫
    DrinfeldCenter.inclRightRightPairIso C.rightOnId

instance : NatTrans.IsMonoidal C.rightUnitMiddleAux.hom := by
  unfold rightUnitMiddleAux
  dsimp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom]
  infer_instance

/-- The two images of `B` in the pairs agree. -/
noncomputable def rightUnitMiddle :
    C.rightFunctor ⋙ inclLeft C.carrier (CentralAlgebra.id B).carrier ⋙ C.rightUnitProj ≅
      (CentralAlgebra.id B).leftFunctor ⋙
        inclRight C.carrier (CentralAlgebra.id B).carrier ⋙ C.rightUnitProj :=
  NatIso.ofComponents (fun b ↦ C.rightUnitMiddleAux.app b)
    fun f ↦ C.rightUnitMiddleAux.hom.naturality f

instance : NatTrans.IsMonoidal C.rightUnitMiddle.hom where
  unit := by
    refine (NatTrans.IsMonoidal.unit (τ := C.rightUnitMiddleAux.hom)).trans ?_
    rw [Functor.LaxMonoidal.comp_ε (F := (CentralAlgebra.id B).leftFunctor), id_leftFunctor_ε B]
    exact ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)).symm
  tensor x y := by
    refine (NatTrans.IsMonoidal.tensor (τ := C.rightUnitMiddleAux.hom) x y).trans ?_
    refine congrArg (_ ≫ ·) ?_
    rw [Functor.LaxMonoidal.comp_μ (F := (CentralAlgebra.id B).leftFunctor), id_leftFunctor_μ]
    exact ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)).symm

/-- The central functor of `A` is the restriction of the projection through `C`. -/
noncomputable def rightUnitLeftIso :
    C.leftFunctor ≅
      C.leftFunctor ⋙ inclLeft C.carrier (CentralAlgebra.id B).carrier ⋙ C.rightUnitProj :=
  (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ C.rightUnitRestrict.symm

instance : NatTrans.IsMonoidal C.rightUnitLeftIso.hom := by
  unfold rightUnitLeftIso
  dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom]
  infer_instance

/-- The projection is linear and cocontinuous in each variable. -/
theorem isCocontinuousBilinear_rightUnitProj :
    IsCocontinuousBilinear k (Functor.curry.obj C.rightUnitProj) where
  cocontinuousLinear_left c := by
    let e : C.rightFunctor ⋙ tensorLeft c ≅ (Functor.curry.obj C.rightUnitProj).obj c :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
        change c ◁ (C.central.right.map f).f ≫ 𝟙 _ = 𝟙 _ ≫ (𝟙 c ⊗ₘ (C.central.right.map f).f)
        simp
    have := C.preservesColimits_tensorLeft c
    have : C.rightFunctor.Additive := C.central.right_additive
    have : C.rightFunctor.Linear k := C.central.right_linear
    have : PreservesColimitsOfSize.{v, v} C.rightFunctor := C.central.right_preservesColimits
    have h₁ := Functor.additive_of_iso e
    have h₂ := Functor.linear_of_iso k e
    have h₃ : PreservesColimitsOfSize.{v, v} _ := preservesColimits_of_natIso e
    exact ⟨h₁, h₂, h₃⟩
  cocontinuousLinear_right b := by
    let e : tensorRight (C.rightOnId.obj b).1 ≅ (Functor.curry.obj C.rightUnitProj).flip.obj b :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
        simp
    have := C.preservesColimits_tensorRight (C.rightOnId.obj b).1
    exact ⟨Functor.additive_of_iso e, Functor.linear_of_iso k e, preservesColimits_of_natIso e⟩

/-- Tensoring with the unit makes the identity algebra free of rank one over `B`. -/
theorem isEquivalence_unit_action_right :
    letI := restrictLeftAction (CentralAlgebra.id B).leftFunctor (CentralAlgebra.id B).carrier
    ((MonoidalLeftAction.curriedAction B.carrier (CentralAlgebra.id B).carrier).flip.obj
      (𝟙_ (CentralAlgebra.id B).carrier)).IsEquivalence :=
  letI := restrictLeftAction (CentralAlgebra.id B).leftFunctor (CentralAlgebra.id B).carrier
  Functor.isEquivalence_of_iso (F := 𝟭 B.carrier)
    (NatIso.ofComponents (G := (MonoidalLeftAction.curriedAction B.carrier
        (CentralAlgebra.id B).carrier).flip.obj (𝟙_ (CentralAlgebra.id B).carrier))
      (fun b ↦ (ρ_ b).symm) fun f ↦ by
        change f ≫ (ρ_ _).inv = (ρ_ _).inv ≫ f ▷ 𝟙_ B.carrier
        simp)

/-- The projection is the balanced Deligne–Kelly product of `C` and the identity of `B`. -/
theorem isBalancedDeligneKellyProduct_rightUnit :
    letI := restrictRightAction C.rightFunctor C.carrier
    letI := restrictLeftAction (CentralAlgebra.id B).leftFunctor (CentralAlgebra.id B).carrier
    (middleBalancedFunctor C.rightUnitMiddle
      (fun c ↦
        (C.isCocontinuousBilinear_rightUnitProj.cocontinuousLinear_left c).isRightExactLinear)
      (fun b ↦
        (C.isCocontinuousBilinear_rightUnitProj.cocontinuousLinear_right b).isRightExactLinear)
      ).IsBalancedDeligneKellyProduct := by
  let := restrictRightAction C.rightFunctor C.carrier
  let := restrictLeftAction (CentralAlgebra.id B).leftFunctor (CentralAlgebra.id B).carrier
  have := C.isLocallyPresentable
  have := isEquivalence_unit_action_right (B := B)
  let P := middleBalancedFunctor C.rightUnitMiddle
    (fun c ↦ (C.isCocontinuousBilinear_rightUnitProj.cocontinuousLinear_left c).isRightExactLinear)
    (fun b ↦ (C.isCocontinuousBilinear_rightUnitProj.cocontinuousLinear_right b).isRightExactLinear)
  have : (P.toFunctor.flip.obj (𝟙_ (CentralAlgebra.id B).carrier)).IsEquivalence :=
    Functor.isEquivalence_of_iso (F := 𝟭 C.carrier)
      (NatIso.ofComponents (fun c ↦ C.rightUnitRestrict.symm.app c)
        fun f ↦ C.rightUnitRestrict.inv.naturality f)
  exact BalancedFunctor.isBalancedDeligneKellyProduct_of_isEquivalence_right (B := P)
    (𝟙_ (CentralAlgebra.id B).carrier) C.isCocontinuousBilinear_rightUnitProj

end CentralAlgebra

namespace CentralAlgebraComposition

open CentralAlgebra

/-- The composite of `C` with the identity of `B` is `C`. -/
noncomputable def rightUnit : CentralAlgebraComposition C (CentralAlgebra.id B) C where
  proj := C.rightUnitProj
  cocontinuousBilinear := C.isCocontinuousBilinear_rightUnitProj
  middle := C.rightUnitMiddle
  middle_isMonoidal := inferInstance
  middle_crossing b p := by
    obtain ⟨c, x⟩ := p
    let R := C.central.right
    let w : (R.obj b).1 ≅ (R.obj b).1 ⊗ (R.obj (𝟙_ B.carrier)).1 :=
      (ρ_ (R.obj b).1).symm ≪≫ whiskerLeftIso _ (DrinfeldCenter.unitImageIso R)
    have h₁ := @DrinfeldCenter.rightPair_crossing_fst C.carrier _ _ B.carrier _ _
      (reverseBraidedCategory B.carrier) R C.rightBraidedOnRev (R.obj b) x c
    have h₂ := @DrinfeldCenter.rightPair_crossing_snd_inv C.carrier _ _ B.carrier _ _
      (reverseBraidedCategory B.carrier) R C.rightBraidedOnRev b x c
    let K : (R.obj b).1 ⊗ c ⊗ (R.obj x).1 ⟶ (c ⊗ (R.obj x).1) ⊗ (R.obj b).1 :=
      𝟙 _ ⊗≫ ((R.obj b).2.β c).hom ▷ (R.obj x).1 ⊗≫ c ◁ ((R.obj x).2.β (R.obj b).1).inv ⊗≫ 𝟙 _
    refine Eq.trans ?_ ((crossing_comp_restrictions w (λ_ (R.obj b).1).inv
      (K := K) (h₁.trans ?_) (h₂.trans ?_)).trans ?_)
    · change _ ≫ (c ⊗ (R.obj x).1) ◁ (w.inv ≫ 𝟙 _ ≫ (λ_ (R.obj b).1).inv) = _
      simp only [Category.id_comp]
      rfl
    · simp only [K, w, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
      monoidal
    · simp only [K]
      monoidal
    · change _ = (w.inv ≫ 𝟙 _ ≫ (λ_ (R.obj b).1).inv) ▷ (c ⊗ (R.obj x).1) ≫ _
      simp only [Category.id_comp]
      rfl
  leftIso := C.rightUnitLeftIso
  leftIso_isMonoidal := inferInstance
  leftIso_crossing a p := by
    obtain ⟨c, x⟩ := p
    let R := C.central.right
    let Y := C.central.left.obj a
    have h := @DrinfeldCenter.rightPair_crossing_fst C.carrier _ _ B.carrier _ _
      (reverseBraidedCategory B.carrier) R C.rightBraidedOnRev Y x c
    have hc : ((R.obj x).2.β Y.1).inv = (Y.2.β (R.obj x).1).hom :=
      (cancel_mono ((R.obj x).2.β Y.1).hom).1
        ((Iso.inv_hom_id _).trans (congrArg (fun f ↦ f.f) (C.central.centralize a x)).symm)
    change (Y.2.β (c ⊗ (R.obj x).1)).hom ≫ (c ⊗ (R.obj x).1) ◁
        (𝟙 _ ≫ ((ρ_ Y.1).inv ≫ Y.1 ◁ (DrinfeldCenter.unitImageIso R).hom)) =
      (𝟙 _ ≫ ((ρ_ Y.1).inv ≫ Y.1 ◁ (DrinfeldCenter.unitImageIso R).hom)) ▷
        (c ⊗ (R.obj x).1) ≫ _
    simp only [Category.id_comp]
    refine Eq.trans ?_ h.symm
    rw [hc, Y.2.monoidal]
    monoidal
  rightIso := C.rightUnitRightIso
  rightIso_isMonoidal := inferInstance
  rightIso_crossing e p := by
    obtain ⟨c, x⟩ := p
    exact (@DrinfeldCenter.rightPair_crossing_snd C.carrier _ _ B.carrier _ _
      (reverseBraidedCategory B.carrier) C.central.right C.rightBraidedOnRev e x c).symm
  universal := C.isBalancedDeligneKellyProduct_rightUnit

end CentralAlgebraComposition

end Canon
