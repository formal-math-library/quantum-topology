import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.SheafWords
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.StepValues
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.Seesaw
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.UnitColours

/-!
# Dual sheaves act by adjoint functors

A dualisable sheaf acts on a module at one of its labels.  If the structure sheaf acts by an
equivalence, this functor is left adjoint to the action of the dual sheaf.

See more: Lurie, *Higher algebra*, Sections 4.2.1 and 4.6.1.

## Main result

* `SatakeTheory.CoarseFunctor.nonempty_act_adjunction`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement SSet LanglandsSpectral SegalAction
open LanglandsTheory.RanTuples (Labels)
open LanglandsTheory.UnitAssociative (steps)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open LabelledOperator

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {m : ℕ} {𝒳 : Type*} [Category* 𝒳]
  {r : 𝒳 ⥤ hoFunctor.obj (pullback (representationFamily.proj X W)
    (nerveMap (relabel ⋙ PlainOperator.colours)))}
  (hr : IsTensored (indexFunctor (pullback.snd (representationFamily.proj X W)
    (nerveMap (relabel ⋙ PlainOperator.colours)))) r (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)
      (ForgetsColours m))
  {P : (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
    fibre (pullback.snd (representationFamily.proj X W)
      (nerveMap (relabel ⋙ PlainOperator.colours)))
        (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m))}
  (hP : P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W m ≫ (fibre _ _).ι)
  (ht : ForgetsColours m (toModuleAlone
    (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m) m)))

include hP

/-- **Dual sheaves at one label act by adjoint functors**, if the structure sheaf acts by an
equivalence. -/
theorem nonempty_act_adjunction
    [(act hr (((mapHo P ⋙ fibreToFiber _ _) ⋙ fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht).obj
      (hoObj (structureSheaf _)))).IsEquivalence]
    (j : Labels.{u} m) (V A : sheafColours W) [ExactPairing V A]
    {O O' : (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = pullbackClass (Tori.entryValue X W j) (toSkeleton V))
    (hO' : sheafClass O' = pullbackClass (Tori.entryValue X W j) (toSkeleton A)) :
    Nonempty (act hr (((mapHo P ⋙ fibreToFiber _ _) ⋙
        fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht).obj (hoObj O)) ⊣
      act hr (((mapHo P ⋙ fibreToFiber _ _) ⋙
        fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht).obj (hoObj O'))) := by
  obtain ⟨P₁, hP₁⟩ : ∃ P₁ : (QCoh (spreadPrestack X W (Labels.{u} 0)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X W)
        (nerveMap (relabel ⋙ PlainOperator.colours)))
          (nerveEquiv.symm (labelled (steps.{u + 1} 1) m)),
      P₁ ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W 0 ≫ (fibre _ _).ι := by
    obtain ⟨c, hc⟩ := exists_fibre_iso_of_isPullback (IsPullback.of_hasPullback
      (representationFamily.proj X W) (nerveMap (relabel ⋙ PlainOperator.colours)))
      (s := nerveEquiv.symm (labelled (steps.{u + 1} 1) m))
      (v := nerveEquiv.symm (LanglandsTheory.RanTuples.wholeObj.{u} 0)) (ComposableArrows.ext₀ rfl)
    exact ⟨fromSpreadSheaves X W 0 ≫ c.inv, by rw [Category.assoc, ← hc, c.inv_hom_id_assoc]⟩
  have ht₁ : ForgetsColours m (toModuleAlone (labelled (steps.{u + 1} 1) m)) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ := exists_sheafWords (X := X) (W := W) j.down
  have h₁ := sheafClass_structureSheaf (spreadPrestack X W (Labels.{u} m))
  let U := act hr (((mapHo P ⋙ fibreToFiber _ _) ⋙
    fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht).obj (hoObj (structureSheaf _)))
  -- the structure sheaf acts as the identity
  obtain ⟨μ, -⟩ := exists_act_structureSheaf_iso hr hP ht
  let i₁ : U ≅ 𝟭 _ := U.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft U U.asEquivalence.unitIso ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight μ _ ≪≫ U.asEquivalence.unitIso.symm
  -- the sheaves at the label act by words
  have key (V : sheafColours W) {O} (hO : sheafClass O =
      pullbackClass (Tori.entryValue X W j) (toSkeleton V)) : Nonempty (act hr (M.word.obj V) ≅
        act hr (((mapHo P ⋙ fibreToFiber _ _) ⋙
          fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht).obj (hoObj O))) := by
    obtain ⟨D, hD⟩ := exists_sheafClass_eq
      (pullbackClass (Tori.entryValue X W (⟨0⟩ : Labels.{u} 0)) (toSkeleton V))
    obtain ⟨i⟩ := hM hP₁ ht₁ hD
    obtain ⟨Q⟩ := nonempty_wordProduct_step (s := actUpTo j.down (Fin.last 1)) rfl
      (act_actUpTo j.down _ _) hP hP₁ ht ht₁ (A := O) (C := structureSheaf _) (D := D) (by
        rw [hO, h₁, hD, one_mul, pullbackClass_pullbackClass, Tori.spreadDiagonal_entryValue])
    exact ⟨(Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight i₁.symm _ ≪≫
      Functor.isoWhiskerLeft U (actIso hr i) ≪≫ (Q.actIso hr).symm⟩
  obtain ⟨i⟩ := key V hO
  obtain ⟨i'⟩ := key A hO'
  obtain ⟨i₀⟩ := key (𝟙_ _) (h₁.trans (map_one (pullbackClass _)).symm)
  have := Functor.isEquivalence_of_iso i₀.symm
  let T := act hr (M.word.obj (𝟙_ _))
  let i₂ : T.inv ≅ 𝟭 _ := T.inv.rightUnitor.symm ≪≫
    Functor.isoWhiskerLeft T.inv (i₀ ≪≫ i₁).symm ≪≫ T.asEquivalence.counitIso
  exact ⟨((M.dualAdjunction hr A V).ofNatIsoLeft i).ofNatIsoRight
    (Functor.isoWhiskerRight i₂ _ ≪≫ Functor.leftUnitor _ ≪≫ i')⟩

end SatakeTheory.CoarseFunctor

end
