import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.SheafWords
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.StepValues
import Canon.Lemmas.SatakeTheory.Tori.Mates.IdempotentWords

/-!
# Dualisable sheaves keep couniversal arrows

A dualisable sheaf acts on a module at one of its labels.  This keeps couniversal arrows, if the
unit at all labels acts by equivalences.

See more: Lurie, *Higher algebra*, Sections 4.2.1 and 4.6.1.

## Main result

* `SatakeTheory.CoarseFunctor.bijective_actHom_step`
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
  {m : ℕ} {𝒳 𝒩 : Type*} [Category* 𝒳] [Category* 𝒩]
  {r : 𝒳 ⥤ hoFunctor.obj (pullback (representationFamily.proj X W)
    (nerveMap (relabel ⋙ PlainOperator.colours)))}
  {r' : 𝒩 ⥤ hoFunctor.obj (pullback (representationFamily.proj X W)
    (nerveMap (relabel ⋙ PlainOperator.colours)))}
  (F : LinearHom (indexFunctor (pullback.snd (representationFamily.proj X W)
    (nerveMap (relabel ⋙ PlainOperator.colours)))) r r')
  (hr : IsTensored (indexFunctor (pullback.snd (representationFamily.proj X W)
    (nerveMap (relabel ⋙ PlainOperator.colours)))) r (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)
      (ForgetsColours m))
  (hr' : IsTensored (indexFunctor (pullback.snd (representationFamily.proj X W)
    (nerveMap (relabel ⋙ PlainOperator.colours)))) r' (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)
      (ForgetsColours m))
  {P : (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
    fibre (pullback.snd (representationFamily.proj X W)
      (nerveMap (relabel ⋙ PlainOperator.colours)))
        (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m))}
  (hP : P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W m ≫ (fibre _ _).ι)
  {P₁ : (QCoh (spreadPrestack X W (Labels.{u} 0)) : SSet.{u + 1}) ⟶
    fibre (pullback.snd (representationFamily.proj X W)
      (nerveMap (relabel ⋙ PlainOperator.colours)))
        (nerveEquiv.symm (labelled (steps.{u + 1} 1) m))}
  (hP₁ : P₁ ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W 0 ≫ (fibre _ _).ι)
  (ht : ForgetsColours m (toModuleAlone
    (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m) m)))
  (ht₁ : ForgetsColours m (toModuleAlone (labelled (steps.{u + 1} 1) m)))

include hP hP₁

/-- The unit at one label acts by an equivalence, if the unit at all labels does so. -/
theorem isEquivalence_act_step
    (h : ∀ O : (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌, sheafClass O = 1 →
      (act hr (((mapHo P ⋙ fibreToFiber _ _) ⋙ fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht).obj
        (hoObj O))).IsEquivalence) (j : Fin (m + 1))
    {D : (QCoh (spreadPrestack X W (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌} (hD : sheafClass D = 1) :
    (act hr (((mapHo P₁ ⋙ fibreToFiber _ _) ⋙
      fibreWord (actUpTo j (Fin.last 1)) ht₁).obj (hoObj D))).IsEquivalence := by
  obtain ⟨O, hO⟩ := exists_sheafClass_eq (1 : SheafClasses (spreadPrestack X W (Labels.{u} m)))
  obtain ⟨Q⟩ := nonempty_wordProduct_step (s := actUpTo j (Fin.last 1)) rfl (act_actUpTo j _ _) hP
    hP₁ ht ht₁ (A := O) (C := O) (D := D) (by rw [hO, hD, map_one, one_mul])
  have h := h O hO
  have := Functor.isEquivalence_of_iso (Q.actIso hr)
  exact Functor.isEquivalence_of_comp_left (act hr (((mapHo P ⋙ fibreToFiber _ _) ⋙
    fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht).obj (hoObj O))) _

/-- **Dualisable sheaves keep couniversal arrows**: a dualisable sheaf that acts at one label of a
module does so, if the unit at all labels acts by equivalences. -/
theorem bijective_actHom_step
    (h : ∀ O : (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌, sheafClass O = 1 →
      (act hr (((mapHo P ⋙ fibreToFiber _ _) ⋙ fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht).obj
        (hoObj O))).IsEquivalence)
    (h' : ∀ O : (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌, sheafClass O = 1 →
      (act hr' (((mapHo P ⋙ fibreToFiber _ _) ⋙
        fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht).obj (hoObj O))).IsEquivalence)
    (j : Fin (m + 1)) {V : sheafColours W} (hV : ∃ A, Nonempty (ExactPairing V A))
    {D : (QCoh (spreadPrestack X W (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hD : sheafClass D = pullbackClass (Tori.entryValue X W ⟨0⟩) (toSkeleton V))
    {U : (r ⋙ indexFunctor _).Fiber (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)}
    {n : (r' ⋙ indexFunctor _).Fiber (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)}
    {c : F.fibreFunctor.obj U ⟶ n}
    (hc : ∀ Z, Function.Bijective fun d : Z ⟶ U => F.fibreFunctor.map d ≫ c)
    (Z : (r ⋙ indexFunctor _).Fiber (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)) :
    let w := ((mapHo P₁ ⋙ fibreToFiber _ _) ⋙ fibreWord (actUpTo j (Fin.last 1)) ht₁).obj (hoObj D)
    Function.Bijective fun d : Z ⟶ hr.valueFiber w U =>
      F.fibreFunctor.map d ≫ actHom F hr hr' w c := by
  obtain ⟨M, hM⟩ := exists_sheafWords (X := X) (W := W) j
  obtain ⟨A, ⟨_⟩⟩ := hV
  let _ : ExactPairing A V := BraidedCategory.exactPairing_swap V A
  obtain ⟨D₀, h₀⟩ := exists_sheafClass_eq (1 : SheafClasses (spreadPrestack X W (Labels.{u} 0)))
  obtain ⟨i₀⟩ := hM hP₁ ht₁ (V := 𝟙_ _) (h₀.trans (map_one (pullbackClass _)).symm)
  obtain ⟨i⟩ := hM hP₁ ht₁ hD
  have := isEquivalence_act_step hr hP hP₁ ht ht₁ h j h₀
  have := isEquivalence_act_step hr' hP hP₁ ht ht₁ h' j h₀
  have := Functor.isEquivalence_of_iso (actIso hr i₀).symm
  have := Functor.isEquivalence_of_iso (actIso hr' i₀).symm
  exact bijective_actHom_of_iso F hr hr' i (M.bijective_actHom hr V F hr' A hc Z)

end SatakeTheory.CoarseFunctor
