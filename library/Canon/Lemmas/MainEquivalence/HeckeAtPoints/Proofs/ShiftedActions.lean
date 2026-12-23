import Canon.Lemmas.MainEquivalence.Crystals.TwoVariableShifts
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.ActionLaws

/-!
# Hecke actions of shifted sheaves

Actions of sheaves at a point preserve colimits in the sheaf.  So the action of a shift of a sheaf
is the shift of its action, and shifts of the structure sheaf act by shifts.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_actionAtPoint_shift_iso`: actions of shifted sheaves.
* `SatakeTheory.MainEquivalence.exists_actionAtPoint_iso_shift`: constant sheaves that shift.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory CartesianMonoidalCategory
  ClassicalLanglands DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsTheory
  LanglandsSpectral LanglandsStatement SatakeTheory.CoarseFunctor SSet Opposite
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : IsSatakeMap P Pd η S} {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  (hb : IsColourValue hS.1 hG b) (x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X))

include hH hb

/-- **Shifts of sheaves act by shifts** of their actions. -/
theorem nonempty_actionAtPoint_shift_iso
    {O O' : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌} {n : ℤ}
    (i : hoObj O' ≅ (shiftFunctor (StableHomotopy (isStableCategory_qcoh
      (spreadPrestack X BG (Labels.{u} 0)))) n).obj (hoObj O)) :
    Nonempty (hoActionAtPoint b x O' ≅ hoActionAtPoint b x O ⋙ shiftFunctor _ n) := by
  let T : (halfTwisted L : SSet.{u + 1}) ⊗
      (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⟶ halfTwisted L :=
    (lift (snd _ _) (fst _ _) ≫ b) ≫ atConstant L x
  have hT (a) : PreservesSmallColimits.{u} (lift (SSet.const a) (𝟙 _) ≫ T) := by
    have e : lift (SSet.const a) (𝟙 _) ≫ T = (lift (𝟙 _) (SSet.const a) ≫ b) ≫ atConstant L x := by
      simp only [T, ← Category.assoc, comp_lift, lift_fst, lift_snd]
    rw [e]
    exact PresentableObj.preservesSmallColimits_comp
      ((hb.preservesColimitsInEachVariable hH).1 a) (preservesSmallColimits_atConstant L x)
  have hC := isStableCategory_halfTwisted L
  have hA := isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} 0))
  have h (O) : (StableHomotopy.map₂ hC hA hC T).flip.obj (hoObj O) = hoActionAtPoint b x O := by
    refine (StableHomotopy.map₂_flip_obj T O).trans ?_
    simp only [T, ← Category.assoc, comp_lift, lift_fst, lift_snd]
    rfl
  obtain ⟨j⟩ := StableHomotopy.nonempty_map₂_shift_iso hT (hA := hC) (hC := hA) (hD := hC)
    (hoObj O) n
  rw [← h, ← h]
  exact ⟨(StableHomotopy.map₂ hC hA hC T).flip.mapIso i ≪≫ j⟩

/-- **Constant sheaves that shift** act by shifts. -/
theorem exists_actionAtPoint_iso_shift {E : sheafColours (point k)} {n : ℤ}
    (hE : ∀ (Y : Prestack k) (M N : qcohHo.obj (op Y)),
      IsShift (QCoh Y : SSet.{u + 1}) n M.as.as N.as.as →
        Nonempty ((toSheafColours Y).obj M ⊗ (LanglandsSpectral.colourPullback (toPoint Y)).obj E ≅
          (toSheafColours Y).obj N)) :
    ∃ O, Nonempty ((toSheafColours (spreadPrestack X BG (Labels.{u} 0))).obj (hoObj O) ≅
        (LanglandsSpectral.colourPullback (toPoint _)).obj E) ∧
      Nonempty (hoActionAtPoint b x O ≅ shiftFunctor _ n) := by
  obtain ⟨O, h⟩ := exists_sheafClass_eq (1 : SheafClasses (spreadPrestack X BG (Labels.{u} 0)))
  have hC := isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} 0))
  let N := (shiftFunctor (StableHomotopy hC) n).obj (hoObj O)
  have hN : IsShift (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) n O N.as.as :=
    let := suspensionHasShift hC
    (isShift_iff (suspensionShiftIso hC) hC n _ _).2 ⟨Iso.refl _⟩
  obtain ⟨i⟩ := hE _ (hoObj O) N hN
  obtain ⟨i'⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 h
  obtain ⟨j⟩ := nonempty_actionAtPoint_shift_iso hH (hS := hS) hb x (O := O) (O' := N.as.as)
    (n := n) (Iso.refl _)
  obtain ⟨j'⟩ := nonempty_actionAtPoint_iso_id hH (hS := hS) hb x h
  exact ⟨N.as.as, ⟨i.symm ≪≫ whiskerRightIso i' _ ≪≫ λ_ _⟩,
    ⟨j ≪≫ Functor.isoWhiskerRight j' _ ≪≫ Functor.leftUnitor _⟩⟩

end SatakeTheory.MainEquivalence

end
