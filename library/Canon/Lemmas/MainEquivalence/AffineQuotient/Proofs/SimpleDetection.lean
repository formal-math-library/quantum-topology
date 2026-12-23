import Canon.Lemmas.LanglandsSpectral.RK1.Component.Proofs.KernelRigidity
import Canon.Lemmas.MainEquivalence.LeviWeights.Proofs.GlobalSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.ReductiveWeights

/-!
# Sheaves of irreducible representations detect sheaves

On the classifying stack of a connected reductive group a sheaf is zero if it has no maps from the
shifts of the sheaves of irreducible representations.

## Main result

* `MainEquivalence.isZero_of_forall_simple`: detection.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor
open Limits (IsZero)
open SatakeTheory.MainEquivalence (isZero_of_unit_shift)

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {H : Type u} [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H) {Z : Prestack k}
  {η : classifyingPoints k H ⟶ Z.obj} (hη : IsClassifyingStack k H η)

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback commShiftRightColours

include hH hη

/-- **Sheaves of irreducible representations detect zero.** -/
theorem isZero_of_forall_simple {C : ColoursQCoh hm Z}
    (h : ∀ (U : FDComod.{u, u} k H) [Simple U] (x : ColoursQCoh hm Z),
      IsRepresentationClass η (degreeZero U) (toSkeleton x) → ∀ (n : ℤ) (f : x⟦n⟧ ⟶ C), f = 0) :
    IsZero C := by
  obtain ⟨L, V, x, l₀, hV, -, hd, hw⟩ := exists_hasWeights_of_simples hH hη
  have : IsIso (prod.lift (𝟙 Z) (toPoint Z)) := ⟨prod.fst _ _, prod.lift_fst _ _,
    prod.hom_ext (by rw [Category.assoc, prod.lift_fst, Category.comp_id, Category.id_comp])
      (toPoint_ext _ _)⟩
  have hs := hw (𝟙 Z) (toPoint Z) (isPointwiseEquivalence_of_isIso _) x fun l =>
    (DerivedPoint.pullbackClass_id_apply _).symm
  refine hs.isZero C fun l M => ?_
  let Φ : ColoursQCoh hm (point k) ⥤ ColoursQCoh hm Z :=
    pullbackColourMap hm (toPoint Z) ⋙ tensorRight (x l)
  have : Φ.IsLeftAdjoint := hs.isLeftAdjoint l
  let adj := Adjunction.ofIsLeftAdjoint Φ
  have hC : IsZero (Φ.rightAdjoint.obj C) := isZero_of_unit_shift _ fun n f => by
    let i : Φ.obj ((𝟙_ (ColoursQCoh hm (point k)))⟦n⟧) ≅ (show ColoursQCoh hm Z from x l)⟦n⟧ :=
      (Φ.commShiftIso n).app _ ≪≫ (shiftFunctor _ n).mapIso
        ((tensorRight (show ColoursQCoh hm Z from x l)).mapIso
          (Functor.Monoidal.εIso (pullbackColourMap hm (toPoint Z))).symm ≪≫ λ_ _)
    have := (hV l).1
    rw [← (adj.homEquiv _ _).symm.apply_eq_iff_eq, ← cancel_epi i.inv,
      h (V l) (x l) (hV l).2 n (i.inv ≫ _), h (V l) (x l) (hV l).2 n (i.inv ≫ _)]
  exact (adj.homEquiv _ _).subsingleton_congr.2 ⟨fun a b => hC.eq_of_tgt a b⟩

end MainEquivalence

end
