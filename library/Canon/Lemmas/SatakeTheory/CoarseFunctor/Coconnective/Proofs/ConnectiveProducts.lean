import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.Seesaw
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.StructureSheafMaps
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.ClassTensor

/-!
# Sheaves bounded above by their products with connective sheaves

Let `q` be the map to a stack `Y` with affine diagonal from the affine of one of its points. By the
projection formula `q_* q^* N` is the product of `N` with the connective sheaf `q_* O`, so its
cohomology is that of the value of `N` at the point. Hence a sheaf `N` is bounded above if the
cohomology of its products with connective sheaves is, with one bound.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.10.

## Main results

* `SatakeTheory.CoarseFunctor.exists_tensorClass_hom_equiv`: the projection formula.
* `SatakeTheory.CoarseFunctor.connectiveHo_of_tensorClass`: the bound.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory InfinityCat InfinityCat.Operators
open DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {S Y : Prestack k}

/-- **The projection formula for an affine left fibration**: maps between pullbacks are maps to the
product with a connective sheaf. -/
theorem exists_tensorClass_hom_equiv {q : S ⟶ Y} (hq : leftFibrations (Hom.points q))
    (ha : IsAffineMorphism (Hom.points q)) :
    ∃ A ∈ connectiveSheaves Y, ∀ M N : qcohHo.obj (op Y),
      Nonempty ((M ⟶ (tensorClass (sheafClass A)).obj N) ≃
        ((sheafPullback q).obj M ⟶ (sheafPullback q).obj N)) := by
  have := quasicategory_dgAlgebra k
  let K (Z : Prestack k) := toSheafColours Z
  have hK (Z) : (K Z).IsEquivalence := isEquivalence_underlyingToColours _
  obtain ⟨Γ, adj, ⟨θ⟩⟩ :=
    exists_iso_tensorRight_of_affine (isCoCartesianFamily_moduleFamilyProj k) q hq ha
  obtain ⟨R, adjR, -, hR⟩ := exists_adjunction_of_isAffineMorphism ha
  let κ : K Y ⋙ colourPullback q ≅ sheafPullback q ⋙ K S :=
    underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback q)
  let ρ : Γ ⋙ (K Y).inv ≅ (K S).inv ⋙ R :=
    ((K Y).asEquivalence.toAdjunction.comp adj).rightAdjointUniq
      ((adjR.comp (K S).asEquivalence.toAdjunction).ofNatIsoLeft κ.symm)
  obtain ⟨u⟩ : Nonempty ((K S).obj (hoObj (structureSheaf S)) ≅ 𝟙_ _) :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (sheafClass_structureSheaf S)
  let A : (QCoh Y : SSet.{u + 1}) _⦋0⦌ := (R.obj (hoObj (structureSheaf S))).as.as
  let a : Γ.obj (𝟙_ _) ≅ (K Y).obj (hoObj A) :=
    Γ.mapIso u.symm ≪≫ ((K Y).asEquivalence.counitIso.app _).symm ≪≫
      (K Y).mapIso (ρ.app _ ≪≫ R.mapIso ((K S).asEquivalence.unitIso.app _).symm)
  obtain ⟨τ⟩ := nonempty_toSheafColours_comp_tensorRight_iso ((K Y).obj (hoObj A))
  refine ⟨A, mem_connectiveFrom_connectiveSheaves_iff.1 (hR 0 _
    (mem_connectiveFrom_connectiveSheaves_iff.2 (isLineBundle_structureSheaf S).1)), fun M N => ?_⟩
  exact ⟨(Functor.FullyFaithful.ofFullyFaithful (K Y)).homEquiv.trans
    (((τ.symm.app N ≪≫ whiskerLeftIso _ a.symm ≪≫ θ.symm.app _).homToEquiv.trans
      (adj.homEquiv _ _).symm).trans (((κ.app M).homCongr (κ.app N)).trans
        (Functor.FullyFaithful.ofFullyFaithful (K S)).homEquiv.symm))⟩

/-- **Sheaves bounded above**: a sheaf on a perfect stack is so if the cohomology of its products
with connective sheaves is, with one bound. -/
theorem connectiveHo_of_tensorClass (hY : IsPerfectArtinStack Y)
    {E N : StableHomotopy (isStableCategory_qcoh Y)} (hE : sheafClass E.as.as = 1) {n : ℤ}
    (h : ∀ A : (QCoh Y : SSet.{u + 1}) _⦋0⦌, A ∈ connectiveSheaves Y → ∀ i > n,
      Subsingleton (E⟦-i⟧ ⟶ (tensorClass (sheafClass A)).obj N)) :
    connectiveHo Y (N⟦n⟧ : StableHomotopy (isStableCategory_qcoh Y)) := fun y a m hm => by
  have hT := isEquivalence_toAnimated k
  have hC := isStableCategory_qcoh Y
  let q := pointSlice.toBase Y y.1.1
  obtain ⟨A, hA, e⟩ := exists_tensorClass_hom_equiv (q := q)
    (pointSlice.leftFibrations_points Y y.1.1) (isAffineMorphism_forget_points hT hY.1.2.1 y.1.1)
  let := suspensionHasShift hC
  obtain ⟨i⟩ := sheafClass_eq_iff.1 (hE.trans (sheafClass_structureSheaf Y).symm)
  have hs : IsShift (QCoh Y : SSet.{u + 1}) (m - n) (structureSheaf Y) (E⟦m - n⟧).as.as :=
    (isShift_iff (suspensionShiftIso hC) hC _ _ _).2 ⟨(shiftFunctor _ _).mapIso i.symm⟩
  have hN : IsShift (QCoh Y : SSet.{u + 1}) n N.as.as (N⟦n⟧).as.as :=
    (isShift_iff (suspensionShiftIso hC) hC _ _ _).2 ⟨Iso.refl _⟩
  have hv := congrArg
    (fun T : SemifreeTuple k => ∀ a, (T.obj a).toDGModule.HomologyVanishes (m - n))
    ((valueTuple_pullback q N.as.as _).trans
      (congrArg (valueTuple Y N.as.as) (pointSlice.dgPointsMap_identityDGPoint Y y)))
  refine (homologyVanishes_valueTuple_iff_of_isShift hN y m).2 (hv.mp
    ((subsingleton_hom_iff_homologyVanishes (pointSlice.isStronglyInitial_identityDGPoint Y y hT)
      (underlyingPullback_structureSheaf q ▸ isShift_underlyingPullback q hs)).1 ?_)) a
  obtain ⟨e⟩ := e ((shiftFunctor (StableHomotopy (isStableCategory_qcoh Y)) (m - n)).obj E) N
  exact e.subsingleton_congr.1 (neg_sub n m ▸ h A hA (n - m) (by lia))

end SatakeTheory.CoarseFunctor

end
