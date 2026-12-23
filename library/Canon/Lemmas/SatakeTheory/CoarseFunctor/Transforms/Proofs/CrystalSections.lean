import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.Proofs.ModuleSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Proofs.PointCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.Acyclic
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.LineTwists

/-!
# Crystals without sections

A crystal on an affine space has no cohomology if it has no sections in any degree.  The sections of
a crystal twisted by the exponential of a function are the maps from the inverse exponential.

## Main results

* `SatakeTheory.Transforms.isAcyclic_of_subsingleton_sections`
* `SatakeTheory.Transforms.subsingleton_sections_functionTwist`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory DerivedGeometry DerivedGeometry.ClassicalPrestack
open SatakeTheory.CoarseFunctor LanglandsStatement LanglandsSpectral InfinityCat SSet Simplicial
open DerivedGeometry.Prestack hiding deRham

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k]

/-- **Crystals on the point without sections** are zero. -/
theorem Crystals.isZero_of_subsingleton_sections {V : Crystals (base k)}
    (h : ∀ n : ℤ, Subsingleton ((𝟙_ (Crystals (base k)))⟦n⟧ ⟶ V)) : IsZero V := by
  have := quasicategory_dgAlgebra k
  have hp : IsStronglyInitial (groundPoint k) :=
    (isStronglyInitial_dgPoint_iff (point k) trivialFibrations_point (groundPoint k)).1
      (isStronglyInitial_groundSemifree k)
  obtain ⟨i⟩ := nonempty_ofPoint_iso (k := k)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh (point k))
    (hD := isStableCategory_qcoh (base k).deRham)
    (preservesSmallColimits_underlyingPullback_field (toPoint (base k).deRham))
  let : (ofPoint k).CommShift ℤ := inferInstanceAs ((hoPull _ ⋙ ofStable _).CommShift ℤ)
  let W := (ofPoint k).objPreimage V
  let j : (ofPoint k).obj W ≅ V := (ofPoint k).objObjPreimageIso V
  have hW (n : ℤ) : Subsingleton ((unitObject (point k))⟦n⟧ ⟶ W) :=
    ((Functor.FullyFaithful.ofFullyFaithful (ofPoint k)).homEquiv.trans
      ((((ofPoint k).commShiftIso n).app _ ≪≫ (shiftFunctor _ n).mapIso i).homCongr
        j)).subsingleton_congr.2 (h n)
  have hW' (a) (n : ℤ) :
      ((valueTuple _ W.as.as (groundPoint k)).obj a).toDGModule.HomologyVanishes n :=
    (subsingleton_hom_iff_homologyVanishes hp (isShift_unitObject n) (M := W.as.as)).1 (hW n) a
  obtain ⟨t, ht⟩ := exists_tStructure_of_isStronglyInitial hp
  have h₀ : t.IsLE W 0 := ⟨(ht 0 W).1.2 fun a m _ => hW' a m⟩
  have h₁ : t.IsGE W 1 := ⟨(ht 1 W).2.2 fun a m _ => hW' a m⟩
  exact ((ofPoint k).map_isZero (t.isZero W 0 1 (by lia))).of_iso j.symm

/-- **Crystals on an affine space without sections** have no cohomology. -/
theorem isAcyclic_of_subsingleton_sections {n : ℕ} {M : Crystals (schemePoints (affineSpace k n))}
    (h : ∀ j : ℤ, Subsingleton ((𝟙_ (Crystals (schemePoints (affineSpace k n))))⟦j⟧ ⟶ M)) :
    IsAcyclic (schemePoints (affineSpace k n)).toFinal M := by
  let w := (schemePoints (affineSpace k n)).toFinal
  have h₀ : IsProduct (BasedFunctor.id _) w :=
    have : IsIso (base k).pointsProjection := inferInstanceAs (IsIso (𝟙 (nerve (CommAlgCat k))))
    have : IsIso (ClassicalPrestack.pointsMap
      (BasedFunctor.id (schemePoints (affineSpace k n)).toBasedCategory)) :=
      inferInstanceAs (IsIso (𝟙 _))
    IsPullback.of_horiz_isIso ⟨rfl⟩
  have := h₀.isLeftAdjoint_pull
  let A := Adjunction.ofIsLeftAdjoint (Crystals.pull w)
  refine (isAcyclic_iff_isZero A).2 (Crystals.isZero_of_subsingleton_sections fun j => ?_)
  exact ((A.homEquiv _ _).symm.trans ((((Crystals.pull w).commShiftIso j).app _ ≪≫
    (shiftFunctor _ j).mapIso (Functor.Monoidal.εIso (Crystals.pull w)).symm).homCongr
      (Iso.refl M))).subsingleton_congr.2 (h j)

/-- **Sections of a twisted crystal** are maps from the inverse twist. -/
theorem subsingleton_sections_functionTwist
    {e : (Prestack.QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e)
    {R : CommAlgCat.{u} k} {M : Crystals (schemePoints (testScheme R))} {F : R} {j : ℤ}
    (h : Subsingleton ((functionTwist ((Crystals.ofStable _).obj (hoObj e)) (-F))⟦j⟧ ⟶ M)) :
    Subsingleton ((𝟙_ (Crystals (schemePoints (testScheme R))))⟦j⟧ ⟶
      M ⊗ functionTwist ((Crystals.ofStable _).obj (hoObj e)) F) := by
  let T (r : R) := functionTwist ((Crystals.ofStable _).obj (hoObj e)) r
  obtain ⟨i⟩ := nonempty_functionTwist_zero he (R := R)
  obtain ⟨a⟩ := nonempty_functionTwist_add he (-F) F
  let e' : T (-F) ⊗ T F ≅ 𝟙_ _ := a.symm ≪≫ eqToIso (by rw [neg_add_cancel]) ≪≫ i
  have := isEquivalence_tensorRight_of_iso e'
  refine ((Functor.FullyFaithful.ofFullyFaithful (tensorRight (T (-F)))).homEquiv.trans
    (Iso.homCongr ?_ ?_)).subsingleton_congr.2 h
  · exact ((tensorRight (T (-F))).commShiftIso j).app _ ≪≫ (shiftFunctor _ j).mapIso (λ_ _)
  · exact α_ _ _ _ ≪≫ whiskerLeftIso M (β_ _ _ ≪≫ e') ≪≫ ρ_ M

end SatakeTheory.Transforms

end
