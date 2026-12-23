import Canon.Lemmas.Algebra.Homology.ExtEquivalence
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.Coefficient
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.SmoothDirectImage

/-!
# Coefficients of crystals and maps

The cohomology of a coefficient of a crystal consists of the maps from one complex of modules over
the operators to the complexes of the translates of the crystal. So the crystals with coefficient
zero form a triangulated subcategory. Coefficients along smooth maps preserve coproducts.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exists_isZero_coefficient_iff`: vanishing in terms of maps.
* `SatakeTheory.CoarseFunctor.Joint.isTriangulated_isZero_coefficient`: triangles.
* `SatakeTheory.CoarseFunctor.Joint.preservesCoproducts_coefficient`: coproducts.
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.ClassicalPrestack Opposite
open DerivedGeometry.Prestack (isStableCategory_qcoh isCocomplete_qcoh
  preservesSmallColimits_underlyingPullback_field)
open SatakeTheory.CoarseFunctor.Frame

namespace SatakeTheory.CoarseFunctor.Joint

/-- A value of an exact right adjoint on complexes of modules is zero if there are no maps from the
image of the free module to the translates. -/
theorem isZero_obj_iff_subsingleton {D : Type u} [Ring D] [HasDerivedCategory.{u} (ModuleCat.{u} D)]
    {T : Type*} [Category* T] [HasShift T ℤ] {L : DerivedCategory (ModuleCat.{u} D) ⥤ T}
    {R : T ⥤ DerivedCategory (ModuleCat.{u} D)} (adj : L ⊣ R) [R.CommShift ℤ] (C : T) :
    IsZero (R.obj C) ↔ ∀ n : ℤ, Subsingleton
      (L.obj ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of D D)) ⟶ C⟦n⟧) := by
  refine ⟨fun h n => ?_, fun h => DerivedCategory.isZero_of_free_shift fun n f => ?_⟩
  · have hn : IsZero (R.obj (C⟦n⟧)) :=
      ((shiftFunctor _ n).map_isZero h).of_iso ((R.commShiftIso n).app C)
    exact ⟨fun a b => (adj.homEquiv _ _).injective (hn.eq_of_tgt _ _)⟩
  · have := h (-n)
    refine (shiftFunctor _ (-n)).map_injective ?_
    rw [Functor.map_zero, ← cancel_epi ((shiftShiftNeg _ n).inv),
      ← cancel_mono ((R.commShiftIso (-n)).inv.app C)]
    exact (adj.homEquiv _ _).symm.injective (Subsingleton.elim _ _)

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

section Twist

variable {A : Type u} [CommRing A] [Algebra k A] (ψ : A)

/-- Twists by exponentials are equivalences. -/
instance isEquivalence_exponentialTwist : (exponentialTwist (k := k) ψ).IsEquivalence := by
  delta exponentialTwist
  infer_instance

instance : (exponentialTwist (k := k) ψ).CommShift ℤ := by
  delta exponentialTwist
  infer_instance

end Twist

variable {S : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S] {X : ClassicalPrestack k}
  (w : X.obj) [Algebra.Smooth k (X.p.obj w)] (f : S →ₐ[k] X.p.obj w) (ψ : X.p.obj w)

/-- The complexes of the translates of a crystal on a prestack are the translates of its complex. -/
theorem nonempty_chartComplex_shift_iso (F : StableHomotopy (isStableCategory_qcoh X.deRham))
    (n : ℤ) : Nonempty ((chartComplex w).obj (F⟦n⟧) ≅ ((chartComplex w).obj F)⟦n⟧) := by
  obtain ⟨_, -⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_qcoh X.deRham) (hD := isStableCategory_qcoh
      (LanglandsStatement.schemeDeRham (pointSpec w))) (F := pointRestriction X w)
    (preservesSmallColimits_underlyingPullback_field _)
  obtain ⟨i⟩ := nonempty_toComplex_shift_iso w ((chartRestriction w).obj F) n
  exact ⟨(toComplex w).mapIso (((chartRestriction w).commShiftIso n).app F) ≪≫ i⟩

/-- **A coefficient is zero** if there are no maps from one complex to the complexes of the
translates. -/
theorem exists_isZero_coefficient_iff :
    ∃ G : DerivedCategory (ModuleCat.{u} (differentialOperators k (X.p.obj w))),
      ∀ F : StableHomotopy (isStableCategory_qcoh X.deRham),
        IsZero ((coefficient w f ψ).obj F) ↔
          ∀ n : ℤ, Subsingleton (G ⟶ (chartComplex w).obj (F⟦n⟧)) := by
  let adj : derivedPullback f ⋙ (exponentialTwist (k := k) ψ).inv ⊣
      exponentialTwist ψ ⋙ directImage f :=
    (directImageAdjunction f).comp (exponentialTwist ψ).asEquivalence.symm.toAdjunction
  let D := ModuleCat.of (differentialOperators k S) (differentialOperators k S)
  refine ⟨(derivedPullback f ⋙ (exponentialTwist ψ).inv).obj
    ((DerivedCategory.singleFunctor _ 0).obj D), fun F =>
      (isZero_obj_iff_subsingleton adj ((chartComplex w).obj F)).trans (forall_congr' fun n => ?_)⟩
  obtain ⟨i⟩ := nonempty_chartComplex_shift_iso w F n
  exact ((Iso.refl _).homCongr i.symm).subsingleton_congr

/-- **The crystals with coefficient zero** form a triangulated subcategory. -/
theorem isTriangulated_isZero_coefficient :
    ObjectProperty.IsTriangulated fun F : StableHomotopy (isStableCategory_qcoh X.deRham) =>
      IsZero ((coefficient w f ψ).obj F) := by
  obtain ⟨G, hG⟩ := exists_isZero_coefficient_iff w f ψ
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_qcoh X.deRham) (hD := isStableCategory_qcoh
      (LanglandsStatement.schemeDeRham (pointSpec w))) (F := pointRestriction X w)
    (preservesSmallColimits_underlyingPullback_field _)
  let adj := (toComplex w).asEquivalence.symm.toAdjunction
  let H := chartRestriction w ⋙ preadditiveCoyoneda.obj (op ((toComplex w).inv.obj G))
  convert (inferInstance : H.homologicalKernel.IsTriangulated) with F
  refine (hG F).trans (forall_congr' fun n => ?_)
  refine Iff.trans ?_ (AddCommGrpCat.isZero_iff_subsingleton (G := H.obj _)).symm
  exact (adj.homEquiv G _).subsingleton_congr.symm

/-- **Coefficients along smooth maps** preserve coproducts. -/
theorem preservesCoproducts_coefficient (hf : f.toRingHom.Smooth) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (coefficient w f ψ) := by
  have : PreservesColimitsOfShape (Discrete J) (chartRestriction w) :=
    FurtherTheory.StableHomotopy.preservesCoproducts (isCocomplete_qcoh _)
      (preservesSmallColimits_underlyingPullback_field _) J
  have := preservesCoproducts_directImage f hf J
  exact inferInstanceAs (PreservesColimitsOfShape (Discrete J)
    (chartRestriction w ⋙ toComplex w ⋙ exponentialTwist ψ ⋙ directImage f))

end SatakeTheory.CoarseFunctor.Joint

end
