/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ChartModule
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.NaturalShifts

/-!
# The complexes of translates of crystals

The complex of modules over the operators of a crystal at a point with a smooth algebra commutes
with translates, as a functor of the crystal. So the modules of the translates are the cohomology of
the complex, naturally in the crystal.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.nonempty_commShift_chartComplex`: complexes.
* `SatakeTheory.CoarseFunctor.Joint.nonempty_chartModule_translate_iso`: modules.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack Opposite
open DerivedGeometry.Prestack (isStableCategory_qcoh
  preservesSmallColimits_underlyingPullback_field)
open SatakeTheory.CoarseFunctor.Frame (pointRestriction)

noncomputable section

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

section Affine

variable {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R]

variable (k R) in
/-- The triangulated category of crystals on an affine scheme. -/
abbrev StableCrystals : Type (u + 1) :=
  StableHomotopy (isStableCategory_qcoh ((deRhamSpec k).obj (op (CommAlgCat.of k R))))

variable {F : DerivedCategory (ModuleCat.{u} (differentialOperators k R)) ⥤ StableCrystals k R}

/-- The functor given by the crystals of complexes commutes with translates. -/
theorem IsCrystalFunctor.nonempty_commShift (h : IsCrystalFunctor (k := k) (R := R) F) :
    Nonempty (F.CommShift ℤ) := by
  obtain ⟨c, hc, -, ⟨e⟩⟩ := h
  exact StableHomotopy.nonempty_commShift_of_isLocalizationAt (isStableCategory_qcoh _) hc e

/-- A retract of such a functor commutes with translates. -/
theorem IsRetractCrystalFunctor.nonempty_commShift
    (h : IsRetractCrystalFunctor (k := k) (R := R) F) : Nonempty (F.CommShift ℤ) := by
  obtain ⟨n, V, _, _, _, c, i, r, G, E, -, hG, hE, _, ⟨e⟩⟩ := h
  obtain ⟨a⟩ := hG.nonempty_iso (isInverseImageAlong_derivedPullback i)
  let E' : DerivedCategory (ModuleCat.{u} (differentialOperators k V)) ⥤ StableCrystals k V := E
  obtain ⟨_⟩ := hE.nonempty_commShift (F := E')
  let f := (deRhamSpec k).map (CommAlgCat.ofHom r).op
  obtain ⟨_, -⟩ := StableHomotopy.exists_isTriangulated_map
    (hC := isStableCategory_qcoh _) (hD := isStableCategory_qcoh _)
    (preservesSmallColimits_underlyingPullback_field f)
  let P : StableCrystals k V ⥤ StableCrystals k R :=
    StableHomotopy.map _ _ (Prestack.underlyingPullback f)
  let e' : derivedPullback i ⋙ E' ⋙ P ≅ F := Functor.isoWhiskerRight a.symm (E' ⋙ P) ≪≫ e.symm
  exact ⟨Functor.CommShift.ofIso e' ℤ⟩

end Affine

variable {X : ClassicalPrestack k} (w : X.obj) [Algebra.Smooth k (X.p.obj w)]

/-- **The complex of a crystal at a point** commutes with translates, as a functor. -/
theorem nonempty_commShift_chartComplex : Nonempty ((chartComplex w).CommShift ℤ) := by
  obtain ⟨_, -⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_qcoh X.deRham) (hD := isStableCategory_qcoh
      (LanglandsStatement.schemeDeRham (pointSpec w))) (F := pointRestriction X w)
    (preservesSmallColimits_underlyingPullback_field _)
  let E : DerivedCategory (ModuleCat.{u} (differentialOperators k (X.p.obj w))) ⥤
    StableHomotopy (isStableCategory_qcoh (LanglandsStatement.schemeDeRham (pointSpec w))) :=
      moduleCrystal k (X.p.obj w)
  have : E.IsEquivalence := isEquivalence_moduleCrystal k (X.p.obj w)
  obtain ⟨_⟩ : Nonempty (E.asEquivalence.functor.CommShift ℤ) :=
    (isRetractCrystalFunctor_moduleCrystal k (X.p.obj w)).nonempty_commShift
  let : E.inv.CommShift ℤ := E.asEquivalence.commShiftInverse ℤ
  have h : Nonempty ((chartRestriction w ⋙ E.inv).CommShift ℤ) := ⟨inferInstance⟩
  exact h

/-- **The modules of the translates are the cohomology of the complex**, naturally in the
crystal. -/
theorem nonempty_chartModule_translate_iso (n : ℤ) :
    Nonempty (shiftFunctor _ n ⋙ chartModule w ≅
      chartComplex w ⋙ DerivedCategory.homologyFunctor _ n) := by
  obtain ⟨_⟩ := nonempty_commShift_chartComplex w
  let H := DerivedCategory.homologyFunctor
    (ModuleCat.{u} (differentialOperators k (X.p.obj w))) 0
  exact ⟨Functor.isoWhiskerRight ((chartComplex w).commShiftIso n) H ≪≫
    Functor.isoWhiskerLeft (chartComplex w) (H.shiftIso n 0 n (add_zero n))⟩

end SatakeTheory.CoarseFunctor.Joint

end
