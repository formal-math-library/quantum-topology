import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ShiftClasses
import Canon.Lemmas.MainEquivalence.LineImages.Proofs.LineProduct
import Canon.Lemmas.MainEquivalence.LineImages.Proofs.Lines
import Canon.Lemmas.MainEquivalence.LineImages.Proofs.UnitImage

/-!
# Direct images along affine lines and the right adjoint of inverse image

The direct image along a family of affine lines is the right adjoint of inverse image, shifted by
two, if direct images along the completed lines are complements.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_lineImage_iso_tensorRight`: the right adjoint.
* `SatakeTheory.MainEquivalence.nonempty_tensorRight_lineImage_iso`: the shift.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory LanglandsSpectral SatakeTheory.OneLabel SatakeTheory.Tori
open DerivedGeometry (ClassicalPrestack Prestack)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh pullbackClass pullbackClass_pullbackClass)
open InfinityCat.Operators (underlyingToColoursIso)

namespace SatakeTheory.MainEquivalence

attribute [local instance] additiveColours additive_colourPullback isEquivalence_stableColours

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}

/-- Maps to sheaves that vanish at infinity are seen on the affine lines. -/
theorem CompletedLine.bijective_colourPullback_chart {L : CompletedLine k}
    {M N : sheafColours (timesFunctor X L.points).deRham} (hN : L.vanishesAtInfinity X N) :
    Function.Bijective
      ((colourPullback (deRhamMap (timesFunctorIncl X (L.chart 0)))).map : (M ⟶ N) → _) := by
  have (Y : Prestack k) : (toSheafColours Y).IsEquivalence := isEquivalence_stableColours Y
  obtain ⟨N', hN', ⟨i⟩⟩ := vanishesAtInfinity_iff.1 hN
  have h := bijective_hoPullback_map_of_open (M := (toSheafColours _).objPreimage M)
    (L.cutOut_atSection 1 (zeroSection X)) (L.coversLocus_chart zero_ne_one)
      (fun a b _ => L.bijective_chart_map 0 a b) hN'
  let q := timesFunctorIncl X (L.chart 0)
  let e : toSheafColours _ ⋙ colourPullback (deRhamMap q) ≅
      OneLabel.crystalPullback q ⋙ toSheafColours _ :=
    underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback _)
  exact bijective_map_of_square e h ((toSheafColours _).objObjPreimageIso M).symm i.symm

/-- **The direct image along affine lines is the right adjoint of pullback**, up to the tensor
product with the direct image of the unit, if that of completed lines is a complement. -/
theorem nonempty_lineImage_iso_tensorRight {R} (hR : (unionLine k).IsLineImage (X := X) R)
    (hc : ∀ {M N} (c : M ⟶ (colourPullback (deRhamMap
      (timesFunctorProj X (unionLine k).points))).obj N), (colourPullback _).IsUniversalArrowTo c →
        (colourPullback (deRhamMap (timesFunctorProj X (unionLine k).points))).IsComplement c)
    [(tensorRight (R.obj (𝟙_ _))).IsEquivalence] {ρ}
    (adj : colourPullback (deRhamMap (timesFunctorProj X (forget (CommAlgCat.{u} k)))) ⊣ ρ) :
    Nonempty (R ≅ ρ ⋙ tensorRight (R.obj (𝟙_ _))) := by
  let P := colourPullback (deRhamMap (timesFunctorProj X (unionLine k).points))
  let j := colourPullback (deRhamMap (timesFunctorIncl X ((unionLine k).chart 0)))
  let i := colourPullback (deRhamMap ((unionLine k).lineSection (X := X) 1
    (CompletedLine.zeroSection X)))
  have e : colourPullback (deRhamMap (timesFunctorProj X (forget (CommAlgCat.{u} k)))) = P ⋙ j :=
    colourPullback_deRhamMap_comp (timesFunctorIncl X ((unionLine k).chart 0))
      (timesFunctorProj X (unionLine k).points)
  obtain ⟨_, _⟩ := full_and_faithful_sheafPullback_elementsProj_forget X
  have h₁ : (P ⋙ j).Full := e ▸ full_colourPullback _
  have h₂ : (P ⋙ j).Faithful := e ▸ faithful_colourPullback _
  have h₃ : (P ⋙ i).Faithful := Functor.Faithful.of_iso (exists_colourPullback_id
    ((LanglandsTheory.deRhamMap_comp_eq ((unionLine k).lineSection 1 (CompletedLine.zeroSection X))
      (timesFunctorProj X (unionLine k).points)).trans (deRhamMap_id X))).choose.symm
  obtain ⟨θ⟩ := nonempty_lineImage_pullback hR
  exact ObjectProperty.HasDirectImage.nonempty_iso_comp (i := i) (fun M hM => hM)
    (fun c _ => hc c) hR (CompletedLine.isEquivalenceOnto_chart X)
    (fun hM => CompletedLine.bijective_colourPullback_chart hM)
    (Functor.isoWhiskerRight (eqToIso e.symm) R ≪≫ θ) (adj.ofNatIsoLeft (eqToIso e))

/-- **The tensor product with the direct image of the unit** is a shift. -/
theorem nonempty_tensorRight_lineImage_iso {R} (hR : (unionLine k).IsLineImage (X := X) R) :
    Nonempty (stableColours X.deRham ⋙ tensorRight (R.obj (𝟙_ _)) ≅
      shiftFunctor _ (2 : ℤ) ⋙ stableColours X.deRham) := by
  have := DerivedGeometry.quasicategory_dgAlgebra k
  obtain ⟨u, hu⟩ := CoarseFunctor.exists_shift_iso_tensorClass k 2
  let B := ClassicalPrestack.base k
  have h₁ : toSkeleton ((lineImage B).obj (𝟙_ _)) =
      pullbackClass (Prestack.toPoint B.deRham) u := by
    obtain ⟨M, ⟨a⟩, ⟨b⟩⟩ := isUnitIn_lineImage (isLineImage_lineImage B)
    obtain ⟨o, ho⟩ := Quotient.exists_rep (pullbackClass (Prestack.toPoint B.deRham) u)
    obtain ⟨i⟩ := hu B.deRham
    obtain ⟨j⟩ := nonempty_toSheafColours_comp_tensorRight_iso o
    replace ho : toSkeleton o = _ := ho
    rw [ho] at j
    rw [← ho, toSkeleton_eq_toSkeleton_iff]
    let c := (shiftFunctorCompIsoId (StableHomotopy (isStableCategory_qcoh B.deRham)) (-2 : ℤ) 2
      (neg_add_cancel 2)).app M
    exact ⟨a.symm ≪≫ (stableColours B.deRham).mapIso (c.symm ≪≫ i.app _) ≪≫
      j.symm.app _ ≪≫ whiskerRightIso b o ≪≫ λ_ o⟩
  obtain ⟨i⟩ := hu X.deRham
  obtain ⟨j⟩ := nonempty_toSheafColours_comp_tensorRight_iso (R.obj (𝟙_ _))
  obtain ⟨l⟩ := nonempty_lineImage_comp X.toFinal (isLineImage_lineImage B) hR
  have h₂ : toSkeleton (R.obj (𝟙_ _)) = pullbackClass (Prestack.toPoint X.deRham) u := by
    rw [← Prestack.comp_toPoint (deRhamMap X.toFinal), ← pullbackClass_pullbackClass, ← h₁,
      ← toSkeleton_colourPullback, toSkeleton_eq_toSkeleton_iff]
    exact ⟨R.mapIso (Functor.Monoidal.εIso (colourPullback _)) ≪≫ (l.app (𝟙_ _)).symm⟩
  rw [h₂] at j
  exact ⟨j ≪≫ Functor.isoWhiskerRight i.symm _⟩

end SatakeTheory.MainEquivalence
