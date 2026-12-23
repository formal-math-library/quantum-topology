import Canon.Lemmas.MainEquivalence.Commutators.Proofs.KilledOperators
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.LabelValues
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.SeparateJoins
import Canon.Lemmas.MainEquivalence.Local.Proofs.GysinCommutators
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.GivenColours

/-!
# Commutators with representations go through the class of the diagonal

A map of Hecke colours for one label is given, from the unit to a representation in degree two.  It
can be joined with another representation in two orders.  The two maps agree where the labels are
apart.  So their difference comes from a map of sheaves, through the class of the diagonal.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_atDiagonal_iso`: two representations, on the diagonal.
* `SatakeTheory.MainEquivalence.exists_isCommutator_atUnit`: **the commutators.**
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement SSet
  LanglandsTheory InfinityCat Simplicial LanglandsSpectral SatakeTheory.Tori
open DerivedGeometry hiding unitObject
open DerivedGeometry.Prestack
open Functor.LaxMonoidal
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (Labels wholeObj)
open SatakeTheory.CoarseFunctor (unitObject)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- A map out of the unit, after an isomorphic factor. -/
theorem whiskerLeft_comp_eq {𝒦 : Type*} [Category* 𝒦] [MonoidalCategory 𝒦] {M M' J T N : 𝒦}
    (w : J ≅ 𝟙_ 𝒦) (m : M ≅ M') (t : 𝟙_ 𝒦 ⟶ T) (g : M' ⊗ T ⟶ N) :
    (whiskerLeftIso M w ≪≫ ρ_ M ≪≫ m).hom ≫ (ρ_ M').inv ≫ M' ◁ t ≫ g =
      M ◁ w.hom ≫ (ρ_ M).hom ≫ (ρ_ M).inv ≫ M ◁ t ≫ m.hom ▷ T ≫ g := by
  simp [whisker_exchange_assoc]

attribute [local instance] quasicategory_dgAlgebra additiveColours

section Values

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} {V : FDComod.{u, u} k Hd ⥤ sheafColours BG}

/-- The sheaves of representations for one label give the colours of representations. -/
theorem exists_isGivenByRepresentation_labelValues
    (hV : ∀ U, IsRepresentationClass η (degreeZero U) (toSkeleton (V.obj U)))
    (U : FDComod.{u, u} k Hd) :
    ∃ A : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌,
      Nonempty ((labelValues X V).obj U ≅ (toColours _).obj (hoObj A)) ∧
        IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule U)
          ((fromSpreadSheaves X BG 0).app _ A).1 := by
  obtain ⟨A, hA⟩ := exists_sheafClass_eq (toSkeleton ((labelValues X V).obj U))
  exact ⟨A, CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 hA.symm,
    isGivenByRepresentation_ofComodule (hV U) (hA.trans (Tori.toSkeleton_colourPullback _ _))⟩

/-- On the diagonal, the product of two representations at different labels is their tensor
product. -/
theorem nonempty_atDiagonal_iso [V.Monoidal] {ℓ : sheafColours (point k)} {n : ℤ}
    (hℓ : Nonempty (ℓ ≅ (toColours _).obj ((unitObject (point k))⟦n⟧))) (U Q : FDComod.{u, u} k Hd)
    {B : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (b : (labelValues X V).obj (U ⊗ Q) ≅ (toColours _).obj (hoObj B)) (i j : Labels.{u} 1) :
    Nonempty ((atDiagonal X BG).obj ((atLabel i).obj ((labelValues X V).obj U) ⊗
      (atLabel j).obj ((labelValues X V).obj Q ⊗ (constantColour _).obj ℓ)) ≅
        (toColours _).obj ((hoObj B :
          StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} 0))))⟦n⟧)) := by
  obtain ⟨s⟩ := nonempty_shift_comp_toColours_iso hℓ (spreadPrestack X BG (Labels.{u} 0))
  exact ⟨(Functor.Monoidal.μIso (atDiagonal X BG) _ _).symm ≪≫
    (eqToIso (atDiagonal_atLabel i _) ⊗ᵢ eqToIso (atDiagonal_atLabel j _)) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (Functor.Monoidal.μIso (labelValues X V) U Q ≪≫ b) _ ≪≫
        (s.app (hoObj B)).symm⟩

end Values

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {P : HopfAlgebra.Pinning k H Λ} {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **Commutators with representations** go through the class of the diagonal. -/
theorem exists_isCommutator_atUnit (θ : CanonicalSquareRoot X.hom)
    (hG : HopfAlgebra.IsReductive k H) (hGd : HopfAlgebra.IsReductive k Hd) (hdual : P.IsDual Pd)
    (hη : IsClassifyingStack k Hd η) (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    (hΦ : KeepsOperations (indexFunctor (representationFamily.proj X BG))
      (indexFunctor (automorphicFamily.proj k H X)) (mapHo S))
    [Preadditive ((indexFunctor (automorphicFamily.proj k H X)).Fiber (wholeObj.{u} 1))]
    {V : FDComod.{u, u} k Hd ⥤ sheafColours BG} [V.Monoidal]
    (hV : ∀ U, IsRepresentationClass η (degreeZero U) (toSkeleton (V.obj U)))
    {T : sheafColours (tuplesDeRham X (Labels.{u} 1))} {ℓ L : sheafColours (point k)}
    {τ : 𝟙_ _ ⟶ T} {χ : T ⟶ (constantColour _).obj ℓ}
    {h₀ : 𝟙_ _ ⟶ (constantColour (tuplesDeRham X (Labels.{u} 0))).obj L} {c : ℓ ⟶ L}
    (hτ : IsDiagonalClass τ χ h₀ c)
    (hℓ : Nonempty (ℓ ≅ (toColours _).obj ((unitObject (point k))⟦(2 : ℤ)⟧)))
    (h : AreJointlySurjective (fun _ : Fin 1 => (0 : Fin 2)) fun _ : Fin 1 => 1)
    {Q : FDComod.{u, u} k Hd} (κ : (colourImage (spreadReading X BG) hΦ 0).obj (𝟙_ _) ⟶
      (colourImage (spreadReading X BG) hΦ 0).obj
        ((labelValues X V).obj Q ⊗ (constantColour _).obj ℓ)) (U : FDComod.{u, u} k Hd) :
    ∃ g, IsCommutator hΦ ((labelValues X V).obj U) h κ (atUnit (fun _ => 0) ((ρ_ _).inv ≫
      _ ◁ (ε (colourPullback (spreadProj X BG _)) ≫
        (colourPullback (spreadProj X BG _)).map τ) ≫ g)) := by
  have hA := isCoCartesianFibration_automorphicFamily X hG
  have := hA.1
  have hP := hasTuples_representationFamily X BG
  have hQ := hasTuples_automorphicFamily hG hA
  obtain ⟨A, ⟨a⟩, hA⟩ := exists_isGivenByRepresentation_labelValues (X := X) hV U
  obtain ⟨B, ⟨b⟩, hB⟩ := exists_isGivenByRepresentation_labelValues (X := X) hV (U ⊗ Q)
  -- the two maps of joins
  obtain ⟨E⟩ := SheafPair.nonempty (spreadReading X BG) hP (𝟙_ _) ((labelValues X V).obj U)
  obtain ⟨E'⟩ := SheafPair.nonempty (spreadReading X BG) hP
    ((labelValues X V).obj Q ⊗ (constantColour _).obj ℓ) ((labelValues X V).obj U)
  obtain ⟨f, hf, -⟩ := MemberJoin.existsUnique_isMap hQ (E.image hΦ h (Equiv.swap 0 1))
    (E'.image hΦ h (Equiv.swap 0 1)) κ
  obtain ⟨g, hg, -⟩ := MemberJoin.existsUnique_isMap hQ (E.image hΦ h (Equiv.refl _))
    (E'.image hΦ h (Equiv.refl _)) κ
  -- they agree where the labels are apart
  obtain ⟨z, u, hu⟩ := hQ.hasImages (separateLabels 1) _
    ((colourImage (spreadReading X BG) hΦ 1).obj ((atLabel ⟨1⟩).obj ((labelValues X V).obj U) ⊗
      (atLabel ⟨0⟩).obj ((labelValues X V).obj Q ⊗ (constantColour _).obj ℓ))).2
  let m := (atLabel (W := BG) (X := X) (⟨1⟩ : Labels.{u} 1)).mapIso a
  let w := (Functor.Monoidal.εIso (sheafRelabel (X := X) (W := BG)
    (hm := isCoCartesianFamily_moduleFamilyProj k) fun _ : Fin 1 => (0 : Fin 2))).symm
  obtain ⟨g', hg'⟩ := exists_colourImage_map_eq_sub θ hG hGd hdual hη hS hΦ hA hB ⟨1⟩
    (nonempty_atDiagonal_iso hℓ U Q b ⟨1⟩ ⟨0⟩) hτ hℓ (whiskerLeftIso _ w ≪≫ ρ_ _ ≪≫ m) hu
      (SheafPair.comp_eq_comp_of_isMap h hη.2.1 hΦ hQ hf hg hu)
  rw [whiskerLeft_comp_eq] at hg'
  exact ⟨m.hom ▷ _ ≫ g', E, E', f, g, hf, hg, hg'⟩

end SatakeTheory.MainEquivalence

end
