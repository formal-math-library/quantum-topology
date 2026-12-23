import Canon.Lemmas.MainEquivalence.Action.Proofs.GlobalSections
import Canon.Lemmas.MainEquivalence.Action.Proofs.LinearLanglands
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ValueProducts

/-!
# Coefficients of Langlands functors as complexes of maps

The coefficient of a Langlands functor is the complex of maps from the image of the structure sheaf
of the stack of local systems under the left adjoint.

## Main results

* `SatakeTheory.MainEquivalence.isMapsFrom_coefficient`
-/

universe u

open CategoryTheory AlgebraicGeometry SSet InfinityCat DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsSpectral.RankOne DerivedGeometry.Prestack SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours linearColours

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}

/-- **The coefficient of a Langlands functor** is the complex of maps from the image of the
structure sheaf of the stack of local systems. -/
theorem isMapsFrom_coefficient [Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k)) (hG : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
    (hS : IsSatakeMap P Pd η S) (hc : SSet.PreservesSmallColimits.{u} c)
    (hc' : HasLanglandsLaws η S coeff c)
    {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
      StableHomotopy (isStableCategory_halfTwisted L)}
    (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) c) :
    _root_.MainEquivalence.IsMapsFrom (e.obj (unitObject (localSystems X BG)))
      (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh (point k)) coeff ⋙
        toColours hm (point k)) := by
  have : Algebra.Smooth k Hd := hGd.1
  have hY := LanglandsSpectral.isPerfectArtinStack_localSystems (X := X) hGd hη
  obtain ⟨Γ, ⟨a⟩, h⟩ : ∃ Γ : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ QCoh (point k),
      Nonempty (StableHomotopy.map (isStableCategory_qcoh (point k))
        (isStableCategory_qcoh (localSystems X BG))
        (underlyingPullback (toPoint (localSystems X BG))) ⊣
          StableHomotopy.map (isStableCategory_qcoh (localSystems X BG))
            (isStableCategory_qcoh (point k)) Γ) ∧
        AreNaturallyEquivalent coeff (c ≫ Γ) := by
    obtain ⟨χ, hχ, Φ, e', ⟨hΦ, -, -, -, -, -, hce⟩, hs⟩ := hc'
    obtain ⟨⟨Γ, ⟨b⟩⟩, -⟩ := LanglandsTheory.exists_globalSections hm hY
    exact ⟨Γ.hom, ⟨b.homotopyCategoryAdjunction⟩, (isRightAdjointOn_iff b c coeff).mp
      (isRightAdjointOn_of_sections hY (IsHeckeMap.proj _ _ hΦ) hce hs)⟩
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh (point k)) h
  rw [StableHomotopy.map_comp (hD := isStableCategory_qcoh (localSystems X BG))] at i
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_qcoh (localSystems X BG)) hc
  have := linear_of_hasLanglandsLaws hG hGd hη hL hS hc'
  have := _root_.MainEquivalence.isLeftAdjoint_pullback_toPoint hm _ hY
  let adjY := CategoryTheory.Adjunction.ofIsLeftAdjoint
    (pullbackColourMap hm (toPoint (localSystems X BG)))
  exact (_root_.MainEquivalence.isMapsFrom_sections hm adjY adj).of_iso (Iso.refl _)
    (Functor.isoWhiskerLeft _ (rightAdjointIso a adjY (toColoursPull hm _).symm).symm ≪≫
      Functor.isoWhiskerRight i.symm (toColours hm (point k)))

end SatakeTheory.MainEquivalence

end
