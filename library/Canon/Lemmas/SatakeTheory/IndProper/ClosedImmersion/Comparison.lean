import Canon.Lemmas.CategoryTheory.ObjectPropertyRestrict
import Canon.Lemmas.ClassicalLanglands.DModule.PullbackOperator
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.RightComparison
import Canon.Lemmas.SatakeTheory.IndProper.Light.HolonomicCategory
import Canon.Lemmas.ClassicalLanglands.SixOperations.TopBimoduleTransferClosed
import Canon.Lemmas.SatakeTheory.IndProper.ClosedImmersion.TransferData

/-!
# `g^!` along a closed immersion is a derived Hom out of the transfer bimodule

For a closed immersion `g : X ⟶ Y` of smooth schemes the derived functor of
`M ↦ Hom(D_{Y←X}, g⁻¹M)` is `g^!` on holonomic complexes.

## Main results

* `SatakeTheory.ClosedImmersion.nonempty_rightComparison`
-/

noncomputable section

universe w w' w₁ w₂ w₃ u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands

namespace SatakeTheory.ClosedImmersion

section

open RelativeBimodule SixOperations SixOperations.SheafRightQuotient ComplexShape DerivedCategory

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (g : X ⟶ Y) [IsClosedImmersion g.left] [QuasiCompact X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf Y))).IsLeftAdjoint]

/-- **`RHom(D_{Y←X}, g⁻¹-) ≅ g^!` on holonomic complexes.** -/
theorem nonempty_holonomicRightComparison
    (hiso : ∀ p, dimensionPairLocus g p ≠ ⊥ →
      ∀ {I : SheafOfModules.{u} (restrictSheafRing (dimensionPairLocus g p)
          (inverseImageRing g.left.base (differentialOperatorSheaf Y).obj)) ⥤
        CochainComplex (SheafOfModules.{u} (restrictSheafRing (dimensionPairLocus g p)
          (inverseImageRing g.left.base (differentialOperatorSheaf Y).obj))) ℤ}
      (η : HomologicalComplex.single _ (up ℤ) 0 ⟶ I) [∀ M, QuasiIso (η.app M)]
      (hI : ∀ M q, Injective ((I.obj M).X q)),
      Nonempty (IsoOn (topBimodule η hI
          (isPresentedByPullbacks_transferBimoduleLeft g p).exists_presentation)
        (((transferBimodule g).overInverseImage
            (functionSetting_isSheaf g)).restrictSheafOpen
          (id_comp_inclusion' (dimensionPairLocus g p))) ⊤)) :
    Nonempty ((holonomicComplexes Y).ι ⋙
        kInjectiveDerived (transferBimoduleLeft g).embeddingRestriction ≅
      (holonomicComplexes Y).ι ⋙ shriekPullback g) := by
  obtain ⟨e⟩ := nonempty_minusEmbeddingRestrictionShriekIso g (functionSetting_isSheaf g)
    (isPresentedByPullbacks_transferBimoduleLeft g) hiso
  let le : holonomicComplexes Y ≤ (TStructure.t
      (C := SheafOfModules.{u} (differentialOperatorSheaf Y))).minus := fun _ h => h.1.2
  exact ⟨ObjectProperty.isoOfLE le e⟩

end

section

open RelativeBimodule SixOperations SixOperations.SheafRightQuotient ComplexShape

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (g : X ⟶ Y) [IsClosedImmersion g.left]

/-- **The top Hom bimodule of a closed immersion is `D_{X→Y}`** on each part. -/
theorem nonempty_isoOn_topBimodule_of_isClosedImmersion (p : ℕ × ℕ)
    {I : SheafOfModules.{u} (restrictSheafRing (dimensionPairLocus g p)
        (inverseImageRing g.left.base (differentialOperatorSheaf Y).obj)) ⥤
      CochainComplex (SheafOfModules.{u} (restrictSheafRing (dimensionPairLocus g p)
        (inverseImageRing g.left.base (differentialOperatorSheaf Y).obj))) ℤ}
    (η : HomologicalComplex.single _ (up ℤ) 0 ⟶ I) [∀ M, QuasiIso (η.app M)]
    (hI : ∀ M q, Injective ((I.obj M).X q)) :
    Nonempty (IsoOn (topBimodule η hI
        (isPresentedByPullbacks_transferBimoduleLeft g p).exists_presentation)
      (((transferBimodule g).overInverseImage (functionSetting_isSheaf g)).restrictSheafOpen
        (id_comp_inclusion' (dimensionPairLocus g p))) ⊤) :=
  nonempty_isoOn_topBimodule_transferBimodule g
    (fun c => ⟨(generatesAlong_transferImmersionGenerator g c.isAffineOpen_target c.target_le
        c.coord c.ker_eq c.sourceCoord c.deriv_preimageSections c.source_le_dimensionLocus
        c.target_le_dimensionLocus).isPresentedBy,
      isLocallyRightRegular_mulOn_coord c.isAffineOpen_target c.coord⟩)
    η hI (isPresentedByPullbacks_transferBimoduleLeft g p)

end

section

open RelativeBimodule ProperComparison

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **`RHom(D_{Y←X}, g⁻¹-) ≅ g^!` on holonomic complexes** along a closed immersion `g`. -/
theorem nonempty_rightComparison {X Y : SmoothVariety k} (g : X ⟶ Y)
    (hg : IsClosedImmersion (toSchemeHom g))
    [(DerivedCategory.Qh (C := SheafOfModules.{u}
      (differentialOperatorSheaf Y.obj))).IsLeftAdjoint] :
    Nonempty ((holonomicComplexes Y.obj).ι ⋙
        DerivedCategory.kInjectiveDerived (transferBimoduleLeft g.hom).embeddingRestriction ≅
      (holonomicComplexes Y.obj).ι ⋙ shriekPullback g.hom) := by
  have : IsClosedImmersion g.hom.left := hg
  exact nonempty_holonomicRightComparison g.hom fun p _ =>
    nonempty_isoOn_topBimodule_of_isClosedImmersion g.hom p

end

end SatakeTheory.ClosedImmersion

end
