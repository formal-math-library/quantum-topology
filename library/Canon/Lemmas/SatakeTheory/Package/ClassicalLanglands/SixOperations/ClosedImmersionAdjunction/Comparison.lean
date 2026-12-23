import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Holonomic
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.TopBimoduleTransferClosed

/-!
# `g^!` along a closed immersion is the derived functor of `M ↦ Hom(D_{Y←X}, g⁻¹M)`

In every adapted chart `D_{Y←X}` is presented by the equations of `X` at the pullback of
functions, so on each part of constant dimensions its top Hom bimodule is `D_{X→Y}`, and the
derived functor of `M ↦ Hom(D_{Y←X}, g⁻¹M)` is `g^!`.

## Main results

* `ClassicalLanglands.nonempty_isoOn_topBimodule_of_isClosedImmersion`
* `ClassicalLanglands.ProperComparison.nonempty_rightComparison`
-/

universe w u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite ComplexShape DerivedGeometry

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open SatakePackage

open RelativeBimodule SixOperations SixOperations.SheafRightQuotient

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
      (((transferBimodule g).overInverseImage (isSheaf_transferBimodule g)).restrictSheafOpen
        (id_comp_inclusion' (dimensionPairLocus g p))) ⊤) :=
  nonempty_isoOn_topBimodule_transferBimodule g
    (fun c => ⟨(generatesAlong_transferImmersionGenerator g c.isAffineOpen_target c.target_le
        c.coord c.ker_eq c.sourceCoord c.deriv_preimageSections c.source_le_dimensionLocus
        c.target_le_dimensionLocus).isPresentedBy,
      isLocallyRightRegular_mulOn_coord c.isAffineOpen_target c.coord⟩)
    η hI (isPresentedByPullbacks_transferBimoduleLeft g p)

namespace ProperComparison

open _root_.ClassicalLanglands.ProperComparison

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **`RHom(D_{Y←X}, g⁻¹-) ≅ g^!` on holonomic complexes** along a closed immersion `g`. -/
theorem nonempty_rightComparison {X Y : SmoothVariety k} (g : X ⟶ Y)
    (hg : IsClosedImmersion (toSchemeHom g))
    [(DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf Y.obj))).IsLeftAdjoint]
        :
    Nonempty ((holonomicComplexes Y.obj).ι ⋙
        DerivedCategory.kInjectiveDerived (transferBimoduleLeft g.hom).embeddingRestriction ≅
      (holonomicComplexes Y.obj).ι ⋙ shriekPullback g.hom) := by
  have : IsClosedImmersion g.hom.left := hg
  exact nonempty_holonomicRightComparison g.hom fun p _ =>
    nonempty_isoOn_topBimodule_of_isClosedImmersion g.hom p

end ProperComparison

end SatakePackage.ClassicalLanglands

end
