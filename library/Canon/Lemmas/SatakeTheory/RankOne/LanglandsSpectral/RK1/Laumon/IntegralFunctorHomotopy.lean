import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.MukaiFamilyDerived
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.AffineDerivedPushforward

/-!
# Integral functors of line bundles on homotopy categories

In a family of derived categories of quasi-coherent sheaves the functor that an integral functor
with a line bundle as kernel induces on homotopy categories is, under the equivalences with
derived categories of quasi-coherent modules, the functor induced by the transform of complexes.

## Main results

* `LanglandsSpectral.RankOne.nonempty_iso_integralFunctor_homotopy`
-/

universe u

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat AlgebraicGeometry AlgebraicGeometry.Scheme SatakeTheory.RankOne.AlgebraicGeometry.Scheme
  ClassicalLanglands SatakeTheory.RankOne.ClassicalLanglands
open AlgebraicGeometry.Scheme.Modules (qcProp)
open SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules (toKFlat)

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

open SatakeTheory.RankOne

variable {k : Type u} [CommRing k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  {E : SSet.{u + 1}} {L : nerve (KFlatTuple P) ⟶ E} {q : E ⟶ operatorBase P}
  (h : IsDerivedQCohFamily P L q) {X Y Z : P.FullSubcategory} {p : Z ⟶ X} {f : Z ⟶ Y}
  [X.obj.left.IsSeparated] [Y.obj.left.IsSeparated] [Z.obj.left.IsSeparated]
  [CompactSpace X.obj.left] [CompactSpace Y.obj.left] [CompactSpace Z.obj.left]
  [QuasiCompact p.hom.left] [QuasiSeparated p.hom.left] [QuasiCompact f.hom.left]
  [QuasiSeparated f.hom.left] {M : Z.obj.left.Modules} [M.IsQuasicoherent]
  {ι : Type} [LinearOrder ι] [Fintype ι] {V : ι → Z.obj.left.Opens}
  [∀ s : Finset ι, QuasiCompact (s.inf V).ι]
  [HasDerivedCategory.{u + 1} (qcProp X.obj.left).FullSubcategory]
  [HasDerivedCategory.{u + 1} (qcProp Y.obj.left).FullSubcategory]
  [CochainComplex.MapsQuasiIsos (mukaiTransform p.hom M f.hom.left V)]

/-- **An integral functor with a line bundle as kernel is the transform of complexes**, on
derived categories. -/
theorem nonempty_iso_integralFunctor_homotopy (hflat : Flat p.hom.left) (hM : M.IsInvertible)
    (hVf : ∀ s : Finset ι, s.Nonempty → ∀ W : Y.obj.left.Opens, IsAffineOpen W →
      IsAffineOpen (s.inf V ⊓ f.hom.left ⁻¹ᵁ W))
    (hVcov : ⨆ i, V i = ⊤) {Φ : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q Y}
    {c : (familyValue q Z : SSet.{u + 1}) _⦋0⦌} (hc : IsPlacedSheaf q L M 0 c)
    (hΦ : IsFamilyIntegral q p f c Φ) :
    Nonempty ((h.homotopyEquivalence X).inverse ⋙ (hoFunctor.map Φ).toFunctor ⋙
        (h.homotopyEquivalence Y).functor ≅
      CochainComplex.descend (mukaiTransform p.hom M f.hom.left V)) := by
  obtain ⟨F, T, R, hF, hT, ⟨G, hqY, hqZ, hG, ⟨adj⟩⟩, hcomp⟩ := hΦ
  have hqX := h.quasicategory_derivedQCoh X
  have := hqY
  obtain ⟨nX, UX, hUX, hUXc⟩ := Scheme.exists_finite_affine_cover X.obj.left
  obtain ⟨nY, UY, hUY, hUYc⟩ := Scheme.exists_finite_affine_cover Y.obj.left
  let hX (i : ULift.{u} (Fin nX)) : IsAffineOpen (UX i.down) := hUX i.down
  let hY (i : ULift.{u} (Fin nY)) : IsAffineOpen (UY i.down) := hUY i.down
  have hXc : ⨆ i : ULift.{u} (Fin nX), UX i.down = ⊤ := (Equiv.ulift.iSup_comp).trans hUXc
  have hYc : ⨆ i : ULift.{u} (Fin nY), UY i.down = ⊤ := (Equiv.ulift.iSup_comp).trans hUYc
  have hn := areNaturallyEquivalent_mukaiTransform hflat hM (isKFlatQuasicoherent_single hM 0)
    hVf hVcov (DX := ⟨_, hqX⟩) (DY := ⟨_, hqY⟩) (DZ := ⟨_, hqZ⟩)
    (locX := ObjectProperty.homMk (h.modelLocalization X))
    (locY := ObjectProperty.homMk (h.modelLocalization Y))
    (locZ := ObjectProperty.homMk (h.modelLocalization Z))
    (h.isLocalizationAt_modelLocalization Y) (h.isLocalizationAt_modelLocalization Z)
    (Lp := ObjectProperty.homMk F) (T := ObjectProperty.homMk T)
    (hF.areNaturallyEquivalent_modelLocalization h)
    (areNaturallyEquivalent_tensorWith_lineComplex h hM hc hT)
    (hG.areNaturallyEquivalent_modelLocalization h) adj hX hXc hY hYc
  obtain ⟨jX⟩ := h.nonempty_iso_Q hX hXc
  obtain ⟨jY⟩ := h.nonempty_iso_Q hY hYc
  let H := (hoFunctor.map Φ).toFunctor
  let N := mukaiTransform p.hom M f.hom.left V
  obtain ⟨j₀⟩ := InfinityCat.nonempty_iso_of_nerveMap_square (toKFlat hX) N (toKFlat hY)
    (h.modelLocalization X) (h.modelLocalization Y) Φ ((hcomp.comp_left _).trans hn)
  refine ⟨Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso _ (.up ℤ))
    (DerivedCategory.Q ⋙ (h.homotopyEquivalence X).inverse ⋙ H ⋙
      (h.homotopyEquivalence Y).functor)
    (N ⋙ DerivedCategory.Q) _ _ ?_⟩
  exact (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight jX.symm (H ⋙ (h.homotopyEquivalence Y).functor) ≪≫
    (Functor.associator _ H _).symm ≪≫
    Functor.isoWhiskerRight j₀ (h.homotopyEquivalence Y).functor ≪≫
    Functor.associator N _ _ ≪≫
    Functor.isoWhiskerLeft N (Functor.isoWhiskerRight jY (h.homotopyEquivalence Y).functor ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (h.homotopyEquivalence Y).counitIso ≪≫ Functor.rightUnitor _)

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
