import Canon.Lemmas.MainEquivalence.TStructure.Proofs.BundleDegrees
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.CoverCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.SectionCovers

/-!
# Charts with a section of the bundle on the disc at a point

Every smooth chart of the gerbe of square roots over the stack of bundles has a smooth cover on
which the bundle has a section over the disc at a given point of the curve.  So half-twisted
crystals are zero if their cohomology on these charts is.

## Main definitions and results

* `SatakeTheory.MainEquivalence.isZero_chartModule_of_surjective`: modules on smooth covers.
* `SatakeTheory.MainEquivalence.FramedChart`: the charts.
* `SatakeTheory.MainEquivalence.isZero_of_framedChart`: they detect zero crystals.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry LanglandsStatement Limits
  SatakeTheory.CoarseFunctor TensorProduct
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor.Joint (chartModule nonempty_chartModule_iso)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

attribute [local instance] SmoothCrystals.functionsModule in
/-- **Smooth covers detect zero modules** of crystals. -/
theorem isZero_chartModule_of_surjective {X : ClassicalPrestack k} {b c : X.obj}
    [Algebra.Smooth k (X.p.obj b)] [Algebra.Smooth k (X.p.obj c)] (g : b ⟶ c)
    (hg : (X.p.map g).hom.toRingHom.Smooth)
    (hs : Function.Surjective (PrimeSpectrum.comap (X.p.map g).hom.toRingHom))
    {F : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (h : IsZero ((chartModule c).obj F)) : IsZero ((chartModule b).obj F) := by
  let := (X.p.map g).hom.toRingHom.toAlgebra
  have : IsScalarTower k (X.p.obj b) (X.p.obj c) :=
    IsScalarTower.of_algebraMap_eq fun r => ((X.p.map g).hom.commutes r).symm
  have : Algebra.Smooth (X.p.obj b) (X.p.obj c) := RingHom.smooth_algebraMap.1 hg
  have : Module.FaithfullyFlat (X.p.obj b) (X.p.obj c) := .of_comap_surjective hs
  obtain ⟨i⟩ := nonempty_chartModule_iso g hg
  let M := (chartModule b).obj F
  have : Subsingleton ((SmoothCrystals.inverseImage k (X.p.obj b) (X.p.obj c)).obj M) :=
    ModuleCat.isZero_iff_subsingleton.1 (h.of_iso (i.app F))
  have : Subsingleton (X.p.obj c ⊗[X.p.obj b] M) :=
    (SmoothCrystals.inverseImageFunctions M).symm.injective.subsingleton
  have := Module.FaithfullyFlat.lTensor_reflects_triviality (X.p.obj b) (X.p.obj c) M
  exact ModuleCat.isZero_of_subsingleton _

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (L : StackLine (bunStack X (hopfGroup k H))) (x : testScheme (CommAlgCat.of k k) ⟶ X)

/-- **The smooth charts with a section** of the bundle on the disc at a point of the curve. -/
abbrev FramedChart : Type (u + 1) :=
  {w : Chart (squareRootGerbe L) // Nonempty (DiscSection x ((squareRootGerbeProj L).obj w.1))}

variable {L x} [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- **They detect zero crystals.** -/
theorem isZero_of_framedChart (hG : HopfAlgebra.IsReductive k H)
    {F : StableHomotopy (isStableCategory_halfTwisted L)} (hF : ∀ (w : FramedChart L x) (m : ℤ),
      IsZero ((ofHalfTwisted L ⋙ chartHomology w.1).obj (F⟦m⟧))) : IsZero F := by
  have := hG.1
  refine (isReadOn_halfTwistedTStructure hG L).isZero fun ⟨w, hw, hw'⟩ m => ?_
  obtain ⟨c, n, hn, hs, σ⟩ := DiscSection.exists_root_of_smooth x L w
  have hc := smooth_of_hom n hn
  have hc' := hasInfinitesimalLifting_of_smooth hw' n hn
  exact (isZero_chartHomology_iff w hw' _).2 (isZero_chartModule_of_surjective n hn hs
    ((isZero_chartHomology_iff c hc' _).1 (hF ⟨⟨c, hc, hc'⟩, σ⟩ m)))

end SatakeTheory.MainEquivalence

end
