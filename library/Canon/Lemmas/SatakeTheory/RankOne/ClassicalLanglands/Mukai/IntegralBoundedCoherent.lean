import Canon.Lemmas.InfinityCat.KernelTheoryOfFunctors
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.ModelBoundedCoherent
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.ModelLineBundle

/-!
# Integral functors and bounded coherent cohomology

In a family of derived categories of quasi-coherent sheaves flat pullbacks, proper pushforwards
and tensor products with a line bundle in a degree keep bounded coherent cohomology.  So an
integral functor along a flat and a proper morphism whose kernel is a line bundle keeps it.

## Main results

* `AlgebraicGeometry.Scheme.IsFamilyPullback.hasBoundedCoherentCohomology`
* `AlgebraicGeometry.Scheme.IsTensoringWith.hasBoundedCoherentCohomology`
* `AlgebraicGeometry.Scheme.IsFamilyPushforward.hasBoundedCoherentCohomology`
* `AlgebraicGeometry.Scheme.IsFamilyIntegral.hasBoundedCoherentCohomology`
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat CobordismGeneral.Localisation

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme

open SatakeTheory.RankOne _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry.Scheme.Modules SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {E : SSet.{u + 1}}
  {L : nerve (KFlatTuple P) ⟶ E} {q : E ⟶ operatorBase P} {X Y Z : P.FullSubcategory}

variable (h : IsDerivedQCohFamily P L q) {x : (familyValue q X : SSet.{u + 1}) _⦋0⦌}

include h

/-- Flat pullbacks keep bounded coherent cohomology. -/
theorem IsFamilyPullback.hasBoundedCoherentCohomology {f : Y ⟶ X} [Flat f.hom.left]
    [QuasiCompact f.hom.left] [QuasiSeparated f.hom.left] [IsLocallyNoetherian Y.obj.left]
    {F : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q Y} (hF : IsFamilyPullback q f F)
    (hx : HasBoundedCoherentModel q L x) :
    HasBoundedCoherentModel q L (F.app _ x) :=
  have := h.quasicategory_derivedQCoh Y
  HasBoundedCoherentModel.map_pullback (h.modelLocalization X) (h.modelLocalization_ι X)
    (h.modelLocalization Y) (h.modelLocalization_ι Y) f F
    (hF.areNaturallyEquivalent_modelLocalization h) hx

/-- Tensoring with a line bundle in a degree, for instance shifting, keeps bounded coherent
cohomology. -/
theorem IsTensoringWith.hasBoundedCoherentCohomology [IsLocallyNoetherian X.obj.left]
    {c : (familyValue q X : SSet.{u + 1}) _⦋0⦌} {B : X.obj.left.Modules} (hB : B.IsInvertible)
    {m : ℤ} (hc : IsPlacedSheaf q L B m c)
    {F : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q X} (hF : IsTensoringWith q c F)
    (hx : HasBoundedCoherentModel q L x) :
    HasBoundedCoherentModel q L (F.app _ x) := by
  have := h.quasicategory_derivedQCoh X
  obtain ⟨T, hT, hFT⟩ := hF
  obtain ⟨K, hK, hfp, hs⟩ := hx
  obtain ⟨G, hG, hG₀, ⟨eG⟩⟩ := hc
  obtain ⟨e, he⟩ := hT.exists_edge_modelLocalization h hK hG
  obtain ⟨a, ha⟩ := hFT.exists_edge x
  have hv : (lift (𝟙 (familyValue q X : SSet.{u + 1})) (SSet.const c) ≫ T).app (op ⦋0⦌) x =
      T.app (op ⦋0⦌) (x, c) := congrArg (T.app _) (Prod.ext rfl (SSet.const_app_vertex c x))
  exact HasBoundedCoherentModel.of_edge (L := L) ha (hv.symm ▸
    ⟨_, (h.isRepresentedBy_iff _ _).2 ⟨e, he⟩,
      Modules.boundedCoherent_tensorComplex_line G.property K.property.1 hG₀ hB eG hfp hs⟩)

/-- Proper pushforwards keep bounded coherent cohomology. -/
theorem IsFamilyPushforward.hasBoundedCoherentCohomology {f : X ⟶ Y} [IsProper f.hom.left]
    [X.obj.left.IsSeparated] [CompactSpace X.obj.left] [Y.obj.left.IsSeparated]
    [CompactSpace Y.obj.left] [IsLocallyNoetherian Y.obj.left]
    {R : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q Y} (hR : IsFamilyPushforward q f R)
    (hx : HasBoundedCoherentModel q L x) :
    HasBoundedCoherentModel q L (R.app _ x) := by
  obtain ⟨F, hY', hX', hF, ⟨adj⟩⟩ := hR
  obtain ⟨nX, UX, hUX, hUXc⟩ := exists_finite_affine_cover X.obj.left
  obtain ⟨nY, UY, hUY, hUYc⟩ := exists_finite_affine_cover Y.obj.left
  let hX (i : ULift.{u} (Fin nX)) : IsAffineOpen (UX i.down) := hUX i.down
  let hY (i : ULift.{u} (Fin nY)) : IsAffineOpen (UY i.down) := hUY i.down
  have hXc : ⨆ i : ULift.{u} (Fin nX), UX i.down = ⊤ := Equiv.ulift.iSup_comp.trans hUXc
  have hYc : ⨆ i : ULift.{u} (Fin nY), UY i.down = ⊤ := Equiv.ulift.iSup_comp.trans hUYc
  have := quasiCompact_finsetInf_ι UX hUX
  have hUf := isAffineOpen_finsetInf_inf_preimage UX f.hom.left hUX
  obtain ⟨L₀, R₀, hL₀, hR₀, ⟨adj₀⟩⟩ := exists_derivedAdjunction hX hY hYc hXc f.hom.left UX hUf
    hUXc (DX := ⟨_, hX'⟩) (DY := ⟨_, hY'⟩)
    (locX := ObjectProperty.homMk (h.modelLocalization X))
    (locY := ObjectProperty.homMk (h.modelLocalization Y))
    (h.isLocalizationAt_modelLocalization X) (h.isLocalizationAt_modelLocalization Y)
  have e : AreNaturallyEquivalent L₀.hom F :=
    areNaturallyEquivalent_of_natEquiv (natEquiv_of_comp (h.isLocalizationAt_modelLocalization Y)
      hX' (natEquiv_of_areNaturallyEquivalent
        (hL₀.trans (hF.areNaturallyEquivalent_modelLocalization h).symm)))
  obtain ⟨a, ha⟩ :=
    (adj₀.areNaturallyEquivalent_right adj e).symm.exists_edge x
  exact HasBoundedCoherentModel.of_edge (L := L) ha
    (HasBoundedCoherentModel.map_pushforward (h.modelLocalization X) (h.modelLocalization_ι X)
      (h.modelLocalization Y) (h.modelLocalization_ι Y) f hX hXc hY hYc UX hUf hUXc
      (h.isLocalizationAt_modelLocalization X) R₀.hom hR₀ hx)

/-- An integral functor along a flat and a proper morphism whose kernel is a line bundle keeps
bounded coherent cohomology. -/
theorem IsFamilyIntegral.hasBoundedCoherentCohomology {p₁ : Z ⟶ X} {p₂ : Z ⟶ Y}
    [Flat p₁.hom.left] [QuasiCompact p₁.hom.left] [QuasiSeparated p₁.hom.left]
    [IsProper p₂.hom.left] [Z.obj.left.IsSeparated] [CompactSpace Z.obj.left]
    [IsLocallyNoetherian Z.obj.left] [Y.obj.left.IsSeparated] [CompactSpace Y.obj.left]
    [IsLocallyNoetherian Y.obj.left] {K : Z.obj.left.Modules} (hK : K.IsInvertible)
    {Φ : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q Y}
    {c : (familyValue q Z : SSet.{u + 1}) _⦋0⦌} (hc : IsPlacedSheaf q L K 0 c)
    (hΦ : IsFamilyIntegral q p₁ p₂ c Φ) (hx : HasBoundedCoherentModel q L x) :
    HasBoundedCoherentModel q L (Φ.app _ x) := by
  have := h.quasicategory_derivedQCoh Y
  obtain ⟨F, T, R, hF, hT, hR, hΦ⟩ := hΦ
  obtain ⟨a, ha⟩ := hΦ.exists_edge x
  exact HasBoundedCoherentModel.of_edge (L := L) ha (hR.hasBoundedCoherentCohomology h
    (hT.hasBoundedCoherentCohomology h hK hc (hF.hasBoundedCoherentCohomology h hx)))

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme
