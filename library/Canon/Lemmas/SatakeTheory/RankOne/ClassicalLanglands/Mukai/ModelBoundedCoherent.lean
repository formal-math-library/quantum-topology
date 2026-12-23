import Canon.DerivedGeometry.DerivedQCohTensor
import Canon.Lemmas.ClassicalLanglands.SchemeFamily
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.BoundedCoherentStable
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.DerivedAdjunctionModel

/-!
# Bounded coherent cohomology in a family of derived categories

Let `q` be a family over schemes and `l_X` its map from K-flat complexes on `X` to `D(X)`. Having
bounded coherent cohomology is invariant under invertible edges, and a functor between two fibres
keeps it as soon as it keeps it on the images of K-flat complexes with bounded coherent homology.
In particular flat inverse images and proper direct images keep it.

## Main results

* `AlgebraicGeometry.Scheme.HasBoundedCoherentModel.of_edge`
* `AlgebraicGeometry.Scheme.HasBoundedCoherentModel.map`
* `AlgebraicGeometry.Scheme.HasBoundedCoherentModel.map_pullback`
* `AlgebraicGeometry.Scheme.HasBoundedCoherentModel.map_pushforward`
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {E : SSet.{u + 1}}
  {q : E ⟶ operatorBase P} {L : nerve (KFlatTuple P) ⟶ E} {X Y : P.FullSubcategory}

/-- The cohomology sheaves of a complex are of finite presentation and almost all zero. -/
def hasBoundedCoherentHomology (X : Scheme.{u}) : ObjectProperty (CochainComplex X.Modules ℤ) :=
  fun K ↦ (∀ n : ℤ, SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) (K.homology n)) ∧
    ∃ s : Finset ℤ, ∀ n ∉ s, IsZero (K.homology n)

namespace HasBoundedCoherentModel

/-- Bounded coherent cohomology is invariant under invertible edges. -/
theorem of_edge [Quasicategory (familyValue q X : SSet.{u + 1})]
    {x y : (familyValue q X : SSet.{u + 1}) _⦋0⦌} {e : SSet.Edge x y}
    (he : InfinityCat.IsInvertibleEdge e) (h : HasBoundedCoherentModel q L y) :
    HasBoundedCoherentModel q L x := by
  obtain ⟨K, ⟨z, e', hz, he'⟩, h⟩ := h
  have := SSet.quasicategory₂_truncation (E := (familyValue q X : SSet.{u + 1}))
  obtain ⟨g, c⟩ := (Truncated.Quasicategory₂.fill21 e.toTruncated e'.toTruncated).some
  refine ⟨K, ⟨z, SSet.Edge.ofTruncated g, hz, ?_⟩, h⟩
  rw [isInvertibleEdge_iff_isIso_class] at he he' ⊢
  exact (Truncated.HomotopyCategory.homMk_comp_homMk c).symm ▸ inferInstanceAs
    (IsIso (Truncated.HomotopyCategory.homMk e.toTruncated ≫
      Truncated.HomotopyCategory.homMk e'.toTruncated))

variable (lX : nerve (isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶ familyValue q X)
  (hlX : lX ≫ (familyValue q X).ι = nerveMap (KFlatTuple.single X) ≫ L)

include hlX in
/-- The value at a K-flat complex with bounded coherent homology has bounded coherent
cohomology. -/
theorem of_complex {K : (isKFlatQuasicoherent X.obj.left).FullSubcategory}
    (hK : hasBoundedCoherentHomology X.obj.left K.obj) :
    HasBoundedCoherentModel q L (lX.app (op ⦋0⦌) (nerveEquiv.symm K)) :=
  ⟨K, ⟨lX.app (op ⦋0⦌) (nerveEquiv.symm K), Edge.id _,
    congr($(hlX).app (op ⦋0⦌) (nerveEquiv.symm K)), isInvertibleEdge_id _⟩, hK⟩

include hlX in
/-- An object with bounded coherent cohomology is the value at a complex with bounded coherent
homology, up to an invertible edge. -/
theorem exists_edge {x : (familyValue q X : SSet.{u + 1}) _⦋0⦌}
    (h : HasBoundedCoherentModel q L x) :
    ∃ K : (isKFlatQuasicoherent X.obj.left).FullSubcategory,
      hasBoundedCoherentHomology X.obj.left K.obj ∧
        ∃ e : SSet.Edge x (lX.app (op ⦋0⦌) (nerveEquiv.symm K)), InfinityCat.IsInvertibleEdge e :=
          by
  obtain ⟨K, ⟨y, e, hy, he⟩, hK⟩ := h
  obtain rfl : y = lX.app (op ⦋0⦌) (nerveEquiv.symm K) :=
    Subtype.ext (hy.trans congr($(hlX).app (op ⦋0⦌) (nerveEquiv.symm K)).symm)
  exact ⟨K, hK, e, he⟩

include hlX in
/-- A functor keeps bounded coherent cohomology if it does so on the complexes with bounded
coherent homology. -/
theorem map [Quasicategory (familyValue q Y : SSet.{u + 1})]
    (Φ : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q Y)
    (hΦ : ∀ K : (isKFlatQuasicoherent X.obj.left).FullSubcategory,
      hasBoundedCoherentHomology X.obj.left K.obj →
        HasBoundedCoherentModel q L (Φ.app _ (lX.app (op ⦋0⦌) (nerveEquiv.symm K))))
    {x : (familyValue q X : SSet.{u + 1}) _⦋0⦌} (h : HasBoundedCoherentModel q L x) :
    HasBoundedCoherentModel q L (Φ.app _ x) := by
  obtain ⟨K, hK, e, he⟩ := exists_edge lX hlX h
  exact of_edge (IsInvertibleEdge.map he Φ) (hΦ K hK)

variable (lY : nerve (isKFlatQuasicoherent Y.obj.left).FullSubcategory ⟶ familyValue q Y)
  (hlY : lY ≫ (familyValue q Y).ι = nerveMap (KFlatTuple.single Y) ≫ L)

include hlX hlY in
/-- A functor given on K-flat complexes by `G` keeps bounded coherent cohomology if `G` keeps
bounded coherent homology. -/
theorem map_of_areNaturallyEquivalent [Quasicategory (familyValue q Y : SSet.{u + 1})]
    (Φ : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q Y)
    {G : (isKFlatQuasicoherent X.obj.left).FullSubcategory ⥤
      (isKFlatQuasicoherent Y.obj.left).FullSubcategory}
    (hΦ : InfinityCat.AreNaturallyEquivalent (lX ≫ Φ) (nerveMap G ≫ lY))
    (hG : ∀ K, hasBoundedCoherentHomology X.obj.left K.obj →
      hasBoundedCoherentHomology Y.obj.left (G.obj K).obj)
    {x : (familyValue q X : SSet.{u + 1}) _⦋0⦌} (h : HasBoundedCoherentModel q L x) :
    HasBoundedCoherentModel q L (Φ.app _ x) :=
  map lX hlX Φ (fun K hK ↦ by
    obtain ⟨e, he⟩ := hΦ.exists_edge (nerveEquiv.symm K)
    refine of_edge (L := L) he ?_
    convert of_complex lY hlY (hG K hK) using 1
    exact congrArg (lY.app _) (nerveEquiv.injective rfl)) h

include hlX hlY in
/-- Flat inverse images keep bounded coherent cohomology. -/
theorem map_pullback [Quasicategory (familyValue q Y : SSet.{u + 1})] (f : Y ⟶ X)
    [Flat f.hom.left] [QuasiCompact f.hom.left] [QuasiSeparated f.hom.left]
    [IsLocallyNoetherian Y.obj.left]
    (F : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q Y)
    (hF : InfinityCat.AreNaturallyEquivalent (lX ≫ F)
      (nerveMap (kFlatPullback f.hom.left) ≫ lY))
    {x : (familyValue q X : SSet.{u + 1}) _⦋0⦌} (h : HasBoundedCoherentModel q L x) :
    HasBoundedCoherentModel q L (F.app _ x) :=
  map_of_areNaturallyEquivalent lX hlX lY hlY F hF
    (fun K hK ↦ Modules.boundedCoherent_pullback f.hom.left K.obj K.property.1 hK.1 hK.2) h

include hlX hlY in
/-- Proper direct images keep bounded coherent cohomology. -/
theorem map_pushforward [Quasicategory (familyValue q X : SSet.{u + 1})]
    [Quasicategory (familyValue q Y : SSet.{u + 1})] [X.obj.left.IsSeparated]
    [Y.obj.left.IsSeparated] (f : X ⟶ Y) [IsProper f.hom.left] [QuasiCompact f.hom.left]
    [QuasiSeparated f.hom.left] [IsLocallyNoetherian Y.obj.left]
    {ι κ : Type u} [LinearOrder ι] [Fintype ι] [LinearOrder κ] [Fintype κ]
    {U : ι → X.obj.left.Opens} (hU : ∀ i, IsAffineOpen (U i)) (hUcov : ⨆ i, U i = ⊤)
    {V : κ → Y.obj.left.Opens} (hV : ∀ i, IsAffineOpen (V i)) (hVcov : ⨆ i, V i = ⊤)
    {ι' : Type} [LinearOrder ι'] [Fintype ι'] (U' : ι' → X.obj.left.Opens)
    [∀ s : Finset ι', QuasiCompact (s.inf U').ι]
    (hUf : ∀ s : Finset ι', s.Nonempty → ∀ W : Y.obj.left.Opens, IsAffineOpen W →
      IsAffineOpen (s.inf U' ⊓ f.hom.left ⁻¹ᵁ W))
    (hU'cov : ⨆ i, U' i = ⊤)
    (hloc : SSet.IsLocalizationAt (nerveEdges (kFlatQuasiIso X.obj.left)) lX)
    (R : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q Y)
    (hR : InfinityCat.AreNaturallyEquivalent ((nerveMap (Modules.toKFlat hU) ≫ lX) ≫ R)
      (nerveMap (Modules.cechFunctor U' ⋙
          (Modules.qcPushforward f.hom.left).mapHomologicalComplex (.up ℤ)) ≫
        nerveMap (Modules.toKFlat hV) ≫ lY))
    {x : (familyValue q X : SSet.{u + 1}) _⦋0⦌} (h : HasBoundedCoherentModel q L x) :
    HasBoundedCoherentModel q L (R.app _ x) := by
  refine map lX hlX R (fun K hK ↦ ?_) h
  obtain ⟨e, he⟩ := (Modules.kFlat_roundTrip hU hUcov
    (D := (⟨(familyValue q X : SSet.{u + 1}), ‹Quasicategory (familyValue q X : SSet.{u + 1})›⟩ :
      SSet.QCat.{u + 1}))
    (loc := ObjectProperty.homMk lX) hloc).exists_edge (nerveEquiv.symm K)
  refine of_edge (IsInvertibleEdge.map he R) ?_
  obtain ⟨e', he'⟩ := hR.exists_edge (nerveEquiv.symm ((Modules.ofKFlat X.obj.left).obj K))
  refine of_edge (L := L) he' ?_
  let M := ((Modules.qcPushforward f.hom.left).mapHomologicalComplex (.up ℤ)).obj
    ((Modules.cechFunctor U').obj ((Modules.ofKFlat X.obj.left).obj K))
  suffices hM : hasBoundedCoherentHomology Y.obj.left ((Modules.toKFlat hV).obj M).obj by
    convert of_complex lY hlY hM using 1
    exact congrArg (lY.app _) (nerveEquiv.injective rfl)
  have h₁ : hasBoundedCoherentHomology Y.obj.left
      (((Modules.qcProp Y.obj.left).ι.mapHomologicalComplex (.up ℤ)).obj M) :=
    Modules.boundedCoherent_pushforward f.hom.left U' hUf hU'cov K.obj K.property.1 hK.1 hK.2
  let r := (((Modules.qcProp Y.obj.left).ι.mapHomologicalComplex (.up ℤ)).map
    ((Modules.kFlatReplacementToSections hV).app M))
  let s : ((Modules.qcProp Y.obj.left).ι.mapHomologicalComplex (.up ℤ)).obj M ⟶ _ :=
    (((Modules.qcProp Y.obj.left).ι.mapHomologicalComplex (.up ℤ)).map
    ((Modules.toSectionsReplacement hV).app M))
  have hr : QuasiIso r :=
    (Modules.quasiIso_qc_iff _).1 (Modules.quasiIso_kFlatReplacementToSections hV M)
  have hs : QuasiIso s :=
    (Modules.quasiIso_qc_iff _).1 (Modules.quasiIso_toSectionsReplacement hV hVcov M)
  let i (n : ℤ) := (isoOfQuasiIsoAt r n) ≪≫ (isoOfQuasiIsoAt s n).symm
  refine ⟨fun n ↦ ?_,
    h₁.2.imp fun t ht n hn ↦ (ht n hn).of_iso (i n)⟩
  have := h₁.1 n
  exact Modules.isFinitePresentation_of_coherent (Modules.coherent.prop_of_iso (i n).symm
    ⟨Modules.isQuasicoherent_of_isFinitePresentation _,
      Modules.hasFiniteSections_of_isFinitePresentation _⟩)

end HasBoundedCoherentModel

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme
