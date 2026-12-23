import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartTStructure
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.CompactDegrees
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.AffineNeighbourhoods
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.AffineMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SchemeCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.TensorDegrees
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.CompactObjects
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.CompactFunctions

/-!
# Degrees of crystals on smooth schemes

The degrees of a crystal on a smooth scheme are read on affine open sets.  Compact crystals are
bounded above; so are crystals that are invertible for the tensor product.

## Main results

* `SatakeTheory.Transforms.isLocallyReached_schemePoint`: affine open sets reach all points.
* `SatakeTheory.Transforms.Crystals.exists_tStructure_schemePoints`: the t-structure.
* `SatakeTheory.Transforms.Crystals.exists_isLE_of_factorsFiniteSums`: compact crystals.
* `SatakeTheory.Transforms.Crystals.exists_isLE_of_tensor_iso_unit`: invertible crystals.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory DerivedGeometry DerivedGeometry.ClassicalPrestack
  Opposite
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint CategoryTheory.Triangulated
open scoped AlgebraicGeometry
open AlgebraicGeometry (Spec Scheme algSpec IsOpenImmersion IsSeparated QuasiCompact
  IsClosedImmersion)
open DerivedGeometry.Prestack (isStableCategory_qcoh isCocomplete_qcoh
  preservesSmallColimits_underlyingPullback_field)

namespace SatakeTheory.Transforms

section Cover

variable {k : Type u} [Field k] {Q : Over (Spec (.of k))} {J : Type*} {B : J → CommAlgCat.{u} k}
  (ι : ∀ j, (algSpec (.of k)).obj (op (B j)) ⟶ Q) [∀ j, IsOpenImmersion (ι j).left]
  (hι : ∀ q : Q.left, ∃ j, q ∈ Set.range (ι j).left)

include hι in
/-- **Affine open sets that cover a scheme** reach all its points. -/
theorem isLocallyReached_schemePoint (x : (schemePoints Q).obj) :
    (schemePoints Q).IsLocallyReached RingHom.Smooth (fun j => schemePoint (ι j)) x := by
  intro p
  obtain ⟨T, τ⟩ := x
  change (algSpec (.of k)).obj (op T) ⟶ Q at τ
  change PrimeSpectrum T at p
  obtain ⟨j, hj⟩ := hι (τ.left p)
  let U : TopologicalSpace.Opens (PrimeSpectrum T) := τ.left ⁻¹ᵁ (ι j).left.opensRange
  obtain ⟨_, ⟨f, rfl⟩, hf, hfU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show p ∈ (U : Set (PrimeSpectrum T)) from hj) U.isOpen
  obtain ⟨⟨T', τ'⟩, m, hm, hp, e, he⟩ := exists_localization (X := schemePoints Q) (a := ⟨T, τ⟩)
    (g := f) (p := p) hf
  change (algSpec (.of k)).obj (op T') ⟶ Q at τ'
  refine ⟨⟨T', τ'⟩, m, hm, hp, j, ?_⟩
  obtain ⟨g, hg⟩ := exists_hom_of_range_subset (ι j) τ' (by
    rintro _ ⟨q, rfl⟩
    have h1 : (algSpec (.of k)).map m.1.op ≫ τ = τ' := m.2
    have h2 : τ'.left q = τ.left (((algSpec (.of k)).map m.1.op).left q) :=
      congrArg (fun h => h.left q) h1.symm
    rw [h2]
    refine hfU fun hq : m.1.hom f ∈ q.asIdeal => q.2.ne_top (q.asIdeal.eq_top_of_isUnit_mem hq ?_)
    have h3 : m.1.hom f = e.hom.hom (algebraMap T (Localization.Away f) f) :=
      AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom he) f
    have h4 : IsUnit (algebraMap T (Localization.Away f) f) :=
      IsLocalization.Away.algebraMap_isUnit f
    let e' : Localization.Away f →ₐ[k] T' := e.hom.hom
    exact h3 ▸ h4.map e')
  exact ⟨CategoryOfElements.homMk _ _ g hg⟩

end Cover

variable {k : Type u} [Field k]

/-- **Affine charts** of a smooth scheme in open sets. -/
theorem exists_affine_chart {Y : Over (Spec (.of k))} [AlgebraicGeometry.Smooth Y.hom]
    (W : Y.left.Opens) {y : Y.left} (hy : y ∈ W) : ∃ (R : CommAlgCat.{u} k)
      (r : (algSpec (.of k)).obj (op R) ⟶ Y), Algebra.Smooth k R ∧ IsOpenImmersion r.left ∧
        y ∈ Set.range r.left ∧ Set.range r.left ⊆ W := by
  have : IsClosedImmersion (𝟙 Y : Y ⟶ Y).left := inferInstanceAs (IsClosedImmersion (𝟙 Y.left))
  obtain ⟨R, r, I, r', hR, hr, hy', hW, h⟩ := exists_affine_neighbourhood (𝟙 Y) W y
    fun σ (hσ : σ = y) => hσ ▸ hy
  have := h.isIso_snd_of_isIso
  let q := (algSpec (.of k)).map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)).op
  refine ⟨R, r, hR, hr, hy', ?_⟩
  have h1 : r = inv q ≫ r' := by rw [IsIso.eq_inv_comp, ← h.w, Category.comp_id]
  rw [h1]
  rintro _ ⟨x, rfl⟩
  exact hW ⟨(inv q).left x, rfl⟩

namespace Crystals

variable [CharZero k]

/-- Compact crystals are compact in the stable category. -/
theorem factorsFiniteSums_toStable_iff {X : ClassicalPrestack k} {K : Crystals X} :
    CompactThick.factorsFiniteSums.{u} _ ((toStable X).obj K) ↔
      CompactThick.factorsFiniteSums.{u} _ K := by
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh X.deRham)) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_qcoh _)
  refine ⟨factorsFiniteSums_of_fullyFaithful, fun hK => ?_⟩
  let e : (ofStable X).obj ((toStable X).obj K) ≅ K := (ofStable X).asEquivalence.counitIso.app K
  exact factorsFiniteSums_of_fullyFaithful (F := ofStable X)
    ((CompactThick.factorsFiniteSums.{u} _).prop_of_iso e.symm hK)

/-- **The crystal of functions is compact.** -/
theorem factorsFiniteSums_unit (Y : Over (Spec (.of k))) [IsSeparated Y.hom]
    [AlgebraicGeometry.Smooth Y.hom] [QuasiCompact Y.hom] :
    CompactThick.factorsFiniteSums.{u} _ (𝟙_ (Crystals (schemePoints Y))) := by
  have := quasicategory_dgAlgebra k
  let Z := (schemePoints Y).deRham
  have h : SSet.IsCardinalCompact.{u} Cardinal.aleph0 (Prestack.structureSheaf Z) :=
    isCardinalCompact_structureSheaf_of_smooth Y
  have h' : CompactThick.factorsFiniteSums.{u} (StableHomotopy (isStableCategory_qcoh Z))
    (unitObject Z) := (StableHomotopy.isCardinalCompact_iff (isCocomplete_qcoh Z) _).1 h
  obtain ⟨i⟩ := nonempty_toColours_unitObject_iso (isCoCartesianFamily_moduleFamilyProj k) Z
  exact factorsFiniteSums_toStable_iff.1 ((CompactThick.factorsFiniteSums.{u} _).prop_of_iso
    ((ofStable (schemePoints Y)).asEquivalence.unitIso.app _ ≪≫ (toStable _).mapIso i) h')

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- The degrees of a crystal at an affine open set are those of its restriction. -/
theorem isLE_pointComplex_schemePoint_iff {Q : Over (Spec (.of k))} {B : CommAlgCat.{u} k}
    (ι : (algSpec (.of k)).obj (op B) ⟶ Q) [Algebra.Smooth k B]
    [Algebra.Smooth k ((schemePoints Q).p.obj (schemePoint ι))]
    {M : Crystals (schemePoints Q)} {n : ℤ} :
    ((pointComplex (schemePoint ι)).obj M).IsLE n ↔
      ((Crystals.pull (schemeMap ι)).obj M : Crystals (affinePoints B)).IsLE n := by
  obtain ⟨i⟩ := nonempty_affineComplex_pointPrestack (schemePoint ι)
  obtain ⟨j⟩ := nonempty_chartComplex_universalPoint B
  obtain ⟨l, hl⟩ := exists_hom_pointPrestack (schemePoint ι) (universalPoint B)
  let m : schemePoint ι ⟶ (schemeMap ι).obj (universalPoint B) :=
    ⟨𝟙 B, congrArg (· ≫ ι) ((algSpec (.of k)).map_id _)⟩
  obtain ⟨e⟩ := Crystals.nonempty_pull_iso (F := schemeMap ι) (G := pointPrestack (schemePoint ι))
    m l ((Category.comp_id (𝟙 B)).trans (hl.trans (universalHom_universalPoint B)).symm)
  let a : (pointComplex (schemePoint ι)).obj M ≅
      (pointComplex (universalPoint B)).obj ((Crystals.pull (schemeMap ι)).obj M) :=
    i.app M ≪≫ (affineComplex B).mapIso (e.symm.app M) ≪≫ (j.symm.app _)
  exact isLE_iff_universalPoint.symm.subst (p := fun p => _ ↔ p) ⟨(·.of_iso a), (·.of_iso a.symm)⟩

/-- **The t-structure of crystals on a smooth scheme** is read on affine open sets. -/
theorem exists_tStructure_schemePoints (Y : Over (Spec (.of k))) [IsSeparated Y.hom]
    [AlgebraicGeometry.Smooth Y.hom] :
    ∃ (Λ : Type (u + 1)) (R : Λ → CommAlgCat.{u} k) (ι : ∀ l, (algSpec (.of k)).obj (op (R l)) ⟶ Y)
      (_ : ∀ l, Algebra.Smooth k ((schemePoints Y).p.obj (schemePoint (ι l))))
      (t : TStructure (StableHomotopy (isStableCategory_qcoh (schemePoints Y).deRham))),
      (∀ l, IsOpenImmersion (ι l).left) ∧ (∀ y, ∃ l, y ∈ Set.range (ι l).left) ∧ ∀ n F,
        (t.le n F ↔ ∀ l, ∀ m > n, IsZero ((chartCohomology (schemePoint (ι l)) m).obj F)) ∧
        (t.ge n F ↔ ∀ l, ∀ m < n, IsZero ((chartCohomology (schemePoint (ι l)) m).obj F)) := by
  choose R ι hR hι hy hι' using fun y : ULift.{u + 1} Y.left =>
    exists_affine_chart (Y := Y) ⊤ (y := y.down) trivial
  let a y : (schemePoints Y).obj := schemePoint (ι y)
  have ha (y) : Algebra.Smooth k ((schemePoints Y).p.obj (a y)) := hR y
  have hX := hasFibreProducts_schemePoints Y
  have hl (y) : (schemePoints Y).HasInfinitesimalLifting (a y) :=
    hasInfinitesimalLifting_of_isOpenImmersion (ι y)
  have hc (y : Y.left) : ∃ l, y ∈ Set.range (ι l).left := ⟨⟨y⟩, hy _⟩
  have hr (x : (schemePoints Y).obj) (_ : IsReduced ((schemePoints Y).p.obj x)) :
      ∀ p : PrimeSpectrum ((schemePoints Y).p.obj x), ∃ (i : _) (b : (schemePoints Y).obj)
        (m : x ⟶ b), Nonempty (a i ⟶ b) ∧ ((schemePoints Y).p.map m).hom.toRingHom.Smooth ∧
          p ∈ Set.range (PrimeSpectrum.comap ((schemePoints Y).p.map m).hom.toRingHom) := fun p =>
    let ⟨b, m, hm, hp, l, hl⟩ := isLocallyReached_schemePoint ι hc x p
    ⟨l, b, m, hl, hm, hp⟩
  obtain ⟨t, ht⟩ := exists_tStructure_chartCohomology a hr hX hl
  exact ⟨_, R, ι, ha, t, hι, hc, fun n F => ⟨(ht n F).1.trans ⟨fun h y => h _ (hl y),
    fun h w _ hw m hm => isZero_chartCohomology_of_charts a hr hX hl (fun y => h y m hm) w hw⟩,
    (ht n F).2.trans ⟨fun h y => h _ (hl y),
      fun h w _ hw m hm => isZero_chartCohomology_of_charts a hr hX hl (fun y => h y m hm) w hw⟩⟩⟩

/-- **Compact crystals are bounded above.** -/
theorem exists_isLE_of_factorsFiniteSums {Y : Over (Spec (.of k))} [IsSeparated Y.hom]
    [AlgebraicGeometry.Smooth Y.hom] {K : Crystals (schemePoints Y)}
    (hK : CompactThick.factorsFiniteSums.{u} _ K) : ∃ n, K.IsLE n := by
  obtain ⟨Λ, R, ι, ha, t, hι, hc, ht⟩ := exists_tStructure_schemePoints Y
  let hC := isStableCategory_qcoh (schemePoints Y).deRham
  have : HasCoproducts.{u} (StableHomotopy hC) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_qcoh _)
  have h₁ : (t.ge 0).IsClosedUnderColimitsOfShape (Discrete (ULift.{u} ℕ)) := ⟨fun N ⟨h⟩ => by
    refine (ht 0 N).2.2 fun l i hi => ?_
    let w := schemePoint (ι l)
    have : PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) (chartRestriction w) :=
      FurtherTheory.StableHomotopy.preservesCoproducts (isCocomplete_qcoh _)
        (preservesSmallColimits_underlyingPullback_field _) _
    have : PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) (chartCohomology w i) :=
      inferInstanceAs (PreservesColimitsOfShape _
        (chartRestriction w ⋙ toComplex w ⋙ DerivedCategory.homologyFunctor _ i))
    exact (isColimitOfPreserves (chartCohomology w i) h.isColimit).isZero_pt
      (Functor.isZero _ fun j => (ht 0 _).2.1 (h.prop_diag_obj j) l i hi)⟩
  have h₂ (N) (hN : ∀ n, t.ge n N) : IsZero N := by
    refine isZero_of_chartModule (fun l => schemePoint (ι l)) (fun x _ p =>
      let ⟨b, m, hm, hp, l, hl⟩ := isLocallyReached_schemePoint ι hc x p
      ⟨l, b, m, hl, hm, hp⟩) fun l n => ?_
    obtain ⟨e⟩ := nonempty_chartModule_shift_iso (schemePoint (ι l)) N n
    exact ((ht (n + 1) N).2.1 (hN _) l n (lt_add_one n)).of_iso e
  obtain ⟨n, hn⟩ := exists_forall_isGE_hom_eq_zero.{u} t h₂ (factorsFiniteSums_toStable_iff.2 hK)
  have hn' : t.IsLE ((toStable _).obj K) (n - 1) :=
    (t.isLE_iff_orthogonal (n - 1) n (by lia) _).2 fun N f hN => hn N hN f
  exact ⟨n - 1, .of_isLocallyReached (fun w _ => isLocallyReached_schemePoint ι hc w) fun l =>
    (DerivedCategory.isLE_iff _ _).2 ((ht _ _).1.1 hn'.le l)⟩

/-- **Invertible crystals are bounded above.** -/
theorem exists_isLE_of_tensor_iso_unit {Y : Over (Spec (.of k))} [IsSeparated Y.hom]
    [AlgebraicGeometry.Smooth Y.hom] [QuasiCompact Y.hom] {K K' : Crystals (schemePoints Y)}
    (i : K ⊗ K' ≅ 𝟙_ _) : ∃ n, K.IsLE n := by
  have := isEquivalence_tensorLeft_of_tensorIso (β_ _ _ ≪≫ i) i
  exact exists_isLE_of_factorsFiniteSums (factorsFiniteSums_of_fullyFaithful (F := tensorLeft K')
    ((CompactThick.factorsFiniteSums.{u} _).prop_of_iso (β_ _ _ ≪≫ i).symm
      (factorsFiniteSums_unit Y)))

end Crystals

end SatakeTheory.Transforms

end
