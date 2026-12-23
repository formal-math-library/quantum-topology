import Canon.Lemmas.InfinityCat.ReplacementAdjunction
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Resolution.KFlatLocalization

/-!
# The infinity-localisation of K-flat complexes of D-modules

On a smooth separated quasi-compact scheme over a field of characteristic zero a localisation of
the nerve of all complexes of quasi-coherent D-modules at quasi-isomorphisms restricts to one of
the complexes with K-flat underlying complexes.

## Main results

* `DerivedGeometry.SmoothCrystals.exists_kFlatResolution_inverse`: the K-flat resolution as an
  inverse of the inclusion up to zigzags;
* `DerivedGeometry.SmoothCrystals.isLocalizationAt_nerveMap_fromKFlat`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open AlgebraicGeometry CategoryTheory Simplicial SSet InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

open _root_.DerivedGeometry

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

omit [CharZero k] in
/-- A functor joined to the identity by a zigzag of quasi-isomorphisms keeps them. -/
theorem qcQuasiIso_map_of_zigzag {F S : CochainComplex (DModule X) ℤ ⥤ CochainComplex (DModule X) ℤ}
    (r : F ⟶ S) (t : 𝟭 _ ⟶ S) (hr : ∀ K, qcQuasiIso X (r.app K))
    (ht : ∀ K, qcQuasiIso X (t.app K)) {K L : CochainComplex (DModule X) ℤ} (φ : K ⟶ L)
    (hφ : qcQuasiIso X φ) : qcQuasiIso X (F.map φ) := by
  let W := qcQuasiIso X
  have h₁ : W (S.map φ) := W.of_precomp (t.app K) (S.map φ) (ht K)
    (t.naturality φ ▸ W.comp_mem _ _ hφ (ht L))
  exact W.of_postcomp (F.map φ) (r.app L) (hr L)
    ((r.naturality φ).symm ▸ W.comp_mem _ _ (hr K) h₁)

variable [X.left.IsSeparated] [Smooth X.hom] [CompactSpace X.left]

variable (X) in
/-- **Resolution among K-flat complexes.** The K-flat resolution preserves quasi-isomorphisms and
is inverse to the inclusion up to natural zigzags of quasi-isomorphisms on either side. -/
theorem exists_kFlatResolution_inverse :
    ∃ (R : CochainComplex (DModule X) ℤ ⥤ (isKFlatDModuleComplex X).FullSubcategory)
      (S : CochainComplex (DModule X) ℤ ⥤ CochainComplex (DModule X) ℤ)
      (M : (isKFlatDModuleComplex X).FullSubcategory ⥤
        (isKFlatDModuleComplex X).FullSubcategory)
      (r : R ⋙ fromKFlat X ⟶ S) (t : 𝟭 _ ⟶ S) (τ : fromKFlat X ⋙ R ⟶ M) (σ : 𝟭 _ ⟶ M),
      (∀ K L (φ : K ⟶ L), qcQuasiIso X φ →
        (qcQuasiIso X).inverseImage (fromKFlat X) (R.map φ)) ∧
      (∀ K, qcQuasiIso X (r.app K)) ∧ (∀ K, qcQuasiIso X (t.app K)) ∧
      (∀ K, (qcQuasiIso X).inverseImage (fromKFlat X) (τ.app K)) ∧
      ∀ K, (qcQuasiIso X).inverseImage (fromKFlat X) (σ.app K) := by
  obtain ⟨R, S, r, t, hS, hr, ht⟩ := exists_kFlatResolution_zigzag (X := X)
  let J := fromKFlat X
  let M : (isKFlatDModuleComplex X).FullSubcategory ⥤
      (isKFlatDModuleComplex X).FullSubcategory :=
    (isKFlatDModuleComplex X).lift (J ⋙ S ⋙ qcInclusion X) fun K ↦ hS _ K.property
  let σ : 𝟭 _ ⟶ M :=
    { app := fun K ↦ ObjectProperty.homMk ((qcInclusion X).map (t.app (J.obj K)))
      naturality := fun _ _ φ ↦ InducedCategory.hom_ext (((qcInclusion X).map_comp _ _).symm.trans
        ((congrArg (qcInclusion X).map (t.naturality (J.map φ))).trans
          ((qcInclusion X).map_comp _ _))) }
  let τ : J ⋙ R ⟶ M :=
    { app := fun K ↦ ObjectProperty.homMk ((qcInclusion X).map (r.app (J.obj K)))
      naturality := fun _ _ φ ↦ InducedCategory.hom_ext (((qcInclusion X).map_comp _ _).symm.trans
        ((congrArg (qcInclusion X).map (r.naturality (J.map φ))).trans
          ((qcInclusion X).map_comp _ _))) }
  exact ⟨R, S, M, r, t, τ, σ, fun _ _ φ hφ ↦ qcQuasiIso_map_of_zigzag r t hr ht φ hφ, hr, ht,
    fun K ↦ hr (J.obj K), fun K ↦ ht (J.obj K)⟩

/-- **A localisation of all complexes of quasi-coherent D-modules restricts to one of the
complexes with K-flat underlying complexes.** -/
theorem isLocalizationAt_nerveMap_fromKFlat {D : SSet.{u + 1}} [Quasicategory D]
    {loc : nerve (CochainComplex (DModule X) ℤ) ⟶ D}
    (hloc : IsLocalizationAt (nerveEdges (qcQuasiIso X)) loc) :
    IsLocalizationAt (nerveEdges ((qcQuasiIso X).inverseImage (fromKFlat X)))
      (nerveMap (fromKFlat X) ≫ loc) := by
  obtain ⟨R, S, M, r, t, τ, σ, hR, hr, ht, hτ, hσ⟩ := exists_kFlatResolution_inverse X
  exact isLocalizationAt_nerveMap_comp_of_zigzag hloc (fromKFlat X) R (fun _ _ _ hf ↦ hf) hR σ τ
    hσ hτ t r ht hr

end SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

end
