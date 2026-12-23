import Canon.Lemmas.MainEquivalence.Covectors.Proofs.ChartIndependence
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.ExteriorCrystals
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.SchemeCharts

/-!
# Covectors of crystals on affine schemes

The covectors of a crystal on a prestack at a chart are those of its restriction to the affine
scheme of the chart, and the covectors of a crystal on a smooth affine scheme with coordinates are
given by the modules of sections.

## Main definition

* `SatakeTheory.MainEquivalence.affineRestriction`: restrictions to affine schemes.

## Main results

* `SatakeTheory.MainEquivalence.isCharacteristic_restriction_iff`: charts of a prestack.
* `SatakeTheory.MainEquivalence.isCharacteristic_affine_iff`: affine schemes.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TensorProduct LanglandsTheory
open DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
open DerivedGeometry.ClassicalPrestack
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open LanglandsStatement (testScheme testHom)
open Algebra.TensorProduct (productMap)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {A : Type u} [CommRing A] [Algebra k A]

section Charts

variable {X : ClassicalPrestack k} (w : X.obj)

/-- The restriction of crystals to a point, as crystals on the affine scheme. -/
def affineRestriction : StableHomotopy (isStableCategory_qcoh X.deRham) ⥤
    AffineCrystals k (X.p.obj w) :=
  chartRestriction w

instance : (affineRestriction w).Additive :=
  inferInstanceAs (hoPull (deRhamMap (pointFunctor X (𝟙 (pointSpec w))))).Additive

instance : (affineRestriction w).Linear k :=
  inferInstanceAs ((hoPull (deRhamMap (pointFunctor X (𝟙 (pointSpec w))))).Linear k)

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [Algebra.Smooth k (X.p.obj w)]

/-- The modules of a crystal at a point are those of its restriction, in all degrees. -/
theorem nonempty_shift_chartModule_iso (i : ℤ) : Nonempty (shiftFunctor _ i ⋙ chartModule w ≅
    affineRestriction w ⋙ shiftFunctor _ i ⋙ sectionModule k (X.p.obj w)) := by
  obtain ⟨_, _⟩ : ∃ _ : (affineRestriction w).CommShift ℤ, (affineRestriction w).IsTriangulated :=
    StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_qcoh X.deRham)
      (hD := isStableCategory_qcoh (LanglandsStatement.schemeDeRham (pointSpec w)))
        (F := Frame.pointRestriction X w) (preservesSmallColimits_underlyingPullback_field _)
  let S : AffineCrystals k (X.p.obj w) ⥤ ModuleCat.{u} (differentialOperators k (X.p.obj w)) :=
    sectionModule k (X.p.obj w)
  have h : chartModule w = affineRestriction w ⋙ S := rfl
  rw [h]
  exact ⟨(Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((affineRestriction w).commShiftIso i) S ≪≫ Functor.associator _ _ _⟩

/-- **The covectors of a crystal at a chart** are those of its restriction. -/
theorem isCharacteristic_restriction_iff {F : StableHomotopy (isStableCategory_qcoh X.deRham)}
    {α : A →ₐ[k] End F} {i : ℤ} {n : ℕ} {c : CoordinateSystem k (X.p.obj w) (Fin n)} {K : Type*}
    [CommRing K] [IsDomain K] {q : A ⊗[k] X.p.obj w →+* K} {η : Fin n → K} :
    c.IsCharacteristic (chartAction α w i) q η ↔
      c.IsCharacteristic (sectionAction (((affineRestriction w).mapEndAlgHom F).comp α) i) q η := by
  obtain ⟨e⟩ := nonempty_shift_chartModule_iso w i
  exact CoordinateSystem.isCharacteristic_iff_of_iso (e.app F) fun a => e.hom.naturality (α a)

end Charts

/-- The covectors of the values of equal functors. -/
theorem isCharacteristic_iff_of_functor_eq {𝒞 : Type*} [Category* 𝒞] [Preadditive 𝒞] [Linear k 𝒞]
    {D : Type u} [CommRing D] [Algebra k D] {n : ℕ} {d : CoordinateSystem k D (Fin n)}
    {H H' : 𝒞 ⥤ ModuleCat.{u} (differentialOperators k D)} [H.Additive] [H.Linear k] [H'.Additive]
    [H'.Linear k] (h : H = H') {F : 𝒞} (α : A →ₐ[k] End F) {L : Type*} [CommRing L] [IsDomain L]
    {q : A ⊗[k] D →+* L} {η : Fin n → L} : d.IsCharacteristic ((H.mapEndAlgHom F).comp α) q η ↔
      d.IsCharacteristic ((H'.mapEndAlgHom F).comp α) q η := by
  subst h
  rfl

section Affine

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {D K : CommAlgCat.{u} k} [Algebra.Smooth k D] {n : ℕ} (d : CoordinateSystem k D (Fin n))
  {G : AffineCrystals k D} {δ : A →ₐ[k] End G}

/-- The covectors of a crystal on an affine scheme at the universal point. -/
theorem isCharacteristic_universal_iff {i : ℤ} {L : Type*} [CommRing L] [IsDomain L]
    {q : A ⊗[k] D →+* L} {η : Fin n → L} :
    d.IsCharacteristic (chartAction δ (Frame.schemePoint (𝟙 (testScheme D))) i) q η ↔
      d.IsCharacteristic (sectionAction δ i) q η := by
  let S : AffineCrystals k D ⥤ ModuleCat.{u} (differentialOperators k D) :=
    chartModule (Frame.schemePoint (𝟙 (testScheme D)))
  have h : S = sectionModule k D := (chartModule_schemePoint (𝟙 (testScheme D))).trans
    (congrArg (· ⋙ sectionModule k D) (inverse_schemePoints_map_id _))
  have : S.Additive := inferInstanceAs (chartModule (Frame.schemePoint (𝟙 (testScheme D)))).Additive
  have : S.Linear k :=
    inferInstanceAs ((chartModule (Frame.schemePoint (𝟙 (testScheme D)))).Linear k)
  exact isCharacteristic_iff_of_functor_eq (congrArg (shiftFunctor (AffineCrystals k D) i ⋙ ·) h) δ

/-- **The covectors of a crystal on an affine scheme** in coordinates. -/
theorem isCharacteristic_affine_iff [IsNoetherianRing A] [IsDomain K] (hK : IsField K)
    {χ : A →ₐ[k] K} {x : ((Scheme.schemePoints (.of k)).obj (testScheme D)).obj K}
    (g : ((Scheme.schemePoints (.of k)).obj (testScheme D)).elementsMk D (𝟙 _) ⟶
      ((Scheme.schemePoints (.of k)).obj (testScheme D)).elementsMk K x) {ξ : FunctorCovector x} :
    IsCharacteristic (X := ofFunctor ((Scheme.schemePoints (.of k)).obj (testScheme D)))
        (x := (⟨K, x⟩ : ((Scheme.schemePoints (.of k)).obj (testScheme D)).Elements)) δ χ ξ ↔
      ∃ i : ℤ, d.IsCharacteristic (sectionAction δ i) (productMap χ g.val.hom).toRingHom
        fun l => ξ.toFun g (d.tangentVector g.val.hom l) := by
  have : IsSeparated (testScheme D).hom := inferInstance
  have : IsOpenImmersion (𝟙 (testScheme D) : testScheme D ⟶ testScheme D).left :=
    inferInstanceAs (IsOpenImmersion (𝟙 (testScheme D).left))
  have hD : Algebra.Smooth k ((ofFunctor ((Scheme.schemePoints (.of k)).obj (testScheme D))).p.obj
    (Frame.schemePoint (𝟙 (testScheme D)))) := ‹Algebra.Smooth k D›
  refine (isCharacteristic_iff (X := ofFunctor ((Scheme.schemePoints (.of k)).obj (testScheme D)))
    (x := (⟨K, x⟩ : ((Scheme.schemePoints (.of k)).obj (testScheme D)).Elements)) δ χ
      (fun _ _ _ _ h h' => haveSmoothCoproduct_scheme rfl h h') hK
        (hasInfinitesimalLifting_of_isOpenImmersion (𝟙 (testScheme D))) d g ξ).trans ?_
  exact exists_congr fun i => isCharacteristic_universal_iff d

end Affine

end SatakeTheory.MainEquivalence

end
