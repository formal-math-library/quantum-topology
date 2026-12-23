import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.AffineCohomology

/-!
# Characteristic covectors on smooth affine schemes that map to a prestack

A smooth affine scheme that maps to a prestack in groupoids may be a chart.  Then the characteristic
covectors of a crystal on the prestack are those of the cohomology modules of its inverse image.

## Main definitions and results

* `SatakeTheory.Transforms.Crystals.IsAffineCharacteristic`: covectors on a smooth affine scheme.
* `SatakeTheory.Transforms.Crystals.isCharacteristic_iff_isAffineCharacteristic`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor
  SatakeTheory.CoarseFunctor.Joint TensorProduct
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.Transforms.Crystals

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

section Affine

variable (B : CommAlgCat.{u} k) [Algebra.Smooth k B] (i : ℤ)

/-- The cohomology modules of crystals on a smooth affine scheme. -/
abbrev affineCohomology : Crystals (affinePoints B) ⥤ ModuleCat.{u} (differentialOperators k B) :=
  affineComplex B ⋙ DerivedCategory.homologyFunctor _ i

/-- Crystals on a smooth affine scheme are complexes of modules over the operators. -/
instance isEquivalence_affineComplex : (affineComplex B).IsEquivalence :=
  let E : DerivedCategory (ModuleCat.{u} (differentialOperators k B)) ⥤
      StableHomotopy (isStableCategory_qcoh (affinePoints B).deRham) := crystal k B
  have : E.IsEquivalence := isEquivalence_crystal k B
  inferInstanceAs (toStable (affinePoints B) ⋙ E.inv).IsEquivalence

instance : (affineComplex B).Additive :=
  have := Limits.preservesBinaryBiproducts_of_preservesBinaryProducts (affineComplex B)
  Functor.additive_of_preservesBinaryBiproducts _

variable {B} in
/-- In coordinates cohomology is linear in the crystal. -/
theorem linear_affineCohomology {n : ℕ} (c : CoordinateSystem k B (Fin n)) :
    (affineCohomology B i).Linear k := by
  let E : DerivedCategory (ModuleCat.{u} (differentialOperators k B)) ⥤
      StableHomotopy (isStableCategory_qcoh (affinePoints B).deRham) := crystal k B
  have : E.IsEquivalence := isEquivalence_crystal k B
  have h : (E.inv ⋙ DerivedCategory.homologyFunctor _ i).Linear k :=
    DerivedCategory.linear_inv_comp_homologyFunctor (E := E) (fun f a =>
      (crystal_map_smul k _ c f a).trans
        (congrArg (E.map f ≫ ·) (sectionScalar_eq_smul_id (E.obj _) a))) i
  exact inferInstanceAs
    ((toStable (affinePoints B) ⋙ (E.inv ⋙ DerivedCategory.homologyFunctor _ i)).Linear k)

end Affine

variable {B : CommAlgCat.{u} k} [Algebra.Smooth k B] {n : ℕ} (c : CoordinateSystem k B (Fin n))
  {A : Type u} [CommRing A] [Algebra k A]

/-- The action of an algebra on the cohomology modules of a crystal on a smooth affine scheme. -/
def affineAction {M : Crystals (affinePoints B)} (α : A →ₐ[k] End M) (i : ℤ) :
    A →ₐ[k] End ((affineCohomology B i).obj M) :=
  haveI := linear_affineCohomology i c
  mapAction (affineCohomology B i) α

/-- The characteristic covectors of a crystal on a smooth affine scheme in coordinates. -/
def IsAffineCharacteristic {M : Crystals (affinePoints B)} (α : A →ₐ[k] End M) {K : Type u}
    [CommRing K] [IsDomain K] (q : A ⊗[k] B →+* K) (η : Fin n → K) : Prop :=
  ∃ i, c.IsCharacteristic (affineAction c α i) q η

variable {Y : ClassicalPrestack k} (F : (affinePoints B).toBasedCategory ⥤ᵇ Y.toBasedCategory)

/-- The map of algebras of a morphism from the value of a map at the universal point. -/
abbrev chartHom {y : Y.obj} (g : F.obj (universalPoint B) ⟶ y) : B →ₐ[k] Y.p.obj y :=
  (Y.p.map g).hom.comp (algebraIso F (universalPoint B)).symm.toAlgHom

variable {F c} [IsNoetherianRing A] {M : Crystals Y} {α : A →ₐ[k] End M} {y : Y.obj}
  [IsDomain (Y.p.obj y)] {χ : A →ₐ[k] Y.p.obj y} {ξ : Covector y}

open SmoothCrystals (inverseImage)

variable (F) in
/-- The complexes of a crystal on a chart and on the affine scheme that maps to it. -/
private theorem nonempty_chartComplex_iso {z : Y.obj} [Algebra.Smooth k (Y.p.obj z)]
    (m : z ⟶ F.obj (universalPoint B)) {φ : Y.p.obj z ⟶ B} (hφ : imageMap F m = φ) :
    Nonempty ((toStable Y ⋙ chartComplex z) ⋙ derivedPullback φ.hom ≅
      pull F ⋙ affineComplex B) := by
  obtain ⟨i⟩ := nonempty_pull_iso_pointPrestack F m hφ
  obtain ⟨j⟩ := nonempty_affineComplex_pointPrestack z
  obtain ⟨d⟩ := nonempty_affineComplex_affineMap φ
  exact nonempty_comp_square j (Functor.leftUnitor _).symm d (Functor.rightUnitor _ ≪≫ i)

variable (F) in
/-- The cohomology modules of a crystal on a chart and on the affine scheme that maps to it. -/
private theorem nonempty_chartCohomology_iso {z : Y.obj} [Algebra.Smooth k (Y.p.obj z)]
    (m : z ⟶ F.obj (universalPoint B)) {φ : Y.p.obj z ⟶ B} (hφ : imageMap F m = φ)
    (hs : φ.hom.toRingHom.Smooth) (i : ℤ) :
    letI := φ.hom.toRingHom.toAlgebra
    haveI : IsScalarTower k (Y.p.obj z) B :=
      IsScalarTower.of_algebraMap_eq fun c => (φ.hom.commutes c).symm
    Nonempty ((toStable Y ⋙ chartCohomology z i) ⋙ inverseImage k (Y.p.obj z) B ≅
      pull F ⋙ affineCohomology B i) := by
  let := φ.hom.toRingHom.toAlgebra
  have : IsScalarTower k (Y.p.obj z) B :=
    IsScalarTower.of_algebraMap_eq fun c => (φ.hom.commutes c).symm
  have : Algebra.Smooth (Y.p.obj z) B := hs
  have : Module.Flat (Y.p.obj z) B := inferInstance
  obtain ⟨_, _⟩ := SmoothCrystals.preservesFiniteLimits_colimits_inverseImage (k := k)
    (R := Y.p.obj z) (S := B)
  obtain ⟨e⟩ := nonempty_chartComplex_iso F m hφ
  obtain ⟨d⟩ := IsDerivedInverseImage.nonempty_iso_mapDerivedCategory
    (isInverseImageAlong_derivedPullback φ.hom)
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} (differentialOperators k B)) i
  exact ⟨Functor.isoWhiskerLeft (toStable Y ⋙ chartComplex z)
    (((inverseImage k (Y.p.obj z) B).mapDerivedHomologyIso i).symm ≪≫
      Functor.isoWhiskerRight d.symm H) ≪≫ Functor.isoWhiskerRight e H⟩

/-- **Characteristic covectors on charts** that are given by maps of affine schemes. -/
theorem isCharacteristic_iff_isAffineCharacteristic (hY : Y.HasFibreProducts)
    (hF : Y.HasInfinitesimalLifting (F.obj (universalPoint B))) (hy : IsField (Y.p.obj y))
    {c' : CoordinateSystem k (Y.p.obj (F.obj (universalPoint B))) (Fin n)}
    (hc : ∀ j, algebraIso F (universalPoint B) (c'.coord j) = c.coord j)
    (g : F.obj (universalPoint B) ⟶ y) :
    IsCharacteristic α χ ξ ↔ IsAffineCharacteristic c (mapAction (pull F) α)
      (Algebra.TensorProduct.productMap χ (chartHom F g)).toRingHom (ξ.coordinates c' g) := by
  let z := F.obj (universalPoint B)
  let φ : Y.p.obj z ⟶ B := eqToHom (F.w_obj (universalPoint B))
  have hφ : imageMap F (𝟙 z) = φ := by
    rw [imageMap, CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  let ε : Y.p.obj z ≃ₐ[k] B := algebraIso F (universalPoint B)
  have hz : Algebra.Smooth k (Y.p.obj z) := .of_equiv ε.symm
  let := φ.hom.toRingHom.toAlgebra
  have : IsScalarTower k (Y.p.obj z) B :=
    IsScalarTower.of_algebraMap_eq fun c => (φ.hom.commutes c).symm
  have hs : Algebra.Smooth (Y.p.obj z) B :=
    .of_equiv (AlgEquiv.ofBijective (Algebra.ofId _ _) ε.bijective)
  have hq : (Algebra.TensorProduct.productMap χ (chartHom F g)).comp
      (Algebra.TensorProduct.map (AlgHom.id k A) (IsScalarTower.toAlgHom k (Y.p.obj z) B)) =
        Algebra.TensorProduct.productMap χ (Y.p.map g).hom :=
    Algebra.TensorProduct.ext' fun a r => congrArg (χ a * (Y.p.map g).hom ·)
      (ε.symm_apply_apply r)
  have hsum (η : Fin n → Y.p.obj y) (j : Fin n) :
      ∑ l, (Algebra.TensorProduct.productMap χ (chartHom F g)).toRingHom
        (1 ⊗ₜ c.deriv j (algebraMap (Y.p.obj z) B (c'.coord l))) * η l = η j := by
    have h (l : Fin n) : algebraMap (Y.p.obj z) B (c'.coord l) = c.coord l := hc l
    simp [h, c.deriv_coord]
  refine (Joint.isCharacteristic_iff hY hy hF c' g).trans ((exists_prop_of_true hz).trans
    (exists_congr fun i => ?_))
  obtain ⟨e⟩ := nonempty_chartCohomology_iso F (𝟙 z) hφ hs i
  refine ((c'.isCharacteristic_inverseImage_iff c (chartAction (mapAction (toStable Y) α) c' i)
    (affineAction c (mapAction (pull F) α) i) (e.app M) (fun a => e.hom.naturality (α a))
      _ _).trans ?_).symm
  have h (η : Fin n → Y.p.obj y) := congrArg (fun q =>
    c'.IsCharacteristic (chartAction (mapAction (toStable Y) α) c' i) q η)
      (congrArg AlgHom.toRingHom hq)
  refine ⟨fun ⟨η, hη, h'⟩ => ?_, fun h' => ⟨_, fun j => (hsum _ j).symm, (h _).mpr h'⟩⟩
  obtain rfl : ξ.coordinates c' g = η := funext fun j => (hη j).trans (hsum η j)
  exact (h _).mp h'

end SatakeTheory.Transforms.Crystals

end
