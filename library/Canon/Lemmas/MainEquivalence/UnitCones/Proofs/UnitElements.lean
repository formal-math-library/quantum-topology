import Canon.Lemmas.MainEquivalence.Crystals.Proofs.BasePoint
import Canon.Lemmas.MainEquivalence.UnitCones.Proofs.ElementsCone
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.CoordinateCofibres

/-!
# The cone of the unit along the units of functions

The direct image of the structure sheaf of the multiplicative group is the sum of the field and of
a desuspension of it, and the unit is the inclusion of the first summand.  By base change the same
holds for the units of the functions on any prestack in groupoids.

## Main definitions and results

* `SatakeTheory.MainEquivalence.unitPairs`: the units of algebras, with their inverses.
* `SatakeTheory.MainEquivalence.hasSmoothElements_algSpec`: the points of smooth affine schemes.
* `SatakeTheory.MainEquivalence.isUnitCone_units`: the cone of the unit.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry.ClassicalPrestack InfinityCat Limits Pretriangulated
open scoped TensorProduct
open AlgebraicGeometry (algSpec Scheme.schemePoints)
open DerivedGeometry hiding unitObject
open DerivedGeometry.Prestack (isStableCategory_qcoh point
  preservesSmallColimits_underlyingPullback_field toPoint)
open LanglandsSpectral LanglandsSpectral.RankOne LanglandsStatement LanglandsStatement.RankOne
open SatakeTheory.CoarseFunctor (distinguished_of_summand hoPull hoPull_obj_unitObject unitObject)

namespace SatakeTheory.MainEquivalence

/-- If the unit of an adjunction is the inclusion of a summand, its cone is the complement. -/
theorem isUnitCone_of_splitting {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {H : C ⥤ D} {R : D ⥤ C} (adj : H ⊣ R) {E K : C}
    (h : ∃ (p : R.obj (H.obj E) ⟶ E) (s : R.obj (H.obj E) ⟶ K) (j : K ⟶ R.obj (H.obj E)),
      adj.unit.app E ≫ p = 𝟙 E ∧ j ≫ s = 𝟙 K ∧
        (p ≫ adj.unit.app E : _ ⟶ R.obj (H.obj E)) + s ≫ j = 𝟙 _) : IsUnitCone H E K := by
  obtain ⟨p, s, j, h₁, h₂, h₃⟩ := h
  have h₄ : adj.unit.app E ≫ s = 0 := by
    have h := adj.unit.app E ≫= h₃ =≫ s
    simpa [reassoc_of% h₁, h₂] using h
  exact ⟨_, adj.counit.app _, adj.unit.app E, s, 0, fun N => (adj.homEquiv N _).symm.bijective,
    adj.left_triangle_components E, distinguished_of_summand h₁ h₂ h₄ h₃⟩

section Points

variable {k : Type u} [CommRing k]

/-- **The points of a smooth affine scheme** are represented by smooth algebras. -/
theorem hasSmoothElements_algSpec (A : CommAlgCat.{u} k) [Algebra.Smooth k A] :
    HasSmoothElements (X := ClassicalPrestack.base k)
      ((Scheme.schemePoints (CommRingCat.of k)).obj ((algSpec (CommRingCat.of k)).obj (.op A))) :=
  fun (R : CommAlgCat.{u} k) => by
  have hR : (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] A).toRingHom.Smooth :=
    RingHom.smooth_algebraMap.2 inferInstance
  refine ⟨CommAlgCat.of k (R ⊗[k] A), CommAlgCat.ofHom Algebra.TensorProduct.includeLeft,
    (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom Algebra.TensorProduct.includeRight).op,
    hR, fun {S : CommAlgCat.{u} k} (f : R ⟶ S) x => ?_⟩
  obtain ⟨φ, rfl⟩ := (algSpec.fullyFaithful (R := CommRingCat.of k)).map_surjective x
  have key (g : CommAlgCat.of k (R ⊗[k] A) ⟶ S) :
      (algSpec (CommRingCat.of k)).map g.op ≫ (algSpec (CommRingCat.of k)).map
        (CommAlgCat.ofHom (Algebra.TensorProduct.includeRight : A →ₐ[k] R ⊗[k] A)).op =
          (algSpec (CommRingCat.of k)).map φ ↔
        g.hom.comp Algebra.TensorProduct.includeRight = φ.unop.hom := by
    rw [← Functor.map_comp]
    exact ⟨fun h => congrArg (fun t => t.unop.hom) (algSpec.fullyFaithful.map_injective h),
      fun h => congrArg _ (Quiver.Hom.unop_inj (CommAlgCat.hom_ext h))⟩
  have h₁ := Algebra.TensorProduct.productMap_left f.hom φ.unop.hom
  have h₂ := Algebra.TensorProduct.productMap_right f.hom φ.unop.hom
  exact ⟨CommAlgCat.ofHom (Algebra.TensorProduct.productMap f.hom φ.unop.hom),
    ⟨CommAlgCat.hom_ext h₁, (key _).2 h₂⟩, fun g hg => CommAlgCat.hom_ext
      (Algebra.TensorProduct.ext ((congrArg CommAlgCat.Hom.hom hg.1).trans h₁.symm)
        (((key g).1 hg.2).trans h₂.symm))⟩

variable (k) in
/-- The units of algebras, with their inverses. -/
def unitPairs : CommAlgCat.{u} k ⥤ Type u where
  obj R := { p : R × R // p.1 * p.2 = 1 }
  map φ := TypeCat.ofHom fun p => ⟨(φ.hom p.1.1, φ.hom p.1.2),
    (map_mul _ _ _).symm.trans ((congrArg _ p.2).trans (map_one _))⟩

/-- Units with their inverses are units. -/
def unitPairsEquiv (R : Type*) [CommRing R] : { p : R × R // p.1 * p.2 = 1 } ≃ Rˣ where
  toFun p := ⟨p.1.1, p.1.2, p.2, (mul_comm _ _).trans p.2⟩
  invFun u := ⟨(u, ↑u⁻¹), u.mul_inv⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (k) in
/-- The units are the points of the multiplicative group. -/
def unitPairsIso :
    unitPairs k ≅ (Scheme.schemePoints (CommRingCat.of k)).obj (gmSpec (CommRingCat.of k)) :=
  let e (R : CommAlgCat.{u} k) := gmPointsEquiv (k := CommRingCat.of k) R
  NatIso.ofComponents (fun R => ((unitPairsEquiv R).trans (e R).symm).toIso)
    fun {R S} φ => ConcreteCategory.hom_ext _ _ fun p => (e S).symm_apply_eq.2 (Eq.trans
      (Units.ext rfl) ((gmPointsEquiv_map φ _).trans
        (congrArg (Units.map _) ((e R).apply_symm_apply (unitPairsEquiv R p)))).symm)

end Points

variable {k : Type u} [Field k] [CharZero k]

section Gm

attribute [local instance] quasicategory_underlyingSSet_qcohMonoidal preadditive_hoQCoh
  hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh pretriangulated_hoQCoh

variable (k) in
/-- **The cone of the unit of the multiplicative group** over the field. -/
theorem isUnitCone_gm : IsUnitCone (hoPull (toPoint (schemeDeRham (gmSpec (CommRingCat.of k)))))
    (unitObject (point k)) ((unitObject (point k))⟦(-1 : ℤ)⟧) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨Gq, ⟨adjq⟩, -⟩ := exists_pushforward_deRhamGm k hq
  obtain ⟨adjq'⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).1 ⟨adjq⟩
  let adj := TwoCells.homotopyAdjunction adjq'
  exact isUnitCone_of_splitting (C := StableHomotopy (isStableCategory_qcoh (point k)))
    (D := StableHomotopy (isStableCategory_qcoh (schemeDeRham (gmSpec (CommRingCat.of k)))))
    (H := hoPull (toPoint (schemeDeRham (gmSpec (CommRingCat.of k))))) (R := HoCat.functor Gq) adj
    (exists_splitting_unit_deRhamGm k hq (suspensionHoQCoh hq (point k)) (fun _ => Iff.rfl) rfl adj)

end Gm

/-- **The cone of the unit along the units** of the functions on a prestack in groupoids. -/
theorem isUnitCone_units (X : ClassicalPrestack k) :
    IsUnitCone (pullbackCrystals (elementsProj X (X.p ⋙ unitPairs k))) (unitObject X.deRham)
      ((unitObject X.deRham)⟦(-1 : ℤ)⟧) := by
  have : Algebra.Smooth k (LaurentPolynomial k) := CoordinateSystem.smooth_laurent k
  let B := ClassicalPrestack.base k
  have hT {Y Z : Prestack k} (f : Y ⟶ Z) :
      ∃ _ : (hoPull f).CommShift ℤ, (hoPull f).IsTriangulated :=
    FurtherTheory.StableHomotopy.exists_isTriangulated_map.{u, u + 1}
      (preservesSmallColimits_underlyingPullback_field _)
  have hs {Y Z : Prestack k} (f : Y ⟶ Z) (n : ℤ) :
      Nonempty ((hoPull f).obj ((unitObject Z)⟦n⟧) ≅ (unitObject Y)⟦n⟧) := by
    obtain ⟨_, -⟩ := hT f
    exact ⟨((hoPull f).commShiftIso n).app _ ≪≫
      (shiftFunctor _ n).mapIso (eqToIso (hoPull_obj_unitObject f))⟩
  obtain ⟨s⟩ := LanglandsTheory.nonempty_pointToBase k
  obtain ⟨_, _⟩ := hT s
  obtain ⟨i⟩ := hs s (-1)
  obtain ⟨j⟩ := hs (deRhamMap X.toFinal) (-1)
  have := isEquivalence_hoPull_basePoint s
  let E := unitObject B.deRham
  have h₁ : IsUnitCone (hoPull (toPoint (schemeDeRham (gmSpec (CommRingCat.of k)))))
      ((hoPull s).obj E) ((hoPull s).obj (E⟦(-1 : ℤ)⟧)) := by
    rw [hoPull_obj_unitObject s]
    exact (isUnitCone_gm k).of_iso i.symm
  have h₂ := (h₁.push (P := hoPull s) (R := (hoPull s).inv)
    (hoPull s).asEquivalence.toAdjunction).of_iso ((hoPull s).asEquivalence.unitIso.app _).symm
  have h₃ : hoPull s ⋙ hoPull (toPoint (schemeDeRham (gmSpec (CommRingCat.of k)))) =
    pullbackCrystals (elementsProj B _) := hoPull_basePoint_comp s (elementsProj B _)
  rw [h₃] at h₂
  exact (h₂.elementsTransport (hasSmoothElements_algSpec _) X.toFinal
    (Functor.isoWhiskerLeft X.p (unitPairsIso k))).of_iso j

end SatakeTheory.MainEquivalence

end
