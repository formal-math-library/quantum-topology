/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ChartModule
import Canon.Lemmas.MainEquivalence.Irregular.EquivariantElements
import Canon.Lemmas.MainEquivalence.Irregular.SubgroupAction

/-!
# Classes of equivariant complexes

A group acts on a smooth affine scheme, and the inverse images of a complex of modules over the
differential operators along the action of a closed subgroup and along the projection are
isomorphic.  Then each cohomology class is killed by the polynomials in the fields of the subgroup
that kill finitely many functions on the group.

## Main results

* `DerivedGeometry.SmoothCrystals.isInverseImage_homology`: cohomology and flat inverse images.
* `RightComodule.IsAlgebraCoaction.exists_finset_smul_eq_zero`
-/

noncomputable section

open scoped TensorProduct
open CategoryTheory DerivedGeometry DerivedGeometry.SmoothCrystals HopfAlgebra
open HopfAlgebra.PointDerivation (leftInvariant toForm)
open SatakeTheory.CoarseFunctor.Joint (derivedPullback isInverseImageAlong_derivedPullback)

universe u

variable {k : Type u} [Field k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- The cohomology of the derived inverse image along a flat map is the inverse image of the
cohomology. -/
theorem DerivedGeometry.SmoothCrystals.isInverseImage_homology {A B : Type u} [CommRing A]
    [Algebra k A] [Algebra.Smooth k A] [CommRing B] [Algebra k B] {f : A →ₐ[k] B}
    (hf : f.toRingHom.Flat) (Q : DerivedCategory (ModuleCat.{u} (differentialOperators k A)))
    (n : ℤ) : IsInverseImage f ((DerivedCategory.homologyFunctor (ModuleCat _) n).obj Q)
      ((DerivedCategory.homologyFunctor (ModuleCat _) n).obj ((derivedPullback f).obj Q)) := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun c ↦ (f.commutes c).symm
  have : Module.Flat A B := hf
  obtain ⟨_, _⟩ := preservesFiniteLimits_colimits_inverseImage (k := k) (R := A) (S := B)
  obtain ⟨d⟩ := SatakeTheory.CoarseFunctor.Joint.IsDerivedInverseImage.nonempty_iso_mapDerivedCategory
    (isInverseImageAlong_derivedPullback f)
  exact ⟨(((inverseImage k A B).mapDerivedHomologyIso n).symm ≪≫
    Functor.isoWhiskerRight d.symm (DerivedCategory.homologyFunctor _ n)).app Q⟩

namespace RightComodule.IsAlgebraCoaction

variable {H R S : Type u} [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [Algebra.Smooth k R] [CommRing S] [HopfAlgebra k S] {P : RightComodule k H R}
  (hP : P.IsAlgebraCoaction)

/-- **Classes of equivariant complexes.**  If a complex is equivariant under a closed subgroup, the
polynomials in the fields of the subgroup that kill finitely many functions on the group kill a
given cohomology class. -/
theorem exists_finset_smul_eq_zero (γ : H →ₐc[k] S) (hγ : Function.Surjective γ)
    {Q : DerivedCategory (ModuleCat.{u} (differentialOperators k R))}
    (hQ : Nonempty ((derivedPullback ((Algebra.TensorProduct.map (AlgHom.id k R)
        (γ : H →ₐ[k] S)).comp hP.algHom)).obj Q ≅
      (derivedPullback (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] S)).obj Q))
    (n : ℤ) (x : (DerivedCategory.homologyFunctor (ModuleCat _) n).obj Q) :
    ∃ s : Finset H, ∀ (Ξ : Type u) (ξ : Ξ → PointDerivation k H)
      (_ : ∀ i a, γ a = 0 → toForm k H (ξ i) a = 0) (p : FreeAlgebra k Ξ),
      (∀ a ∈ s, FreeAlgebra.lift k (fun i ↦ (leftInvariant (ξ i) : H →ₗ[k] H)) p a = 0) →
        FreeAlgebra.lift k (fun i ↦ (hP.field (ξ i)).toOperator) p • x = 0 := by
  classical
  obtain ⟨e⟩ := hQ
  obtain ⟨ρ, hρ⟩ := (hP.corestrict γ).exists_leftInverse_algHom
  have h₀ := isInverseImage_homology (f := (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] S))
    ((RingHom.flat_algebraMap_iff (R := R) (S := R ⊗[k] S)).2 inferInstance) Q n
  obtain ⟨i⟩ := isInverseImage_homology (hP.corestrict γ).flat_algHom Q n
  obtain ⟨s, hs⟩ := exists_finset_forall_lift_smul_eq_zero h₀
    (⟨i ≪≫ (DerivedCategory.homologyFunctor _ n).mapIso e⟩) hρ x
  refine ⟨s.image (Function.surjInv hγ), fun Ξ ξ hξ p hp ↦ ?_⟩
  choose η hη using fun i ↦ PointDerivation.exists_map_eq hγ (hξ i)
  obtain rfl : (fun i ↦ PointDerivation.map γ (η i)) = ξ := funext hη
  refine hs Ξ (fun i ↦ leftInvariant (η i)) _ (fun i r ↦ ?_) p fun a ha ↦ ?_
  · rw [← field_corestrict]
    exact (hP.corestrict γ).onSecondFactor_algHom (η i) r
  · rw [← Function.surjInv_eq hγ a, PointDerivation.lift_leftInvariant_apply_map,
      hp _ (Finset.mem_image_of_mem _ ha), map_zero]

end RightComodule.IsAlgebraCoaction
