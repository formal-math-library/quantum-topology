import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.MapsEquiv
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.AffineAcyclic
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Families

/-!
# The groups on an affine bundle

## Main results

* `WebsterWilliamson.bijective_mapExtAddHom_constantSheaf`: the extensions of a constant sheaf are
  those of its inverse image.
* `WebsterWilliamson.isMapsEquiv_of_isAffineBundle`: the groups on the source are those on the
  target.
-/

universe w w'

open CategoryTheory Abelian

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack StatementNotions.WebsterWilliamson.Edge

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {S T : QuotientStack k} {φ : Map S T} {ι : Type} [Finite ι] (hφ : φ.IsAffineBundle ι)

/-- The extensions of a constant sheaf on the target of an affine bundle are those of its inverse
image. -/
theorem bijective_mapExtAddHom_constantSheaf
    [HasExt.{w} (Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ]))]
    [HasExt.{w'} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
    (X : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (Z : Set (SemiInvariant T)) (b : ℤ)
    (n : ℕ) : Function.Bijective
      ((inverseImage hφ.isSmooth ℤ_[ℓ]).mapExtAddHom X (constantSheaf F ℓ Z b) n) :=
  bijective_mapExtAddHom_of_isPushAcyclic (adjointSectionsAdjunction ℤ_[ℓ] (hφ.adjunction F))
    isSeparating_freeYoneda (hφ.isIso_unit_locallyConstantSheaf F _ _ _)
      (hφ.isPushAcyclic_constantSheaf F _ _) _ _

variable (K : Type) [Field K] [Algebra ℤ_[ℓ] K]

include hφ in
/-- The groups on the source of an affine bundle are those on its target. -/
theorem isMapsEquiv_of_isAffineBundle {κ κ' : Type} (c : κ → SemiInvariant T)
    (d : κ' → SemiInvariant T) :
    IsMapsEquiv ℤ_[ℓ] K (regularFrobenius F ℓ c)
      (constantFunctor F ℓ d 0 ⋙ DerivedCategory.singleFunctor _ 0)
      (regularFrobenius F ℓ fun i ↦ (c i).pullback φ)
      (constantFunctor F ℓ (fun i ↦ (d i).pullback φ) 0 ⋙ DerivedCategory.singleFunctor _ 0) := by
  have := hasExt_of_hasDerivedCategory (Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ]))
  have := hasExt_of_hasDerivedCategory (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
  have h := IsMapsEquiv.of_functor (R := ℤ_[ℓ]) (K := K) (t := regularFrobenius F ℓ c)
    (inverseImage hφ.isSmooth ℤ_[ℓ]) (constantFunctor F ℓ d 0) fun _ _ n ↦
      bijective_mapExtAddHom_constantSheaf hφ _ _ _ n
  exact h.trans (.of_iso (inverseImageIso _ _ hφ.isSmooth c)
    (whiskerRight_inverseImage_comp_inverseImageIso_hom _ _ hφ.isSmooth c)
    (Functor.isoWhiskerRight (inverseImageIso _ _ hφ.isSmooth d) _))

end WebsterWilliamson
