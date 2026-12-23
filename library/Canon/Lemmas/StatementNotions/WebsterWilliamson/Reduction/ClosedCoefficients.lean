import Canon.Lemmas.StatementNotions.WebsterWilliamson.ClosedSupport
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Families
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Filtration
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenLoci

/-!
# Maps to constant sheaves on closed substacks

## Main results

* `WebsterWilliamson.bijective_regularFunctor_comp`: the maps from the functions on a closed
  substack to a constant sheaf on another one depend only on the intersection.
-/

open CategoryTheory DerivedCategory Limits

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {ι : Type} [DecidableEq ι]
  (c : ι → SemiInvariant S)

/-- The maps from the functions on the common zeros of semi-invariant functions to a constant sheaf
on a closed substack depend only on the intersection of the two substacks. -/
theorem bijective_regularFunctor_comp (J : Finset ι) {N : Type} (f : N → ι) {I : Finset N} {i : N}
    (hi : i ∈ I) (b n : ℤ) : Function.Bijective fun g :
      (singleFunctor _ 0).obj ((regularFunctor F ℓ c).obj (insert (f i) J)) ⟶
        ((singleFunctor _ 0).obj ((constantFunctor F ℓ (fun i ↦ c (f i)) b).obj I))⟦n⟧ ↦
      (singleFunctor _ 0).map ((regularFunctor F ℓ c).map (homOfLE (J.subset_insert (f i)))) ≫
        g := by
  refine bijective_single_comp_of_isZero (A := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
    (extensionByZeroAdjunction F ℤ_[ℓ] (c (f i)).openPart)
    (restrictionAdjunction F ℤ_[ℓ] (c (f i)).openPart) ?_ ?_ n
  swap
  · exact isZero_restriction _ _ _ (Set.mem_image_of_mem (fun i ↦ c (f i)) hi)
  have key {Z Z' : Set (SemiInvariant S)} (h : Z ⟶ Z') (hZ : Z' = insert (c (f i)) Z) :
      IsIso ((cokernel (extensionByZeroAdjunction F ℤ_[ℓ] (c (f i)).openPart).counit).map
        ((locallyConstantFunctor F _ (regularAut ℓ)).map h)) := by
    subst hZ
    exact isIso_cokernel_map _ _ _ _
  exact key ((semiInvariantSets c).map (homOfLE (J.subset_insert (f i))))
    ((congrArg (c '' ·) (J.coe_insert (f i))).trans (Set.image_insert_eq ..))

end WebsterWilliamson
