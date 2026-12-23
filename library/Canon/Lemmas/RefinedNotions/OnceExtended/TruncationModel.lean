import Canon.HigherFusion.GappedBoundary.Truncation
import Canon.Lemmas.RefinedNotions.OnceExtended.EmptyBord
import Canon.Lemmas.RefinedNotions.OnceExtended.HomotopyLoops

/-!
# Truncations as restrictions of strict functors

A strict functor on framed bordisms that is a model of a theory restricts to the loops at the empty
manifold, and the restriction is a model of the truncation of the theory.

## Main results

* `RefinedNotions.OnceExtended.exists_isWeakEquivalence_truncation_of`
* `RefinedNotions.OnceExtended.exists_isWeakEquivalence_truncation`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherCat.NUpleSimplicialSpace
open HigherFusion AdditionalLemmas AdditionalLemmas.CircleCore
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace RefinedNotions.OnceExtended

variable {A R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {T : (symmMonoidalFun (PBordFrGamma 3 3) A).Obj} {f : PBordFrGamma 3 3 ⟶ R}

/-- An injectively fibrant target receives the resolution of every functor that maps to it. -/
theorem exists_resolution_extension (hR : IsInjectivelyFibrant (Functor.uncurry.obj R))
    (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K)) (j : A ⟶ R) :
    ∃ r : symmMonoidalFun.resolution A ⟶ R, symmMonoidalFun.resolutionUnit A ≫ r = j := by
  refine exists_extension_gamma hR _ (fun m K => ?_)
    (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app _) j
  have := kA m K
  have (L : SimplexCategoryᵒᵖ) :
      Mono ((((symmMonoidalFun.resolutionUnit A).app m).app K).app L) :=
    (mono_iff_injective _).2 (symmMonoidalFun.resolutionUnit_app_app_app_injective _ m K L)
  exact NatTrans.mono_of_mono_app _

/-- **A truncation is the restriction of a strict functor** `f` in the component of the theory.
Between the target of the theory and that of `f` only the loops at the units have to be equivalent.
-/
theorem exists_isWeakEquivalence_truncation_of
    (hR : IsInjectivelyFibrant (Functor.uncurry.obj R))
    (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)))
    {r : symmMonoidalFun.resolution A ⟶ R}
    (hr : ∀ {e e'} (he : ((r.app (0 : ℕ)).app (op fun _ : Fin 3 => ⦋0⦌)).app (op ⦋0⦌) e = e') (m K),
      IsWeakEquivalence (((loopGammaMap 1 r he).app m).app K))
    (hf : SSet.π₀.mk (X := (symmMonoidalFun (PBordFrGamma 3 3) R).core)
      (symmMonoidalFun.postcompObj (symmMonoidalFun.resolutionUnit A ≫ r) T) =
        SSet.π₀.mk (symmMonoidalFun.ofNatTrans f)) :
    ∃ k : truncationTarget emptyBord T ⟶ loopGamma 1 R (objMap (f.app (0 : ℕ)) emptyBord),
      (∀ m K, IsWeakEquivalence ((k.app m).app K)) ∧
        SSet.π₀.mk ((symmMonoidalFun.postcomp _ k).app (op ⦋0⦌) (truncation emptyBord T)) =
          SSet.π₀.mk (symmMonoidalFun.ofNatTrans (loopGammaMap 1 f rfl)) := by
  have he : ((r.app (0 : ℕ)).app (op fun _ : Fin 3 => ⦋0⦌)).app (op ⦋0⦌)
      (objMap ((symmMonoidalFun.strictify T).app (0 : ℕ)) emptyBord) =
        objMap (f.app (0 : ℕ)) emptyBord := (h₀ _ _).some.instSubsingleton.elim _ _
  refine ⟨loopGammaMap 1 r he, hr he, ?_⟩
  refine Eq.trans ?_ (π₀_mk_loopGammaMap hR h₀ (f := symmMonoidalFun.strictify T ≫ r) he rfl
    (Eq.trans ?_ hf))
  · exact congrArg SSet.π₀.mk ((FurtherTheory.postcompObj_ofNatTrans _ _).trans
      (congrArg _ (loopGammaMap_comp_eq rfl he he).symm))
  · refine (congrArg SSet.π₀.mk (FurtherTheory.postcompObj_ofNatTrans _ r)).symm.trans ?_
    refine (congrArg (SSet.mapπ₀ (symmMonoidalFun.postcomp _ r))
      (FurtherTheory.π₀_mk_postcompObj_resolutionUnit T)).symm.trans ?_
    exact congrArg SSet.π₀.mk (postcomp_postcomp T _ r)

/-- **The truncation of a theory is the restriction of its strict models.** -/
theorem exists_isWeakEquivalence_truncation (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K))
    {j : A ⟶ R} (h : IsStrictModel T j f) :
    ∃ k : truncationTarget emptyBord T ⟶ loopGamma 1 R (objMap (f.app (0 : ℕ)) emptyBord),
      (∀ m K, IsWeakEquivalence ((k.app m).app K)) ∧
        SSet.π₀.mk ((symmMonoidalFun.postcomp _ k).app (op ⦋0⦌) (truncation emptyBord T)) =
          SSet.π₀.mk (symmMonoidalFun.ofNatTrans (loopGammaMap 1 f rfl)) := by
  obtain ⟨r, rfl⟩ := exists_resolution_extension h.fibrant kA j
  refine exists_isWeakEquivalence_truncation_of h.fibrant h.point (fun he m K =>
    isWeakEquivalence_iteratedLoopingMap_app 1 (r.app m) (objMap_app_gammaBase_of_eq r he m)
      (fun _ => inferInstance) (h.kanComplex m) (fun K => ?_) K) h.component
  exact (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A m K).of_comp_left
    (h.weakEquivalence m K)

end RefinedNotions.OnceExtended

end
