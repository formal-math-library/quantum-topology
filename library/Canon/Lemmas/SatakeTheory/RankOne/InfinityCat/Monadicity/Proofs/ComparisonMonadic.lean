import Canon.Lemmas.InfinityCat.Monadicity.ComparisonEquivalence
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonFree
import Canon.Lemmas.InfinityCat.Monadicity.Proofs.ModuleReflect
import Canon.Lemmas.InfinityCat.Monadicity.Proofs.SplitResolution
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.Monadicity.Proofs.BarTermsClosed
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.Monadicity.UniversalArrowCriterion

/-!
# The monadicity theorem for the comparison functor

If a functor `G` with a left adjoint is conservative and preserves the colimits, which exist, of
the simplicial objects it splits, the comparison functor into the modules over the monad of the
adjunction is an equivalence (Lurie, *Higher algebra*, Theorem 4.7.3.5).

## Main results

* `InfinityCat.Monadicity.exists_freeResolution`: every module is a colimit of a split simplicial
  module whose terms are free.
* `InfinityCat.Adjunction.isEquivalence_comparison`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat

open _root_.InfinityCat

namespace Monadicity

open _root_.InfinityCat.Monadicity

/-- The modules over a monad on a quasicategory form a quasicategory. -/
theorem quasicategory_monadModules {C : SSet.{u}} [Quasicategory C] (T : (monads C) _⦋0⦌) :
    Quasicategory (monadModules C T) := by
  have := innerFibration_evaluationAction (C := C)
  exact quasicategory_leftModulesOver _ T

/-- Every module over a monad is a colimit of a simplicial module that is split after forgetting
and whose terms receive universal arrows and have their objects in every class closed under
equivalences and under the monad that contains the object of the module. -/
theorem exists_freeResolution {C : SSet.{u}} [Quasicategory C] (T : (monads C) _⦋0⦌)
    (m : (monadModules C T) _⦋0⦌) :
    ∃ h : NDelta.{u} 1 ⊗ Δ[1] ⟶ monadModules C T,
      InfinityCat.IsColimitCocone h m ∧ IsGSplit (monadModulesForget C T) (ι₀ ≫ h) ∧
      ∀ k, ∃ (x : C _⦋0⦌) (e : Edge x ((monadModulesForget C T).app _ ((ι₀ ≫ h).app _ k))),
        IsUniversalArrow (monadModulesForget C T) e ∧ ∀ Y : Set (C _⦋0⦌),
          (∀ {a b : C _⦋0⦌} (f : Edge a b), C.IsInvertibleEdge f.edge → (a ∈ Y ↔ b ∈ Y)) →
          (∀ z ∈ Y, (monadEndofunctor C T).app _ z ∈ Y) → (monadModulesForget C T).app _ m ∈ Y →
            (monadModulesForget C T).app _ ((ι₀ ≫ h).app _ k) ∈ Y := by
  obtain ⟨B, l, hl, hB, hcol, hsplit⟩ := exists_splitResolution T m
  refine ⟨lift AugBotDelta.cocone (SSet.const m) ≫ B, hcol, hsplit, fun k => ?_⟩
  obtain ⟨X, rfl⟩ := (nerveEquiv (C := (DeltaN.{u} 1)ᵒᵖ)).symm.surjective k
  let Y := AugBotDelta.ofDelta.obj X.unop
  have hk : (ι₀ ≫ lift AugBotDelta.cocone (SSet.const m) ≫ B).app (op ⦋0⦌) (nerveEquiv.symm X) =
      B.app (op ⦋0⦌) (nerveEquiv.symm (op Y), m) := by
    have h₀ : ι₀ ≫ lift AugBotDelta.cocone (SSet.const m) =
        nerveMap AugBotDelta.ofDelta.{u}.op ≫ lift (𝟙 _) (SSet.const m) := by
      ext d y <;> rfl
    refine (congrArg (fun φ : NDelta.{u} 1 ⟶ monadModules C T =>
      φ.app (op ⦋0⦌) (nerveEquiv.symm X))
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ B) h₀))).trans ?_
    refine congrArg (B.app (op ⦋0⦌)) (Prod.ext (ComposableArrows.ext₀ rfl) ?_)
    exact SSet.const_app_vertex m (show (nerve AugBotDelta.{u}ᵒᵖ) _⦋0⦌ from nerveEquiv.symm (op Y))
  obtain ⟨x, η, η₁, ⟨s⟩, hiso⟩ := exists_free_barTerm T hl hB m Y (Nat.succ_le_succ (Nat.zero_le _))
  rw [hk]
  exact ⟨x, η, isUniversalArrow_monadModulesForget η η₁ s hiso, fun _ hY hT hm =>
    monadModulesForget_barTerm_mem hY hT hl hB m hm _⟩

end Monadicity

namespace Adjunction

open _root_.InfinityCat.Monadicity SatakeTheory.RankOne.InfinityCat.Monadicity

attribute [local instance] Adjunction.quasicategory_obj

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

/-- **Monadicity.**  The comparison functor is an equivalence when `G` is conservative and
preserves the colimits, which exist, of the simplicial objects it splits. -/
theorem isEquivalence_comparison (adj : InfinityCat.Adjunction F G) (hcons : IsConservative G.hom)
    (hsplit : ∀ V : SimplicialObjectIn D.obj, IsGSplit G.hom V → HasPreservedRealization G.hom V) :
    IsEquivalence adj.comparison := by
  have := quasicategory_monadModules adj.monad
  have hU := adj.comparison_forget
  refine isEquivalence_of_universalArrows_of_splitResolutions adj.comparison
    (monadModulesForget C.obj adj.monad) (hU.symm ▸ hcons) (hU.symm ▸ hsplit) (fun x => ?_)
    isColimitCocone_of_comp_monadModulesForget (fun m => ?_)
  rotate_left
  · obtain ⟨h, hh, hs, hx⟩ := exists_freeResolution adj.monad m
    exact ⟨h, hh, hs, fun k => (hx k).imp fun _ ⟨e, he, _⟩ => ⟨e, he⟩⟩
  obtain ⟨e, η, η₁, he, hη, ⟨s⟩, hiso⟩ := adj.exists_free_comparison x
  refine ⟨F.hom.app _ x, η, ?_, isUniversalArrow_monadModulesForget η η₁ s hiso⟩
  have key : ∀ (H : D.obj ⟶ C.obj) (_ : H = G.hom) (e' : Edge x (H.app _ (F.hom.app _ x))),
      e'.edge = e.edge → IsUniversalArrow H e' := by
    rintro H rfl e' h
    rwa [Edge.ext h]
  exact key _ hU η hη

end Adjunction

end SatakeTheory.RankOne.InfinityCat
