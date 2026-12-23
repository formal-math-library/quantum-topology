import Canon.Lemmas.Links3.Proofs.TensorCat.BimoduleRestriction
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Unit.PairBimodule
import Canon.Published3.TensorCat.PairBimodule

/-!
# Module categories over pairs as bimodule categories

A right module category over a product `C × D` is a bimodule category over the two factors, the
first one with its tensor product reversed.  The proofs also restrict the left action along a
monoidal functor `u` to `Cᴹᵒᵖ`.

## Main results

* `Published3.Links.PairBimodule.pairBimodule_agreement`: the bimodule category of the proofs is the
  official one, with the left action restricted along `u`.
-/

open CategoryTheory MonoidalCategory MonoidalOpposite
open BraidedDualizability Functor Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction

namespace Published3.Links.PairBimodule

open BimoduleRestriction

universe v u

variable (C D : Type u) [Category.{v} C] [MonoidalCategory C] [Category.{v} D] [MonoidalCategory D]

/-- The inclusion `c ↦ (c, 𝟙)` of the first factor is the same monoidal functor. -/
theorem inclLeft_monoidal :
    (inferInstance : (Canon.inclLeft C D).Monoidal) = PrTensor.sectLMonoidal C D :=
  Monoidal.toLaxMonoidal_injective _ (LaxMonoidal.ext Canon.incl_ε.1
    (funext₂ fun c c' => (Canon.incl_μ c c' (𝟙_ D) (𝟙_ D)).1))

/-- The inclusion `d ↦ (𝟙, d)` of the second factor is the same monoidal functor. -/
theorem inclRight_monoidal :
    (inferInstance : (Canon.inclRight C D).Monoidal) = PrTensor.sectRMonoidal C D :=
  Monoidal.toLaxMonoidal_injective _ (LaxMonoidal.ext Canon.incl_ε.2
    (funext₂ fun d d' => (Canon.incl_μ (𝟙_ C) (𝟙_ C) d d').2))

variable (M : Type u) [Category.{v} M] [MonoidalRightAction (C × D) M]

/-- The right actions of the second factor are equal. -/
theorem pairRightAction_eq : AdjointOne.pairRightAction (C := C) (D := D) M =
    Published3.TensorCat.pairRightAction C D M := by
  refine Eq.trans ?_ (@restrictRightAction_eq _ _ _ _ _ _ _ _ (Prod.sectR (𝟙_ C) D)
    (PrTensor.sectRMonoidal C D) _).symm
  rw [← inclRight_monoidal]
  rfl

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

variable {C} {G : Type u} [Category.{v} G] [MonoidalCategory G] (u : G ⥤ Cᴹᵒᵖ) [u.Monoidal]

/-- The left action of the proofs is the official one, restricted along `u`. -/
theorem pairLeftAction_eq : AdjointOne.pairLeftAction (D := D) u M =
    letI := Published3.TensorCat.pairLeftAction C D M
    Canon.restrictLeftAction u M := by
  unfold Published3.TensorCat.pairLeftAction
  rw [@restrictRightAction_eq _ _ _ _ _ _ _ _ (Prod.sectL C (𝟙_ D)) (PrTensor.sectLMonoidal C D) _,
    ← inclLeft_monoidal]
  refine leftAction_ext (congrArg₂ (MonoidalLeftActionStruct.mk _ _ _ _)
    (funext fun g => funext fun g' => funext fun m => Iso.ext ?_) (funext fun m => Iso.ext ?_))
  · dsimp only
    rw [comp_δ, MonoidalLeftAction.comp_actionHomLeft, Category.assoc]
    rfl
  · dsimp only
    rw [comp_η, MonoidalLeftAction.comp_actionHomLeft, Category.assoc]
    rfl

variable {D M} {k : Type*} [CommRing k] [Preadditive D] [Linear k D] [Preadditive G] [Linear k G]
  [Preadditive M] [Linear k M]

/-- **The bimodule category of a module category over pairs.** The bimodule category of the proofs
is the official one, with the left action restricted along the monoidal functor `u`: the two actions
agree, and so do the middle isomorphisms. -/
theorem pairBimodule_agreement
    (h : ∀ w : C × D, Canon.IsRightExactLinear k (MonoidalRightAction.actionRight M w))
    (h₁ : ∀ m : M, Canon.IsRightExactLinear k
      (u ⋙ unmopFunctor C ⋙ Canon.inclLeft C D ⋙ MonoidalRightAction.actionLeft (C × D) m))
    (h₂ : ∀ m : M, Canon.IsRightExactLinear k
      (Canon.inclRight C D ⋙ MonoidalRightAction.actionLeft (C × D) m)) :
    (AdjointOne.pairLeftAction (D := D) u M =
      letI := Published3.TensorCat.pairLeftAction C D M
      Canon.restrictLeftAction u M) ∧
    AdjointOne.pairRightAction (C := C) (D := D) M = Published3.TensorCat.pairRightAction C D M ∧
    ∀ g m d,
      (letI := AdjointOne.pairLeftAction (D := D) u M
      letI := AdjointOne.pairRightAction (C := C) (D := D) M
      (AdjointOne.pairBimodule u k h h₁ h₂).middle g m d) =
        (letI := Published3.TensorCat.pairLeftAction C D M
        letI := Published3.TensorCat.pairRightAction C D M
        (Published3.TensorCat.pairBimodule C D M).middleAssocIso (u.obj g) m d) :=
  ⟨pairLeftAction_eq D M u, pairRightAction_eq C D M, fun _ _ _ => Iso.ext rfl⟩

end Published3.Links.PairBimodule
