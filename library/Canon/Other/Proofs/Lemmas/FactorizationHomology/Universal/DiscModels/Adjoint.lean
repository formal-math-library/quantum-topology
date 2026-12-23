import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.ContinuousFunctors
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.GeneratedSubobject
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Limits
import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems

/-!
# Free models

The underlying object of a model has a left adjoint: the limits of models are those of the
underlying objects, and the stable subobjects through the maps from an object form a small family
of models.

## Main results

* `Canon.ModuleCocone.Models.solutionSetCondition_forget`: the solution set;
* `Canon.ModuleCocone.Models.forget_isRightAdjoint`: the left adjoint exists.
-/

open CategoryTheory Limits MonoidalCategory Opposite

noncomputable section

namespace Canon.ModuleCocone

universe w v u

attribute [local instance] ModuleActions.linearOpposite

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [BraidedCategory A]
  [BalancedBraided A] [IsLocallyFinitelyPresentable.{v} A] [IsLocallyPresentable.{v} A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]
  {M : Type} [TopologicalSpace M] {o : SurfaceOrientation M}
  (e₁ : DiscEmbeddings o 1) [∀ r, PathConnectedSpace (DiscEmbeddings o r)]
  (hunit : IsFinitelyPresentable.{v} (𝟙_ A))
  (hcompact : ∀ X Y : A, IsFinitelyPresentable.{v} X → IsFinitelyPresentable.{v} Y →
    IsFinitelyPresentable.{v} (X ⊗ Y))

include hunit hcompact

/-- The models through which the maps from an object into models factor form a small family. -/
theorem Models.solutionSetCondition_forget :
    SolutionSetCondition.{v} (Models.forget (k := k) (A := A) e₁) := fun a => by
  obtain ⟨S, obj, hS⟩ := DiscTuple.exists_family_restricts (k := k) hunit hcompact
    (fun i : ULift.{v} (Operator o × Bool) => i.down.1.arity) a
  have (s : S) (i : Operator o) : Small.{v}
      ((DiscTuple.tensorYoneda k A i.arity).obj (op (obj s)) ≅
        (DiscTuple.tensorYoneda k A i.arity).obj (op (obj s))) :=
    haveI := DiscTuple.small_tensorYoneda_hom (k := k) (r := i.arity) (op (obj s)) (op (obj s))
    small_of_injective (f := Iso.hom) fun _ _ h => Iso.ext h
  let ops := fun (s : S) (θ : ∀ i : Operator o, Shrink.{v}
      ((DiscTuple.tensorYoneda k A i.arity).obj (op (obj s)) ≅
        (DiscTuple.tensorYoneda k A i.arity).obj (op (obj s)))) =>
    (⟨obj s, fun i => (equivShrink _).symm (θ i)⟩ : OperatorObject k A o)
  refine ⟨Σ s : S, (a ⟶ obj s) × { θ // (toOperatorObject k A e₁).essImage (ops s θ) },
    fun b => ⟨ops b.1 b.2.2.1, b.2.2.2⟩, fun b => b.2.1, fun X f => ?_⟩
  obtain ⟨s, m, f', hm, hf, hr⟩ :=
    hS (fun i => bif i.down.2 then (X.obj.operation i.down.1).hom
      else (X.obj.operation i.down.1).inv) f
  choose θ hθ using fun i : Operator o =>
    DiscTuple.exists_iso_restrict m (X.obj.operation i) (hr ⟨i, true⟩) (hr ⟨i, false⟩)
  let g : ops s (fun i => equivShrink _ (θ i)) ⟶ X.obj := ⟨m, fun i => by
    show _ ≫ ((equivShrink.{v} _).symm (equivShrink _ (θ i))).hom = _
    rw [Equiv.symm_apply_apply]
    exact (hθ i).symm⟩
  have : Mono g.1 := hm
  exact ⟨⟨s, f', _, mem_essImage_of_mono X.property g⟩, ObjectProperty.homMk g, hf⟩

/-- The underlying object of a model has a left adjoint. -/
theorem Models.forget_isRightAdjoint :
    (Models.forget (k := k) (A := A) e₁).IsRightAdjoint := by
  have : HasLimits A := hasLimitsOfSize_of_isLocallyPresentable A
  let _ : CreatesLimitsOfSize.{v, v} (Models.forget (k := k) (A := A) e₁) :=
    { CreatesLimitsOfShape := { CreatesLimit := fun {K} => Models.createsLimit K } }
  have := hasLimits_of_hasLimits_createsLimits (Models.forget (k := k) (A := A) e₁)
  exact isRightAdjoint_of_preservesLimits_of_solutionSetCondition _
    (Models.solutionSetCondition_forget e₁ hunit hcompact)

end Canon.ModuleCocone

end
