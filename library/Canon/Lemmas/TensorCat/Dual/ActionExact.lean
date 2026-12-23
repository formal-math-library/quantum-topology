/-
The action of a finite tensor category on a linear abelian category, right exact in each
variable, is exact in the variable of the tensor category.
-/
import Canon.Lemmas.TensorCat.ActionExact
import Canon.TensorCat.TC.Cells

/-!
# Actions of a finite tensor category are exact in the acting variable

Let a finite tensor category `A` act on a linear abelian category `M`, on the left or on the
right, by a functor that is right exact and linear in each variable. Then for every object
`m` of `M` the functor `a ↦ a ⊙ₗ m` (resp. `a ↦ m ⊙ᵣ a`) preserves finite limits.

Only the duals of `A` are used: a morphism `n ⟶ a ⊙ₗ m` is a morphism `aᘁ ⊙ₗ n ⟶ m`, the
dual of a monomorphism of `A` is an epimorphism, and acting with an epimorphism gives an
epimorphism (`TensorCat.mono_actionHomLeft_of_epi_rightAdjointMate`,
`TensorCat.mono_actionHomRight_of_epi`). Nothing is asked of `M` beyond being abelian; in
particular `M` need not be finite or semisimple. This is the second half of Corollary 2.2.14
of Douglas, Schommer-Pries and Snyder, *Dualizable tensor categories*, for an action on any
linear abelian category.

## Main results

* `TensorCat.FinTensorCat.mono_actionHomLeft_of_isRightExactBilinear`,
  `TensorCat.FinTensorCat.mono_actionHomRight_of_isRightExactBilinear`: acting with a
  monomorphism of `A` on an object of `M` gives a monomorphism.
* `TensorCat.FinTensorCat.preservesFiniteLimits_leftAction_flip_obj`,
  `TensorCat.FinTensorCat.preservesFiniteLimits_rightAction_flip_obj`: the action preserves
  finite limits in the variable of `A`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TensorCat

variable {k : Type w} [Field k]

open scoped MonoidalLeftAction MonoidalRightAction

variable (A : FinTensorCat.{w, v, u} k) {M : Type u} [Category.{v} M] [Preadditive M]
  [Linear k M]

/-- Acting on the left with a monomorphism of a finite tensor category `A` on an object of
`M` gives a monomorphism, when the action is right exact in the variable of `A`. -/
theorem FinTensorCat.mono_actionHomLeft_of_isRightExactBilinear
    [MonoidalLeftAction A.carrier M]
    (hM : IsRightExactBilinear k (MonoidalLeftAction.curriedAction A.carrier M))
    {a a' : A.carrier} (f : a ⟶ a') (hf : Mono f) (m : M) : Mono (f ⊵ₗ m) := by
  obtain ⟨h⟩ := A.rigid
  have h1 : ∀ z : A.carrier, Mono (f ▷ z) := fun z => by
    have := (tensorRightAdjunction (ᘁz) z).rightAdjoint_preservesLimits
    have : (tensorRight z).PreservesMonomorphisms :=
      preservesMonomorphisms_of_preservesLimitsOfShape (tensorRight z)
    exact inferInstanceAs (Mono ((tensorRight z).map f))
  have h2 : Epi (fᘁ) := epi_rightAdjointMate f h1
  refine mono_actionHomLeft_of_epi_rightAdjointMate f (fun n => ?_) m
  have := (hM.2 n).2.2
  exact inferInstanceAs
    (Epi (((MonoidalLeftAction.curriedAction A.carrier M).flip.obj n).map (fᘁ)))

/-- The left action of a finite tensor category `A` on a linear abelian category `M`, right
exact and linear in each variable, is exact in the variable of `A`: for every object `m` of
`M` the functor `a ↦ a ⊙ₗ m` preserves finite limits. -/
theorem FinTensorCat.preservesFiniteLimits_leftAction_flip_obj [MonoidalLeftAction A.carrier M]
    (hab : ∃ a : Abelian M, a.toPreadditive = ‹Preadditive M›)
    (hM : IsRightExactBilinear k (MonoidalLeftAction.curriedAction A.carrier M)) (m : M) :
    PreservesFiniteLimits ((MonoidalLeftAction.curriedAction A.carrier M).flip.obj m) := by
  have := (hM.2 m).1
  have := (hM.2 m).2.2
  have : ((MonoidalLeftAction.curriedAction A.carrier M).flip.obj m).PreservesMonomorphisms :=
    ⟨fun f hf => A.mono_actionHomLeft_of_isRightExactBilinear hM f hf m⟩
  exact preservesFiniteLimits_of_preservesMonomorphisms A.isFiniteAbelian.abelian hab _

/-- Acting on the right with a monomorphism of a finite tensor category `A` on an object of
`M` gives a monomorphism, when the action is right exact in the variable of `A`. -/
theorem FinTensorCat.mono_actionHomRight_of_isRightExactBilinear
    [MonoidalRightAction A.carrier M]
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction A.carrier M))
    (m : M) {a a' : A.carrier} (f : a ⟶ a') (hf : Mono f) : Mono (m ⊴ᵣ f) := by
  obtain ⟨h⟩ := A.rigid
  refine mono_actionHomRight_of_epi f (fun z => ?_) (fun n _ _ g hg => ?_) m
  · have := (tensorLeftAdjunction z zᘁ).rightAdjoint_preservesLimits
    have : (tensorLeft z).PreservesMonomorphisms :=
      preservesMonomorphisms_of_preservesLimitsOfShape (tensorLeft z)
    exact inferInstanceAs (Mono ((tensorLeft z).map f))
  · have := (hM.2 n).2.2
    exact inferInstanceAs
      (Epi (((MonoidalRightAction.curriedAction A.carrier M).flip.obj n).map g))

/-- The right action of a finite tensor category `A` on a linear abelian category `M`, right
exact and linear in each variable, is exact in the variable of `A`: for every object `m` of
`M` the functor `a ↦ m ⊙ᵣ a` preserves finite limits. -/
theorem FinTensorCat.preservesFiniteLimits_rightAction_flip_obj
    [MonoidalRightAction A.carrier M]
    (hab : ∃ a : Abelian M, a.toPreadditive = ‹Preadditive M›)
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction A.carrier M)) (m : M) :
    PreservesFiniteLimits ((MonoidalRightAction.curriedAction A.carrier M).flip.obj m) := by
  have := (hM.2 m).1
  have := (hM.2 m).2.2
  have : ((MonoidalRightAction.curriedAction A.carrier M).flip.obj m).PreservesMonomorphisms :=
    ⟨fun f hf => A.mono_actionHomRight_of_isRightExactBilinear hM m f hf⟩
  exact preservesFiniteLimits_of_preservesMonomorphisms A.isFiniteAbelian.abelian hab _

end TensorCat
