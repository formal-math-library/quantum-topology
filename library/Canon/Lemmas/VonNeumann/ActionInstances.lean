/-
Actions of an algebra of operators as functions of its elements.
-/
import Canon.Lemmas.VonNeumann.ElementInstances

/-!
# Named structures on actions

The values `X.left x`, `X.right y` and `S.rep x` of a bimodule and of a standard form are values of
`*`-homomorphisms into operators.  Written out, each of them repeats the rings of both sides.  Here
the type of left actions and the type of right actions have names, and so have their structures.
None of them is an instance: a file that speaks of many values makes them local instances, together
with those of `Canon.Lemmas.VonNeumann.ElementInstances`, and its statements stay the same up to
unfolding these names.

## Main definitions

* `VonNeumannAlgebra.LeftAction`, `VonNeumannAlgebra.RightAction`: the two types of actions.
* `VonNeumannAlgebra.leftCoe`, `VonNeumannAlgebra.rightCoe`: actions as functions of elements.
-/

noncomputable section

universe u

namespace VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S : StarSubalgebra ℂ (H →L[ℂ] H))
  (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The left actions of an algebra of operators on a Hilbert space. -/
abbrev LeftAction : Type u := S →⋆ₐ[ℂ] (E →L[ℂ] E)

/-- The right actions of an algebra of operators on a Hilbert space. -/
abbrev RightAction : Type u := S →⋆ₐ[ℂ] (E →L[ℂ] E)ᵐᵒᵖ

attribute [local instance] opSort elementsStar elementsModule elementsAddCommMonoid elementsRing
  elementsSemiring elementsStarRing elementsAlgebra

/-- Left actions are functions of elements. -/
@[reducible] def leftFunLike : FunLike (LeftAction S E) (Elems S) (E →L[ℂ] E) :=
  StarAlgHom.instFunLike

/-- Right actions are functions of elements. -/
@[reducible] def rightFunLike : FunLike (RightAction S E) (Elems S) (E →L[ℂ] E)ᵐᵒᵖ :=
  StarAlgHom.instFunLike

attribute [local instance] leftFunLike rightFunLike

/-- A left action as a function of elements. -/
@[reducible] def leftCoe : CoeFun (LeftAction S E) fun _ => Elems S → (E →L[ℂ] E) :=
  ⟨fun f => DFunLike.coe (F := LeftAction S E) f⟩

/-- A right action as a function of elements. -/
@[reducible] def rightCoe : CoeFun (RightAction S E) fun _ => Elems S → (E →L[ℂ] E)ᵐᵒᵖ :=
  ⟨fun f => DFunLike.coe (F := RightAction S E) f⟩

/-- Left actions are homomorphisms of algebras. -/
theorem leftAlgHomClass : AlgHomClass (LeftAction S E) ℂ (Elems S) (E →L[ℂ] E) :=
  StarAlgHom.instAlgHomClass

/-- Right actions are homomorphisms of algebras. -/
theorem rightAlgHomClass : AlgHomClass (RightAction S E) ℂ (Elems S) (E →L[ℂ] E)ᵐᵒᵖ :=
  StarAlgHom.instAlgHomClass

attribute [local instance] leftAlgHomClass rightAlgHomClass

/-- Left actions are linear. -/
theorem leftLinearMapClass : LinearMapClass (LeftAction S E) ℂ (Elems S) (E →L[ℂ] E) :=
  AlgHomClass.linearMapClass

/-- Right actions are linear. -/
theorem rightLinearMapClass : LinearMapClass (RightAction S E) ℂ (Elems S) (E →L[ℂ] E)ᵐᵒᵖ :=
  AlgHomClass.linearMapClass

/-- Left actions commute with the adjoint. -/
theorem leftStarHomClass : StarHomClass (LeftAction S E) (Elems S) (E →L[ℂ] E) :=
  StarAlgHom.instStarHomClass

/-- Right actions commute with the adjoint. -/
theorem rightStarHomClass : StarHomClass (RightAction S E) (Elems S) (E →L[ℂ] E)ᵐᵒᵖ :=
  StarAlgHom.instStarHomClass

attribute [local instance] leftLinearMapClass rightLinearMapClass leftStarHomClass
  rightStarHomClass

/-- Left actions are additive. -/
theorem leftAddHomClass : AddHomClass (LeftAction S E) (Elems S) (E →L[ℂ] E) := inferInstance

/-- Right actions are additive. -/
theorem rightAddHomClass : AddHomClass (RightAction S E) (Elems S) (E →L[ℂ] E)ᵐᵒᵖ := inferInstance

/-- Left actions are multiplicative. -/
theorem leftMulHomClass : MulHomClass (LeftAction S E) (Elems S) (E →L[ℂ] E) := inferInstance

/-- Right actions are multiplicative. -/
theorem rightMulHomClass : MulHomClass (RightAction S E) (Elems S) (E →L[ℂ] E)ᵐᵒᵖ := inferInstance

/-- Left actions commute with scalars. -/
theorem leftSMulHomClass :
    MulActionSemiHomClass (LeftAction S E) (id : ℂ → ℂ) (Elems S) (E →L[ℂ] E) := inferInstance

/-- Right actions commute with scalars. -/
theorem rightSMulHomClass :
    MulActionSemiHomClass (RightAction S E) (id : ℂ → ℂ) (Elems S) (E →L[ℂ] E)ᵐᵒᵖ := inferInstance

end VonNeumannAlgebra

end
