import Canon.Lemmas.LanglandsSatake.Convolution.GradedClassesProduct

/-!
# Systems with linear external products

## Main definitions

* `LanglandsSatake.ExternalSystem.IsLinearObj`, `LanglandsSatake.ExternalSystem.IsLinearFlip`: the
  external products of a system are linear in the second and in the first factor
-/

universe t v v' u' u₁

open CategoryTheory

namespace SatakePackage.LanglandsSatake.ExternalSystem

open _root_.LanglandsSatake

variable (k : Type t) [Semiring k] {V : Type u'} [Category.{v'} V] {M : V → Type u₁}
  [∀ Q, Category.{v} (M Q)] [∀ Q, Abelian (M Q)] [∀ Q, Linear k (M Q)] {Φ : PullbackSystem M}
  (E : ExternalSystem Φ)

/-- The external products of a system are linear in the second factor. -/
@[reducible] def IsLinearObj : Prop :=
  ∀ {P Q : V} (A : M P), ((E.ext P Q).obj A).Linear k

/-- The external products of a system are linear in the first factor. -/
@[reducible] def IsLinearFlip : Prop :=
  ∀ {P Q : V} (B : M Q), ((E.ext P Q).flip.obj B).Linear k

end SatakePackage.LanglandsSatake.ExternalSystem
