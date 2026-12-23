import Canon.Lemmas.Supergeometry.Line.BordismOver
import Canon.Supergeometry.EuclideanLine.Twist

/-!
# The algebras of a twist

Gluing identity bordisms makes the family of the identity bordism of an object an associative
algebra with an even unit.

## Main results

* `Supermanifold.LineTwist.mul_assoc_refl`: the multiplication is associative.
* `Supermanifold.LineTwist.parity_one`: the unit is even.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open LineBordism.Over

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type u}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]
  {S : Supermanifold.{u}}

theorem LineBordism.outgoing_refl_comp (Y : LineObject S) :
    Y.refl.outgoing.comp (.ofSubset (core_refl Y).subset) = .id _ :=
  Germ.ofSubset_comp_ofSubset _ (core_refl Y).superset

/-- The two ways to glue an identity bordism from two copies of itself agree. -/
theorem LineBordism.Over.reflLeft_refl (A : LineObject.Over I X S) :
    Gluing.reflLeft (refl A) = Gluing.reflRight (refl A) :=
  Gluing.eq_reflRight (LineBordism.outgoing_refl_comp A.1)

namespace LineTwist

variable (T : LineTwist I X) (A : LineObject.Over I X S)

/-- The units of the algebras are even. -/
theorem parity_one : (T.obj (refl A)).parity ⊤ (T.one A) = T.one A :=
  (T.map_flip (refl A).flip rfl ⊤ _).symm.trans (T.map_one _)

theorem one_mul_refl (x : (T.obj (refl A)).sections ⊤) :
    (T.glue (.reflRight (refl A))).app ⊤ (T.one A) x = x :=
  (congrArg (fun e => (T.glue (.reflRight (refl A))).app ⊤ e x)
    ((T.obj (refl A)).restrict_refl ⊤ _).symm).trans (T.one_glue (.reflRight (refl A)) rfl ⊤ x)

theorem mul_one_refl (x : (T.obj (refl A)).sections ⊤) :
    (T.glue (.reflRight (refl A))).app ⊤ x (T.one A) = x :=
  reflLeft_refl A ▸ (congrArg ((T.glue (.reflLeft (refl A))).app ⊤ x)
    ((T.obj (refl A)).restrict_refl ⊤ _).symm).trans (T.glue_one (.reflLeft (refl A)) rfl ⊤ x)

theorem mul_assoc_refl (x y z : (T.obj (refl A)).sections ⊤) :
    (T.glue (.reflRight (refl A))).app ⊤ ((T.glue (.reflRight (refl A))).app ⊤ x y) z =
      (T.glue (.reflRight (refl A))).app ⊤ x ((T.glue (.reflRight (refl A))).app ⊤ y z) := by
  refine (T.glue_assoc (.reflRight (refl A)) (.reflRight (refl A)) (.reflRight (refl A))
    (.reflRight (refl A)) (Germ.id_comp _) ((Germ.id_comp _).trans (Germ.comp_id _).symm) ?_ ⊤ z y
      x).symm
  exact (Germ.comp_id _).symm.trans (congrArg (Germ.comp _)
    (LineBordism.outgoing_refl_comp A.1).symm)

end LineTwist

end Supermanifold

end
