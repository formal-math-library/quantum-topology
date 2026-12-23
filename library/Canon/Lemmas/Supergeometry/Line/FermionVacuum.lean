import Canon.Lemmas.Supergeometry.Line.FockModule
import Canon.Lemmas.Supergeometry.Line.TwistAlgebra
import Canon.Supergeometry.EuclideanLine.Twist.Fermionic

/-!
# Values of the fermionic twist

## Main results

* `Supermanifold.Fermion.spinor_mul_spinor`: the squares of spinors in the algebra of an object.
* `Supermanifold.Fermion.glue_spinor_vacuum`: vacua commute with the boundary values of harmonic
  spinors.
* `Supermanifold.Fermion.vacuum_refl`: the vacuum of an identity bordism is the unit.
-/

open TopologicalSpace Set Module
open scoped Manifold

noncomputable section

universe u

namespace Supermanifold.Fermion

open LineBordism.Over

variable {S : Supermanifold.{u}} {T : LineTwist 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1}} (F : Fermion T)
  (hS : S.IsPoint)

/-- The vacuum of a bordism without closed components commutes with the boundary values of harmonic
spinors. -/
theorem glue_spinor_vacuum {A₀ A₁ : LineObject.OverPoint S} (B : LineBordism.Over A₀ A₁)
    (h : Module.rank ℝ B.closedSpinors = (0 : ℕ)) (d) {a₁ a₀} (ha : B.IsBoundaryValue a₁ a₀) :
    (T.glue (.reflRight B)).app ⊤ (F.spinor hS A₁ a₁) (F.vacuum hS B 0 h d) =
      (T.glue (.reflLeft B)).app ⊤ (F.vacuum hS B 0 h d) (F.spinor hS A₀ a₀) :=
  ((F.isFockModule hS (.reflRight _) (.reflRight _) (.reflRight B) (.reflLeft B) rfl rfl rfl rfl 0
    h).2.2.2.2.1 d a₁ a₀ ha).trans (one_smul ℤ _)

variable (A : LineObject.OverPoint S)

/-- In the algebra of an object the square of a spinor is its value in the form of the object. -/
theorem spinor_mul_spinor {Q : QuadraticForm ℝ A.1.Spinor} (hQ : A.1.IsGreenForm Q)
    (a : A.1.Spinor) : (T.glue (.reflRight (refl A))).app ⊤ (F.spinor hS A a) (F.spinor hS A a) =
      Q a • T.one A :=
  (F.isCliffordAlgebra hS (.reflRight (refl A)) rfl).mul_self hQ a

/-- The vacuum of an identity bordism is the unit. -/
theorem vacuum_refl (h : Module.rank ℝ (refl A).closedSpinors = (0 : ℕ)) :
    F.vacuum hS (refl A) 0 h (.constOfIsEmpty ℝ _ _ 1) = T.one A := by
  set v := F.vacuum hS (refl A) 0 h (.constOfIsEmpty ℝ _ _ 1)
  have hv : (T.glue (.reflRight (refl A))).app ⊤ v v = v :=
    F.glue_vacuum hS (.reflRight (refl A)) (.reflRight _) (.reflRight _) rfl rfl 0 h h h ![] _
      fun _ _ _ _ _ => Matrix.det_isEmpty.symm
  have hF := F.isFockModule hS (.reflRight _) (.reflRight _) (.reflRight (refl A))
    (.reflLeft (refl A)) rfl rfl rfl rfl 0 h
  obtain ⟨L, ⟨hL, -, hLv⟩, -⟩ := hF.2.2.2.2.2 _ _ hF.2.2.2.1 (LineBordism.multiples _ (T.one A))
    fun d a₁ a₀ e => by
      obtain rfl := (LineBordism.isBoundaryValue_refl_iff hS).1 e
      rw [reflLeft_refl, pow_zero, one_smul]
      exact (map_smul _ _ _).trans ((congrArg _ ((T.mul_one_refl A _).trans
        (T.one_mul_refl A _).symm)).trans (LinearMap.map_smul₂ _ _ _ _).symm)
  have hLv' : L v = T.one A := (hLv _).trans (one_smul ℝ _)
  have := hL v v
  rw [hv, hLv', T.mul_one_refl] at this
  exact this.symm

end Supermanifold.Fermion

end
