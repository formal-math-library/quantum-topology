import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Functors of two variables that balance scalars

A functor of two variables between linear categories balances scalars if a scalar may be moved from
one variable to the other.  Tensor products of two linear functors do so.  If a tensor product with
a linear functor balances scalars and this functor takes a value isomorphic to the unit, then the
other functor is linear.

## Main definitions and results

* `CategoryTheory.Functor.BalancesScalars`
* `CategoryTheory.Functor.balancesScalars_tensor`
* `CategoryTheory.Functor.BalancesScalars.map_smul_id`
-/

namespace CategoryTheory

open MonoidalCategory

variable (R : Type*) [Semiring R] {A B C D : Type*} [Category* A] [Category* B] [Category* C]
  [Category* D] [Preadditive A] [Preadditive C] [CategoryTheory.Linear R A]
  [CategoryTheory.Linear R C]

/-- A functor of two variables **balances scalars** if they may be moved from one variable to the
other. -/
def Functor.BalancesScalars (G : A ⥤ C ⥤ B) : Prop :=
  ∀ (r : R) (X : A) (Y : C), (G.map (r • 𝟙 X)).app Y = (G.obj X).map (r • 𝟙 Y)

variable {R}

namespace Functor.BalancesScalars

variable {G G' : A ⥤ C ⥤ B}

theorem comp (h : G.BalancesScalars R) (F : B ⥤ D) :
    (G ⋙ (whiskeringRight _ _ _).obj F).BalancesScalars R :=
  fun r X Y => congrArg F.map (h r X Y)

theorem of_comp {F : B ⥤ D} [F.Faithful]
    (h : (G ⋙ (whiskeringRight _ _ _).obj F).BalancesScalars R) : G.BalancesScalars R :=
  fun r X Y => F.map_injective (h r X Y)

theorem of_iso (h : G.BalancesScalars R) (i : G ≅ G') : G'.BalancesScalars R := fun r X Y => by
  have h₁ := congrArg (fun f => f.app Y) (i.hom.naturality (r • 𝟙 X))
  have h₂ := (i.hom.app X).naturality (r • 𝟙 Y)
  rw [NatTrans.comp_app, NatTrans.comp_app] at h₁
  rw [← cancel_epi ((i.hom.app X).app Y), ← h₁, h r X Y, h₂]

end Functor.BalancesScalars

variable [Preadditive D] [CategoryTheory.Linear R D] [MonoidalCategory D] [MonoidalPreadditive D]
  [MonoidalLinear R D] {P : A ⥤ D} {Q : C ⥤ D} [P.Linear R]

/-- **Tensor products of linear functors** balance scalars. -/
theorem Functor.balancesScalars_tensor [Q.Linear R] :
    (curry.obj (P.prod Q ⋙ tensor D)).BalancesScalars R := fun r X Y => by
  simp [Functor.map_smul, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul]

/-- If the tensor product with a linear functor balances scalars, the other functor is linear. -/
theorem Functor.BalancesScalars.map_smul_id
    (h : (curry.obj (P.prod Q ⋙ tensor D)).BalancesScalars R) {X : A} (i : P.obj X ≅ 𝟙_ D) (r : R)
    (Y : C) : Q.map (r • 𝟙 Y) = r • 𝟙 (Q.obj Y) := by
  have h₁ : P.obj X ◁ Q.map (r • 𝟙 Y) = P.obj X ◁ (r • 𝟙 (Q.obj Y)) := by
    simpa [Functor.map_smul, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul]
      using (h r X Y).symm
  have h₂ := congrArg (i.inv ▷ Q.obj Y ≫ ·) h₁
  rwa [← whisker_exchange, ← whisker_exchange, cancel_mono, id_whiskerLeft, id_whiskerLeft,
    cancel_epi, cancel_mono] at h₂

end CategoryTheory
