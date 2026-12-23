/-
The framing of the flow category of a diagram that comes from the cube flow category.
-/
import Canon.Lemmas.StatementNotions.FlowCategory.Composites
import Canon.Lemmas.StatementNotions.FlowCategory.Laws
import Canon.Lemmas.StatementNotions.FlowRealization.Framing
import Canon.StatementNotions.FlowFraming

/-!
# The framing that comes from the cube flow category

A framing of the cube flow category gives one of the flow category of every diagram on the cube, by
the projection to the cube flow category.

## Main definitions

* `StatementNotions.FlowFraming.pullback`: this framing.
-/

universe v u

open CategoryTheory Bicategory

namespace StatementNotions

variable {n N b : ℕ} {d : Fin N → ℕ}

/-- The projection to the cube flow category is continuous. -/
theorem FlowCategory.continuous_toCube {F : StrictlyUnitaryLaxFunctor
    (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u}} (x y : FlowCategory F) :
    Continuous fun f : x ⟶ y => (toCube F).map f := by
  have : DiscreteTopology (x.Sheet y) := ⟨rfl⟩
  exact (continuous_of_discreteTopology (f := fun s : x.Sheet y =>
    (pointSheet s.1 : ((toCube F).obj x).Sheet ((toCube F).obj y)))).comp continuous_fst
      |>.prodMk continuous_snd

/-- Two framings with the same points and vectors are equal. -/
theorem FlowFraming.eq_of_forall {C : Type u} [Category.{v} C] [∀ x y : C, TopologicalSpace (x ⟶ y)]
    {g : C → ℕ} {I J : FlowFraming C g d}
    (h : ∀ ⦃x y : C⦄ (f : x ⟶ y), I.immersion f = J.immersion f)
    (h' : ∀ ⦃x y : C⦄ (f : x ⟶ y), I.frame f = J.frame f) : I = J := by
  cases I
  cases J
  obtain rfl := funext fun x => funext fun y => funext fun f => h (x := x) (y := y) f
  obtain rfl := funext fun x => funext fun y => funext fun f => h' (x := x) (y := y) f
  rfl

/-- The composite of a framing of the cube flow category with the projection. -/
noncomputable def FlowFraming.pullback (F : StrictlyUnitaryLaxFunctor
    (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u})
    (J : FlowFraming (CubeFlowCategory n) (FlowCategory.level b) d) :
    FlowFraming (FlowCategory F) (FlowCategory.level b) d where
  immersion _ _ f := J.immersion ((FlowCategory.toCube F).map f)
  frame _ _ f := J.frame ((FlowCategory.toCube F).map f)
  continuous_immersion x y := (J.continuous_immersion _ _).comp (FlowCategory.continuous_toCube x y)
  continuous_frame x y k := (J.continuous_frame _ _ k).comp (FlowCategory.continuous_toCube x y)
  isBetween_immersion _ _ f := J.isBetween_immersion ((FlowCategory.toCube F).map f)
  isBetween_frame _ _ f := J.isBetween_frame ((FlowCategory.toCube F).map f)
  immersion_comp _ _ _ f h := by
    rw [Functor.map_comp, J.immersion_comp]
  frame_comp _ _ _ f h k := by
    rw [Functor.map_comp]
    exact J.frame_comp _ _ k
  frame_eq_zero _ _ f k hk := J.frame_eq_zero ((FlowCategory.toCube F).map f) k hk
  finite := inferInstance
  compactSpace := inferInstance
  eq_id_or_lt _ _ f := (FlowCategory.eq_id_or_weight_lt f).imp_right (Nat.add_lt_add_left · b)
  level_le x := J.level_le ((FlowCategory.toCube F).obj x)
  immersion_nonneg _ _ f := J.immersion_nonneg ((FlowCategory.toCube F).map f)
  immersion_eq_zero_iff x y f i h₁ h₂ := by
    refine (J.immersion_eq_zero_iff ((FlowCategory.toCube F).map f) i h₁ h₂).trans ⟨?_, ?_⟩
    · rintro ⟨z, h, h', hz, e⟩
      obtain ⟨w, k, k', hw, rfl⟩ := FlowCategory.exists_comp_eq_of_toCube f h h' e
      exact ⟨w, k, k', by rw [← hz, FlowCategory.level, hw, FlowCategory.level], rfl⟩
    · rintro ⟨z, h, h', hz, rfl⟩
      exact ⟨(FlowCategory.toCube F).obj z, (FlowCategory.toCube F).map h,
        (FlowCategory.toCube F).map h', hz, ((FlowCategory.toCube F).map_comp h h').symm⟩

end StatementNotions
