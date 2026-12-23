/-
Immersions of a flow category that come from the cube flow category.
-/
import Canon.Lemmas.StatementNotions.FlowCategory.Composites
import Canon.Lemmas.StatementNotions.KhovanovFlow.Graph.Extension

/-!
# Immersions of a flow category that come from the cube flow category

The composite of an immersion of the cube flow category and the projection to it is an immersion.
-/

universe u

open CategoryTheory Burnside

namespace StatementNotions.KhovanovFlow

variable {n N b : ℕ} {d e : Fin N → ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}}

/-- The composite of a function on the sheets of the cube flow category and the projection. -/
noncomputable def pull (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u})
    {V : Type*} (Φ : ∀ ⦃x y : CubeFlowCategory n⦄, x.Sheet y → (Fin n → ℝ) → V)
    ⦃x y : FlowCategory F⦄ (γ : x.Sheet y) : (Fin n → ℝ) → V :=
  Φ (FlowCategory.pointSheet (x := (FlowCategory.toCube F).obj x)
    (y := (FlowCategory.toCube F).obj y) γ.1)

variable {ι : ∀ ⦃x y : CubeFlowCategory n⦄, x.Sheet y → (Fin n → ℝ) → FlowSpace d}
  {φ : ∀ ⦃x y : CubeFlowCategory n⦄, x.Sheet y → (Fin n → ℝ) → (Σ i : Fin N, Fin (d i)) →
    FlowSpace d}
  {κ : ∀ ⦃x y : CubeFlowCategory n⦄, x.Sheet y → (Fin n → ℝ) → (Σ i : Fin N, Fin (e i)) → ℝ}

/-- A function on the morphisms of the cube flow category, additive for the composition, gives one
on the morphisms of the flow category. -/
theorem pull_comp {V : Type*} [Add V]
    {Φ : ∀ ⦃x y : CubeFlowCategory n⦄, x.Sheet y → (Fin n → ℝ) → V}
    (hΦ : ∀ ⦃x y z : CubeFlowCategory n⦄ (f : x ⟶ z) (h : z ⟶ y),
      Φ (f ≫ h).1 (f ≫ h).2 = Φ f.1 f.2 + Φ h.1 h.2) {x y z : FlowCategory F} (f : x ⟶ z)
    (h : z ⟶ y) :
    pull F Φ (f ≫ h).1 (f ≫ h).2 = pull F Φ f.1 f.2 + pull F Φ h.1 h.2 := by
  have h₁ := hΦ ((FlowCategory.toCube F).map f) ((FlowCategory.toCube F).map h)
  rw [← Functor.map_comp] at h₁
  exact h₁

/-- The composite of an immersion of the cube flow category and the projection is an immersion. -/
theorem IsImmersed.pull (hι : IsImmersed b ι) : IsImmersed b (KhovanovFlow.pull F ι) where
  eventually_contDiffAt x y f := hι.eventually_contDiffAt ((FlowCategory.toCube F).map f)
  comp x y z f h := pull_comp hι.comp f h
  isBetween x y f := hι.isBetween ((FlowCategory.toCube F).map f)
  eq_zero x y f := hι.eq_zero ((FlowCategory.toCube F).map f)
  exists_eq_single x y z f h i hi hzy hxz := by
    have h₁ := hι.exists_eq_single ((FlowCategory.toCube F).map f) ((FlowCategory.toCube F).map h) i
      hi hzy hxz
    rw [← Functor.map_comp] at h₁
    exact h₁
  nonneg x y f i := hι.nonneg ((FlowCategory.toCube F).map f) i
  exists_comp_eq x y f i h₁ h₂ h0 := by
    obtain ⟨z, h, h', hz, e⟩ := hι.exists_comp_eq ((FlowCategory.toCube F).map f) i h₁ h₂ h0
    obtain ⟨w, k, k', hw, rfl⟩ := FlowCategory.exists_comp_eq_of_toCube f h h' e
    exact ⟨w, k, k', by rw [hw, hz], rfl⟩

theorem IsFrame.pull (hφ : IsFrame b ι φ) :
    IsFrame b (KhovanovFlow.pull F ι) (KhovanovFlow.pull F φ) where
  eventually_contDiffAt _ _ f := hφ.eventually_contDiffAt ((FlowCategory.toCube F).map f)
  comp _ _ _ f h k := congrFun (pull_comp (fun _ _ _ f h => funext (hφ.comp f h)) f h) k
  isBetween _ _ f := hφ.isBetween ((FlowCategory.toCube F).map f)
  eq_zero _ _ f := hφ.eq_zero ((FlowCategory.toCube F).map f)
  eq_zero_of_sum _ _ f := hφ.eq_zero_of_sum ((FlowCategory.toCube F).map f)

theorem IsFlat.pull (hκ : IsFlat b ι κ) :
    IsFlat b (KhovanovFlow.pull F ι) (KhovanovFlow.pull F κ) where
  eventually_contDiffAt _ _ f := hκ.eventually_contDiffAt ((FlowCategory.toCube F).map f)
  comp _ _ _ f h := pull_comp hκ.comp f h
  eq_zero _ _ _ p k hk := hκ.eq_zero _ p k hk
  fderiv_eq_zero _ _ f := hκ.fderiv_eq_zero ((FlowCategory.toCube F).map f)

end StatementNotions.KhovanovFlow
