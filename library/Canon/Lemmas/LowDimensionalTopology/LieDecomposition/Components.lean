/-
The components of the diagram of a Cartan datum.
-/
import Canon.Lemmas.RootSystem.WordPositivity
import Canon.RootSystem.Basic
import Mathlib.Data.Fintype.Quotient

/-!
# The components of a Cartan datum

Two indices are in one component when a chain of nonzero Cartan integers joins them.  The datum
restricted to a component is indecomposable, and of finite type when the datum is.

## Main results

* `LowDimensionalTopology.CartanComponents.cartan_eq_zero`: no Cartan integer joins two components.
* `LowDimensionalTopology.CartanComponents.isFiniteType_component`,
  `LowDimensionalTopology.CartanComponents.isIndecomposable_component`: the data of the components.
-/

open QuantumGroup

noncomputable section

namespace LowDimensionalTopology.CartanComponents

variable {I : Type*} (C : CartanDatum I)

/-- Indices joined by a chain of nonzero Cartan integers. -/
def componentSetoid : Setoid I :=
  Relation.EqvGen.setoid fun i j => C.cartan i j ≠ 0

/-- The components of the diagram. -/
abbrev Component : Type _ := Quotient (componentSetoid C)

/-- The component of an index. -/
abbrev componentOf (i : I) : Component C := Quotient.mk (componentSetoid C) i

instance instFintypeComponent [Fintype I] : Fintype (Component C) :=
  @Quotient.fintype I _ (componentSetoid C) (Classical.decRel _)

instance instDecidableEqComponent : DecidableEq (Component C) := Classical.decEq _

/-- The indices of a component. -/
abbrev Index (c : Component C) : Type _ := {i // componentOf C i = c}

/-- A nonzero Cartan integer joins only indices of one component. -/
theorem componentOf_eq_of_cartan_ne_zero {i j : I} (h : C.cartan i j ≠ 0) :
    componentOf C i = componentOf C j :=
  Quotient.sound (Relation.EqvGen.rel i j h)

/-- No Cartan integer joins two components. -/
theorem cartan_eq_zero {i j : I} (h : componentOf C i ≠ componentOf C j) : C.cartan i j = 0 :=
  Classical.byContradiction fun hne => h (componentOf_eq_of_cartan_ne_zero C hne)

/-- A property kept along nonzero Cartan integers, in both directions, is constant on the
components. -/
theorem iff_of_componentOf_eq {p : I → Prop} (hp : ∀ i j, C.cartan i j ≠ 0 → (p i ↔ p j)) {i j : I}
    (h : componentOf C i = componentOf C j) : p i ↔ p j := by
  have h' : Relation.EqvGen (fun a b => C.cartan a b ≠ 0) i j := Quotient.exact h
  induction h' with
  | rel a b hab => exact hp a b hab
  | refl a => exact Iff.rfl
  | symm a b hab ih => exact (ih (Quotient.sound hab).symm.symm).symm
  | trans a b c hab hbc ih₁ ih₂ => exact (ih₁ (Quotient.sound hab)).trans (ih₂ (Quotient.sound hbc))

/-- The datum of a component. -/
def component (c : Component C) : CartanDatum (Index C c) where
  cartan := C.cartan.submatrix Subtype.val Subtype.val
  d i := C.d i
  cartan_diag i := C.cartan_diag i
  cartan_nonpos _ _ h := C.cartan_nonpos _ _ (Subtype.coe_injective.ne h)
  d_pos i := C.d_pos i
  symm i j := C.symm i j

variable [Fintype I]

/-- The datum of a component of a datum of finite type is of finite type. -/
theorem isFiniteType_component (hC : C.IsFiniteType) (c : Component C) [Fintype (Index C c)] :
    (component C c).IsFiniteType := by
  classical
  intro β hβ
  let γ : I → ℤ := fun i => if h : componentOf C i = c then β ⟨i, h⟩ else 0
  have hγ : γ ≠ 0 := fun h => hβ (funext fun i => by
    have := congrFun h i.1
    simpa [γ, i.2] using this)
  have hsum : C.rootNorm γ = (component C c).rootNorm β := by
    rw [CartanDatum.rootNorm_eq_sum, CartanDatum.rootNorm_eq_sum]
    refine (Fintype.sum_of_injective Subtype.val Subtype.coe_injective _ _ (fun i hi => ?_)
      fun a => ?_).symm
    · have : componentOf C i ≠ c := fun h => hi ⟨⟨i, h⟩, rfl⟩
      simp [γ, this]
    · refine Fintype.sum_of_injective Subtype.val Subtype.coe_injective _ _ (fun i hi => ?_)
        fun b => ?_
      · have : componentOf C i ≠ c := fun h => hi ⟨⟨i, h⟩, rfl⟩
        simp [γ, this]
      · simp [γ, a.2, b.2, component]
  exact hsum ▸ hC γ hγ

omit [Fintype I] in
/-- The datum of a component is indecomposable. -/
theorem isIndecomposable_component (c : Component C) [Fintype (Index C c)] :
    (component C c).IsIndecomposable := by
  classical
  obtain ⟨i₀, rfl⟩ := Quotient.exists_rep c
  refine ⟨⟨⟨i₀, rfl⟩⟩, fun S ⟨s, hs⟩ hclosed => Finset.eq_univ_of_forall fun t => ?_⟩
  let p : I → Prop := fun i => ∃ h, (⟨i, h⟩ : Index C (componentOf C i₀)) ∈ S
  have hp : ∀ i j, C.cartan i j ≠ 0 → (p i ↔ p j) := by
    intro i j hij
    have hji : C.cartan j i ≠ 0 := fun h => hij <| by
      have := C.symm i j
      rw [h, mul_zero, mul_eq_zero] at this
      exact this.resolve_left (Int.natCast_ne_zero.2 (C.d_pos i).ne')
    have key : ∀ a b, C.cartan a b ≠ 0 → p a → p b := fun a b hab ⟨ha, hmem⟩ => by
      have hb : componentOf C b = componentOf C i₀ :=
        (componentOf_eq_of_cartan_ne_zero C hab).symm.trans ha
      refine ⟨hb, ?_⟩
      by_contra hnot
      exact hab (hclosed _ hmem ⟨b, hb⟩ hnot)
    exact ⟨key i j hij, key j i hji⟩
  obtain ⟨_, h⟩ := (iff_of_componentOf_eq C hp (s.2.trans t.2.symm)).1 ⟨s.2, hs⟩
  exact h

end LowDimensionalTopology.CartanComponents

end
