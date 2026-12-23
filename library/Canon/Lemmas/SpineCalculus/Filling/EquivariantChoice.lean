/-
Equivariant choices for free group actions.
-/
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic

/-!
# Choices along orbits

Where a group acts freely, what can be chosen at each point can be chosen so that the choices move
with the points.

## Main results

* `SpineCalculus.Filling.exists_equivariant_choice`: equivariant choices.
-/

namespace SpineCalculus.Filling

variable {G P Q : Type*} [Group G]

/-- Choices can be made equivariantly on the points with a free action: `p` runs through the set
`D` and `act` is the action on the possible choices. -/
theorem exists_equivariant_choice [MulAction G P] {D : Set P}
    (hD : ∀ g : G, ∀ p ∈ D, g • p ∈ D) (hfree : ∀ g : G, ∀ p ∈ D, g • p = p → g = 1)
    (act : G → Q → Q) (hmul : ∀ g h q, act (g * h) q = act g (act h q))
    (Pr : P → Q → Prop) (hPr : ∀ g : G, ∀ p ∈ D, ∀ q, Pr p q → Pr (g • p) (act g q))
    [Nonempty Q] (hex : ∀ p ∈ D, ∃ q, Pr p q) :
    ∃ f : P → Q, (∀ g : G, ∀ p ∈ D, f (g • p) = act g (f p)) ∧ ∀ p ∈ D, Pr p (f p) := by
  classical
  let r : Setoid P :=
    { r := fun p p' => ∃ g : G, g • p = p'
      iseqv := ⟨fun p => ⟨1, one_smul G p⟩,
        fun ⟨g, h⟩ => ⟨g⁻¹, by rw [← h, inv_smul_smul]⟩,
        fun ⟨g, h⟩ ⟨g', h'⟩ => ⟨g' * g, by rw [mul_smul, h, h']⟩⟩ }
  let rep : P → P := fun p => (Quotient.mk r p).out
  have hrep : ∀ p, ∃ g : G, g • rep p = p := fun p =>
    Quotient.exact (s := r) (Quotient.out_eq (Quotient.mk r p))
  choose γ hγ using hrep
  let val : P → Q := fun p => if h : ∃ q, Pr p q then h.choose else Classical.arbitrary Q
  have hval : ∀ p ∈ D, Pr p (val p) := fun p hp => by
    simp only [val, dif_pos (hex p hp)]
    exact (hex p hp).choose_spec
  have hrD : ∀ p ∈ D, rep p ∈ D := fun p hp => by
    have := hD (γ p)⁻¹ p hp
    rwa [inv_smul_eq_iff.2 (hγ p).symm] at this
  refine ⟨fun p => act (γ p) (val (rep p)), fun g p hp => ?_, fun p hp => ?_⟩
  · have e : rep (g • p) = rep p :=
      congrArg Quotient.out (Quotient.sound (s := r) ⟨g⁻¹, inv_smul_smul g p⟩)
    have h1 := hγ (g • p)
    rw [e] at h1
    have h2 : γ (g • p) = g * γ p := by
      refine (inv_mul_eq_one.1 (hfree _ _ (hrD p hp) ?_)).symm
      rw [mul_smul, h1, inv_smul_eq_iff, mul_smul, hγ p]
    simp only [e, h2, hmul]
  · have := hPr (γ p) _ (hrD p hp) _ (hval _ (hrD p hp))
    rwa [hγ p] at this

end SpineCalculus.Filling
