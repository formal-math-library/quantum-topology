/-
Parametrisations of an annulus with a given circle as the first rim.
-/
import Canon.Lemmas.Topology.CircleMaps
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith

/-!
# An annulus with a given first rim

Let `P` hold on exactly the two rims of an annulus. An injective circle on which `P` holds runs
once round one of the rims, so after turning the interval round and moving the circle factor it is
the rim at height zero.

## Main results

* `Canon.exists_homeomorph_rim_zero`
-/

open Set Function Topology
open scoped unitInterval

noncomputable section

namespace Canon

/-- An annulus can be parametrised so that a given injective circle in its rims is the rim at
height zero. -/
theorem exists_homeomorph_rim_zero {A : Type*} [TopologicalSpace A] {P : A → Prop}
    (e : Circle × I ≃ₜ A) (he : ∀ p, P (e p) ↔ p.2 = 0 ∨ p.2 = 1) (g : C(Circle, A))
    (hg : Injective g) (hgP : ∀ z, P (g z)) :
    ∃ E : Circle × I ≃ₜ A, (∀ z, E (z, 0) = g z) ∧ ∀ q, P (E q) ↔ q.2 = 0 ∨ q.2 = 1 := by
  let g₁ : C(Circle, I) := ⟨fun z => (e.symm (g z)).2, by fun_prop⟩
  let g₂ : C(Circle, Circle) := ⟨fun z => (e.symm (g z)).1, by fun_prop⟩
  have hg01 : ∀ z, g₁ z = 0 ∨ g₁ z = 1 := fun z =>
    (he _).1 (by rw [e.apply_symm_apply]; exact hgP z)
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hconst : ∀ z, g₁ z = g₁ 1 := fun z => Subtype.ext <|
    isPreconnected_univ.constant_of_mapsTo (toFinite ({0, 1} : Set ℝ)).isDiscrete
      (f := fun z => (g₁ z : ℝ)) (continuous_subtype_val.comp g₁.continuous).continuousOn
      (fun z _ => (hg01 z).imp (fun h => by simp [h]) fun h => by simp [h]) trivial trivial
  have hg₂ : Injective g₂ := fun z w e' => hg (e.symm.injective
    (Prod.ext e' ((hconst z).trans (hconst w).symm)))
  let ψ : Circle ≃ₜ Circle := g₂.continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective g₂
      ⟨hg₂, Circle.surjective_of_continuous_of_injective g₂.continuous hg₂⟩)
  obtain ⟨sw, hsw, hsw'⟩ : ∃ sw : I ≃ₜ I, sw 0 = g₁ 1 ∧
      ∀ s, (sw s = 0 ∨ sw s = 1) ↔ s = 0 ∨ s = 1 := by
    rcases hg01 1 with h0 | h1
    · exact ⟨Homeomorph.refl I, h0.symm, fun s => Iff.rfl⟩
    · refine ⟨unitInterval.symmHomeomorph, by simp [h1], fun s => ?_⟩
      show (unitInterval.symm s = 0 ∨ unitInterval.symm s = 1) ↔ _
      rw [unitInterval.symm_eq_zero, unitInterval.symm_eq_one, or_comm]
  refine ⟨(ψ.prodCongr sw).trans e, fun z => ?_, fun q => (he _).trans (hsw' q.2)⟩
  show e (g₂ z, sw 0) = _
  rw [hsw, ← hconst z]
  exact e.apply_symm_apply (g z)

end Canon
