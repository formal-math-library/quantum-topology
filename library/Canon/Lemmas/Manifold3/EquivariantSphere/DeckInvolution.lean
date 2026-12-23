/-
Deck involutions of a simply connected covering.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Lifting

/-!
# Deck involutions

A deck transformation of a simply connected covering which squares to the identity carries a path
to one that follows it to a loop.  So the loop below squares to one, and without elements of order
two in the fundamental group it is trivial and the transformation has a fixed point.

## Main results

* `EquivariantSphere.apply_eq_of_deck_involution`
-/

open Topology

namespace EquivariantSphere

/-- Over a space without elements of order two in its fundamental group a deck involution of a
simply connected covering fixes a given point. -/
theorem apply_eq_of_deck_involution {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [SimplyConnectedSpace X] {p : X → M} (hp : IsCoveringMap p) {σ : C(X, X)}
    (hσp : ∀ e, p (σ e) = p e) (hσσ : ∀ e, σ (σ e) = e) (e₀ : X)
    (h2 : ∀ a : FundamentalGroup M (p e₀), a * a = 1 → a = 1) : σ e₀ = e₀ := by
  let α : Path e₀ (σ e₀) := PathConnectedSpace.somePath _ _
  let γ : Path (p e₀) (p e₀) := (α.map hp.continuous).cast rfl (hσp e₀).symm
  let β : Path (σ e₀) e₀ := (α.map σ.continuous).cast rfl (hσσ e₀).symm
  -- the loop squares to one
  have hsq : (γ.trans γ).Homotopic (Path.refl (p e₀)) := by
    have h := (SimplyConnectedSpace.paths_homotopic (α.trans β) (Path.refl e₀)).map
      ⟨p, hp.continuous⟩
    rw [show γ.trans γ = (α.trans β).map hp.continuous from Path.ext (funext fun t => ?_)]
    · exact h
    simp only [Path.map_coe, Function.comp_apply, Path.trans_apply]
    split_ifs <;> simp [γ, β, hσp]
  have h1 := h2 (Path.Homotopic.Quotient.mk γ) (Quotient.sound hsq)
  -- so its lift ends where it starts
  have hγ : γ.Homotopic (Path.refl (p e₀)) := Quotient.exact h1
  have hlift : hp.liftPath γ.toContinuousMap e₀ γ.source = α.toContinuousMap :=
    ((hp.eq_liftPath_iff' (γ_0 := γ.source)).2 ⟨funext fun t => by simp [γ], α.source⟩).symm
  have hrefl : hp.liftPath (Path.refl (p e₀)).toContinuousMap e₀ (Path.refl (p e₀)).source =
      ContinuousMap.const unitInterval e₀ :=
    ((hp.eq_liftPath_iff' (γ_0 := (Path.refl (p e₀)).source)).2 ⟨funext fun t => rfl, rfl⟩).symm
  have := hp.liftPath_apply_one_eq_of_homotopicRel hγ e₀ γ.source (Path.refl (p e₀)).source
  rw [hlift, hrefl] at this
  simpa using this

end EquivariantSphere
