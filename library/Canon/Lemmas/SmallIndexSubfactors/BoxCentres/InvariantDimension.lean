import Canon.Lemmas.SmallIndexSubfactors.BoxCentres.InvariantMatrices
import Mathlib.Algebra.Group.Action.Prod
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The dimension of the invariant matrices

The matrices on a finite `G`-set `Y` that are invariant under `G` are the functions on the orbits
of `G` on pairs of points. For `Y` the tuples of length `l` in a `G`-set `X` these are the orbits
on tuples of length `l + l`.

## Main results

* `SmallIndexSubfactors.finrank_invariantBlocks_punit`
* `SmallIndexSubfactors.finrank_invariantBlocks_tuples`
-/

open Module MulAction

namespace SmallIndexSubfactors

variable {G : Type*} [Group G] {Y : Type*} [Fintype Y] [DecidableEq Y] [MulAction G Y]

/-- The invariant matrices have the number of orbits on pairs as dimension. -/
theorem finrank_invariantBlocks_punit :
    finrank ℂ (invariantBlocks G fun _ : Y => PUnit.unit.{1}) =
      Nat.card (orbitRel.Quotient G (Y × Y)) := by
  classical
  let e : invariantBlocks G (fun _ : Y => PUnit.unit.{1}) ≃ₗ[ℂ]
      (orbitRel.Quotient G (Y × Y) → ℂ) :=
    { toFun := fun M => Quotient.lift (fun p => M.1 p.1 p.2) fun p q h => by
        obtain ⟨g, rfl⟩ := h
        exact M.2.1 g q.1 q.2
      map_add' := fun M M' => funext fun o => Quotient.inductionOn o fun p => rfl
      map_smul' := fun c M => funext fun o => Quotient.inductionOn o fun p => rfl
      invFun := fun f => ⟨Matrix.of fun a b => f ⟦(a, b)⟧,
        fun g a b => congrArg f (Quotient.sound ⟨g, rfl⟩), fun a b h => absurd rfl h⟩
      left_inv := fun M => rfl
      right_inv := fun f => funext fun o => Quotient.inductionOn o fun p => rfl }
  have := Fintype.ofFinite (orbitRel.Quotient G (Y × Y))
  rw [e.finrank_eq, finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

/-- For tuples of length `l` the dimension is the number of orbits on tuples of length `l + l`. -/
theorem finrank_invariantBlocks_tuples {X : Type*} [Fintype X] [DecidableEq X] [MulAction G X]
    (l : ℕ) :
    finrank ℂ (invariantBlocks G fun _ : Fin l → X => PUnit.unit.{1}) =
      Nat.card (orbitRel.Quotient G (Fin (l + l) → X)) := by
  rw [finrank_invariantBlocks_punit]
  have hφ : ∀ (g : G) (p : (Fin l → X) × (Fin l → X)),
      Fin.appendEquiv l l (g • p) = g • Fin.appendEquiv l l p := fun g p => funext fun i => by
    induction i using Fin.addCases <;>
      simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.append_left, Fin.append_right, Pi.smul_apply,
        Prod.smul_fst, Prod.smul_snd]
  refine Nat.card_congr (Quotient.congr (Fin.appendEquiv l l) fun p q => ?_)
  simp only [orbitRel_apply, mem_orbit_iff, ← hφ, (Fin.appendEquiv l l).injective.eq_iff]

end SmallIndexSubfactors
