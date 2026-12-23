import Canon.Other.Proofs.HigherCategory.Quasicategory.Basic
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration

/-!
# Horns with invertible first edge

Lifting and filling of horns of index `0` whose first edge is an equivalence. Every inner
fibration of quasicategories has the first property and every quasicategory the second (Joyal).
-/

open CategoryTheory Limits Simplicial Opposite

universe u

namespace SSet

variable {S S' : SSet.{u}}

/-- The first edge of a horn of index `0` of dimension at least two. -/
abbrev hornFirstEdge (n : ℕ) : (Λ[n + 2, 0] : SSet.{u}) _⦋1⦌ :=
  horn.edge (n + 2) 0 0 1 (Fin.zero_le _)
    ((Finset.card_le_two (a := (0 : Fin (n + 3))) (b := 1) |>.trans'
      (Finset.card_le_card (by simp))).trans (Nat.le_add_left 2 n))

/-- Horns of index `0` whose first edge is an equivalence have fillers. -/
def HasEquivalenceHornFillers (S : SSet.{u}) : Prop :=
  ∀ ⦃n : ℕ⦄ (σ : (Λ[n + 2, 0] : SSet.{u}) ⟶ S),
    IsEquivalenceEdge_o (Edge.mk' (σ.app _ (hornFirstEdge n))) →
      ∃ τ : (Δ[n + 2] : SSet.{u}) ⟶ S, (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫ τ = σ

/-- Horns of index `0` whose first edge is an equivalence lift against `F`. -/
def HasEquivalenceHornLifts (F : S ⟶ S') : Prop :=
  ∀ ⦃n : ℕ⦄ (σ : (Λ[n + 2, 0] : SSet.{u}) ⟶ S) (v : (Δ[n + 2] : SSet.{u}) ⟶ S'),
    σ ≫ F = (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫ v →
    IsEquivalenceEdge_o (Edge.mk' (σ.app _ (hornFirstEdge n))) →
      ∃ τ : (Δ[n + 2] : SSet.{u}) ⟶ S,
        (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫ τ = σ ∧ τ ≫ F = v

/-- Over a point lifting horns is filling them. -/
theorem HasEquivalenceHornFillers.lifts_from (hS : HasEquivalenceHornFillers S) :
    HasEquivalenceHornLifts (terminal.from S) := fun _ σ _ _ h ↦
  let ⟨τ, hτ⟩ := hS σ h
  ⟨τ, hτ, terminal.hom_ext _ _⟩

end SSet
