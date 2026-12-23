import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.BaseFlags
import Canon.Lemmas.Links3.Surface.FlagCells
import Mathlib.Data.Fin.VecNotation

/-!
# Surfaces given by flags

The proofs about towers of coverings use surfaces given by flags in which a flag is known from its
vertex, its edge and its face. They are the official surfaces with this property.

## Main definitions and results

* `Published3.Links.FlagSurface.surfaceEquiv`: the surfaces.
* `Published3.Links.FlagSurface.cellOf_eq_iff_sameCell`, `cellEquiv`, `cellEquiv_cellOf`: their
  cells.
* `Published3.Links.FlagSurface.eulerDefect_eq`: the Euler characteristic.
-/

namespace Published3.Links.FlagSurface

open LowDimensionalTopology.Tower

variable {Φ : Type}

/-- A surface of the proofs as an official one. -/
def surface (B : Bundle.FlagSurface Φ) : Published3.FlagSurface Φ where
  switch := ![Function.Involutive.toPerm _ B.sv_sv, Function.Involutive.toPerm _ B.se_se,
    Function.Involutive.toPerm _ B.sf_sf]
  switch_switch := Fin.forall_fin_succ.2 ⟨B.sv_sv, Fin.forall_fin_two.2 ⟨B.se_se, B.sf_sf⟩⟩
  switch_comm := B.sv_sf
  switch_zero_ne := B.sv_ne
  switch_one_ne := B.se_ne
  switch_two_ne x h := B.sv_ne x (B.eq_of_cells _ _
    (.symm _ _ (.rel _ _ (.inr h.symm))) (.symm _ _ (.rel _ _ (.inl rfl)))
    (.symm _ _ (.rel _ _ (.inl rfl))))

/-- Two flags lie on one cell in the proofs exactly when they do so officially. -/
theorem cellOf_eq_iff_sameCell (B : Bundle.FlagSurface Φ) {k : Fin 3} {φ ψ : Φ} :
    (surface B).cellOf k φ = (surface B).cellOf k ψ ↔ B.SameCell k φ ψ := by
  have h a b : (∃ i ≠ k, b = (surface B).switch i a) ↔
      (k ≠ 0 ∧ b = B.sv a) ∨ (k ≠ 1 ∧ b = B.se a) ∨ (k ≠ 2 ∧ b = B.sf a) := by
    rw [Fin.exists_fin_succ, Fin.exists_fin_two]
    exact or_congr (and_congr_left' ne_comm)
      (or_congr (and_congr_left' ne_comm) (and_congr_left' ne_comm))
  simp only [Published3.FlagSurface.cellOf_eq_iff, h, Bundle.FlagSurface.SameCell]

/-- The surfaces of the proofs are the official surfaces in which a flag is known from its vertex,
its edge and its face. -/
def surfaceEquiv : Bundle.FlagSurface Φ ≃ {S : Published3.FlagSurface Φ //
    ∀ x y, (∀ k, S.cellOf k x = S.cellOf k y) → x = y} where
  toFun B := ⟨surface B, fun x y h => B.eq_of_cells x y
    (by simpa [Bundle.FlagSurface.SameCell] using (cellOf_eq_iff_sameCell B).1 (h 0))
    (by simpa [Bundle.FlagSurface.SameCell] using (cellOf_eq_iff_sameCell B).1 (h 1))
    (by simpa [Bundle.FlagSurface.SameCell] using (cellOf_eq_iff_sameCell B).1 (h 2))⟩
  invFun S :=
    { sv := S.1.switch 0
      se := S.1.switch 1
      sf := S.1.switch 2
      sv_sv := S.1.switch_switch 0
      se_se := S.1.switch_switch 1
      sf_sf := S.1.switch_switch 2
      sv_ne := S.1.switch_zero_ne
      se_ne := S.1.switch_one_ne
      sv_sf := S.1.switch_comm
      eq_of_cells x y h₀ h₁ h₂ := by
        refine S.2 x y (Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩) <;>
          rw [Published3.FlagSurface.cellOf_eq_iff]
        exacts [by simpa [Fin.exists_fin_succ] using h₀, by simpa [Fin.exists_fin_succ] using h₁,
          by simpa [Fin.exists_fin_succ] using h₂] }
  left_inv _ := rfl
  right_inv S := by
    have h {S T : Published3.FlagSurface Φ} (h : S.switch = T.switch) : S = T := by
      cases S; cases T; congr
    exact Subtype.ext (h (funext (Fin.forall_fin_succ.2 ⟨Equiv.ext fun _ => rfl,
      Fin.forall_fin_two.2 ⟨Equiv.ext fun _ => rfl, Equiv.ext fun _ => rfl⟩⟩)))

variable (B : Bundle.FlagSurface Φ)

/-- The cells of a surface in the proofs are its official ones. -/
def cellEquiv (k : Fin 3) : B.Cell k ≃ (surface B).Cell k :=
  Quotient.congrRight fun _ _ => (cellOf_eq_iff_sameCell B).symm.trans Quotient.eq''

/-- The cell of a flag is the same one in both. -/
theorem cellEquiv_cellOf (k : Fin 3) (φ : Φ) :
    cellEquiv B k (B.cellOf k φ) = (surface B).cellOf k φ :=
  rfl

/-- The proofs work with minus the Euler characteristic. -/
theorem eulerDefect_eq [Finite Φ] : B.eulerDefect = -(surface B).eulerChar := by
  simp only [Bundle.FlagSurface.eulerDefect, Published3.FlagSurface.eulerChar,
    Nat.card_congr (cellEquiv B _)]
  omega

end Published3.Links.FlagSurface
