import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Data.Matrix.Block

/-!
# Indices of the regular representation

Quotient and remainder coordinates on `Fin (n * c)` and block permutation matrices, for
`ℝⁿ ⊗ ρ_G = (ℝ^c)ⁿ`.
-/

namespace OrthogonalSpectrum.RegularRep

section Index

variable {c : ℕ}

/-- `(a · c + b) / c = a + b / c`. -/
theorem mul_add_div' (hc : 0 < c) (a b : ℕ) : (a * c + b) / c = a + b / c := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hc, Nat.add_comm]

/-- `(a · c + b) % c = b % c`. -/
theorem mul_add_mod' (a b : ℕ) : (a * c + b) % c = b % c := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right]

/-- The first block of `Fin (n c + m c)`, in quotient coordinates. -/
theorem divNat_cast_castAdd {n m k : ℕ} (h : n * c + m * c = k * c) (hnm : n + m = k)
    (a : Fin (n * c)) :
    (Fin.cast h (Fin.castAdd (m * c) a)).divNat = Fin.cast hnm (Fin.castAdd m a.divNat) := by
  ext; simp only [Fin.coe_divNat, Fin.val_cast, Fin.val_castAdd]

/-- The second block of `Fin (n c + m c)`, in quotient coordinates. -/
theorem divNat_cast_natAdd {n m k : ℕ} (h : n * c + m * c = k * c) (hnm : n + m = k)
    (b : Fin (m * c)) :
    (Fin.cast h (Fin.natAdd (n * c) b)).divNat = Fin.cast hnm (Fin.natAdd n b.divNat) := by
  have hc : 0 < c := Nat.pos_of_ne_zero fun h0 => by
    have := b.2; simp [h0] at this
  ext; simp [mul_add_div' hc]

/-- The first block of `Fin (n c + m c)`, remainder coordinate. -/
theorem modNat_cast_castAdd {n m k : ℕ} (h : n * c + m * c = k * c) (a : Fin (n * c)) :
    (Fin.cast h (Fin.castAdd (m * c) a)).modNat = a.modNat := by
  ext; simp only [Fin.coe_modNat, Fin.val_cast, Fin.val_castAdd]

/-- The second block of `Fin (n c + m c)`, remainder coordinate. -/
theorem modNat_cast_natAdd {n m k : ℕ} (h : n * c + m * c = k * c) (b : Fin (m * c)) :
    (Fin.cast h (Fin.natAdd (n * c) b)).modNat = b.modNat := by
  ext; simp only [Fin.coe_modNat, Fin.val_cast, Fin.val_natAdd, Nat.mul_add_mod_self_right]

/-- An index of `Fin (k c)` is determined by its quotient and remainder. -/
theorem fin_ext_divNat_modNat {k : ℕ} {i j : Fin (k * c)} (h₁ : i.divNat = j.divNat)
    (h₂ : i.modNat = j.modNat) : i = j :=
  finProdFinEquiv.symm.injective (Prod.ext h₁ h₂)

/-- The quotient coordinate of `finProdFinEquiv`. -/
theorem divNat_finProdFinEquiv {k : ℕ} (p : Fin k × Fin c) :
    (finProdFinEquiv p).divNat = p.1 :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply p)

/-- The remainder coordinate of `finProdFinEquiv`. -/
theorem modNat_finProdFinEquiv {k : ℕ} (p : Fin k × Fin c) :
    (finProdFinEquiv p).modNat = p.2 :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply p)

end Index

/-- A permutation preserving the two blocks of `e : α ⊕ β ≃ γ` has the block-diagonal
permutation matrix. -/
theorem permMatrix_eq_reindex_fromBlocks {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] (e : α ⊕ β ≃ γ) (σ : Equiv.Perm α) (τ : Equiv.Perm β) (π : Equiv.Perm γ)
    (h₁ : ∀ a, π (e (.inl a)) = e (.inl (σ a))) (h₂ : ∀ b, π (e (.inr b)) = e (.inr (τ b))) :
    π.permMatrix ℝ =
      Matrix.reindex e e (Matrix.fromBlocks (σ.permMatrix ℝ) 0 0 (τ.permMatrix ℝ)) := by
  ext i j
  obtain ⟨x, rfl⟩ := e.surjective i
  obtain ⟨y, rfl⟩ := e.surjective j
  rcases x with a | b <;> rcases y with a' | b' <;>
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, h₁, h₂, e.injective.eq_iff]

end OrthogonalSpectrum.RegularRep
