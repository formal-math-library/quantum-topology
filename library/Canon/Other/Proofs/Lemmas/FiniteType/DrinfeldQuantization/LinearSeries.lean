import Canon.Other.Proofs.FiniteType.DrinfeldQuantization.Category
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Constant series of linear maps and series of endomorphisms

Composites and whiskerings of constant series are constant, and the product of two series of
endomorphisms is the composite of their coefficient sequences.
-/

noncomputable section

namespace Canon.FiniteType.LinearSeries

variable {k : Type*} [CommRing k] {A B C D : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B]
  [Module k B] [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D]

/-- The coefficients of a series of endomorphisms. -/
abbrev ser (s : PowerSeries (Module.End k A)) (N : ℕ) : Module.End k A :=
  PowerSeries.coeff N s

theorem ser_mul (s s' : PowerSeries (Module.End k A)) :
    ser (s * s') = comp (ser s') (ser s) := by
  funext N
  rw [ser, PowerSeries.coeff_mul, comp, ← Finset.Nat.sum_antidiagonal_swap]
  rw [← Finset.Nat.sum_antidiagonal_swap]
  rfl

theorem const_comp_const (φ : A →ₗ[k] B) (ψ : B →ₗ[k] C) :
    comp (const φ) (const ψ) = const (ψ ∘ₗ φ) := by
  rw [const_comp]
  funext N
  simp only [const]
  split_ifs <;> simp

theorem const_comp_const_assoc (φ : A →ₗ[k] B) (ψ : B →ₗ[k] C) (f : ℕ → C →ₗ[k] D) :
    comp (const φ) (comp (const ψ) f) = comp (const (ψ ∘ₗ φ)) f := by
  rw [← comp_assoc, const_comp_const]

theorem const_whisker (φ : A →ₗ[k] B) :
    (fun N ↦ (const φ N).rTensor D) = const (φ.rTensor D) ∧
      (fun N ↦ (const φ N).lTensor D) = const (φ.lTensor D) := by
  constructor <;>
    · funext N
      simp only [const]
      split_ifs <;> simp

end Canon.FiniteType.LinearSeries
