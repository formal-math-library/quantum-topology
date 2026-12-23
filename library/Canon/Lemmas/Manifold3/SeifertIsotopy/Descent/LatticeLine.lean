/-
The Gaussian integers and periodic homotopies off a set.
-/
import Mathlib.Analysis.Complex.Basic

/-!
# The lattice in the plane and periodic homotopies

The lattice of the Gaussian integers, and homotopies of periodic lines that avoid a set.

## Main definitions

* `Manifold3.SeifertIsotopy.latticePts`: the Gaussian integers in the plane.
* `Manifold3.SeifertIsotopy.IsPeriodicHomotopy`: a homotopy of periodic lines avoiding a set.

This file contains lemmas and auxiliary definitions only.
-/

open Set Complex

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The Gaussian integers in the plane. -/
def latticePts : Set ℂ :=
  {z | ∃ m n : ℤ, z = m + n * I}

/-- A homotopy from `g` to `g'` through lines of period `v` that avoid `S`. -/
def IsPeriodicHomotopy (S : Set ℂ) (v : ℂ) (g g' : ℝ → ℂ) : Prop :=
  ∃ G : ℝ × ℝ → ℂ, Continuous G ∧ (∀ t, G (0, t) = g t) ∧ (∀ t, G (1, t) = g' t) ∧
    (∀ s t, G (s, t + 1) = G (s, t) + v) ∧ ∀ s t, G (s, t) ∉ S

namespace IsPeriodicHomotopy

variable {S : Set ℂ} {v : ℂ} {g g' g'' : ℝ → ℂ}

/-- Periodic homotopy is symmetric. -/
theorem symm (h : IsPeriodicHomotopy S v g g') : IsPeriodicHomotopy S v g' g := by
  obtain ⟨G, hc, h0, h1, hp, hS⟩ := h
  exact ⟨fun p => G (1 - p.1, p.2), hc.comp (by fun_prop), fun t => by simp [h1],
    fun t => by simp [h0], fun s t => hp _ t, fun s t => hS _ t⟩

/-- Periodic homotopy is transitive. -/
theorem trans (h : IsPeriodicHomotopy S v g g') (h' : IsPeriodicHomotopy S v g' g'') :
    IsPeriodicHomotopy S v g g'' := by
  obtain ⟨G, hc, h0, h1, hp, hS⟩ := h
  obtain ⟨G', hc', h0', h1', hp', hS'⟩ := h'
  refine ⟨fun p => if p.1 ≤ 1 / 2 then G (2 * p.1, p.2) else G' (2 * p.1 - 1, p.2),
    Continuous.if_le (hc.comp (by fun_prop)) (hc'.comp (by fun_prop)) continuous_fst
      continuous_const fun p hp => by rw [hp]; norm_num [h1, h0'],
    fun t => by simp [h0], fun t => by norm_num [h1'], fun s t => ?_, fun s t => ?_⟩
  · show ite _ _ _ = ite _ _ _ + v
    split_ifs <;> simp [hp, hp']
  · show ite _ _ _ ∉ S
    split_ifs <;> simp [hS, hS']

/-- A translation that keeps `S` keeps periodic homotopy. -/
theorem add_const {w : ℂ} (h : IsPeriodicHomotopy S v g g') (hw : ∀ z, z + w ∈ S → z ∈ S) :
    IsPeriodicHomotopy S v (fun t => g t + w) fun t => g' t + w := by
  obtain ⟨G, hc, h0, h1, hp, hS⟩ := h
  exact ⟨fun p => G p + w, hc.add continuous_const, fun t => by simp [h0], fun t => by simp [h1],
    fun s t => by simp only [hp]; ring, fun s t hm => hS s t (hw _ hm)⟩

end IsPeriodicHomotopy

/-- Lattice translates of a lattice point are lattice points. -/
theorem add_mem_latticePts_iff {z : ℂ} (m n : ℤ) :
    z + (m + n * I) ∈ latticePts ↔ z ∈ latticePts := by
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨a - m, b - n, by push_cast; linear_combination h⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨a + m, b + n, by push_cast; ring⟩

end Manifold3.SeifertIsotopy

end
