/-
Pieces of a curve in a part of a framed level, and their windings.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.PartPieces
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Returns

/-!
# Thinness of returns

A return is thin in a part when its crossings of the strips of the part, read from the sides and
the heights of their ends, turn at most once. In the lifted coordinates such a crossing is a piece
of the part, and its turn is the winding of the piece.

## Main definitions

* `Manifold3.SeifertIsotopy.LevelFrame.IsPartTurn`
* `Manifold3.SeifertIsotopy.IsThinIn`

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.IsReturn.isPiece_passage`
* `Manifold3.SeifertIsotopy.LevelFrame.IsReturn.isThinIn`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type*} [TopologicalSpace M]

/-- Between its ends `a`, `b` the lifted curve `c` has only pieces of winding at most one in the
strips of the part `i`. -/
def IsThinIn (α β : Fin 3 → ℤ) (i : Fin 3) (c : ℝ → ℂ) (a b : ℝ) : Prop :=
  ∀ k : ℤ, stripPart k = i → ∀ t₁ t₂, a < t₁ → t₁ < t₂ → t₂ < b →
    (∀ t ∈ Ioo t₁ t₂, (c t).re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2)) →
    ∀ x₁ x₂ : ℤ, (x₁ = 0 ∨ x₁ = 1) → (x₂ = 0 ∨ x₂ = 1) → (c t₁).re = (k + x₁) / 2 →
      (c t₂).re = (k + x₂) / 2 →
        |α i * (x₂ - x₁) + β i * (⌊(c t₂).im⌋ - ⌊(c t₁).im⌋)| ≤ 1

namespace LevelFrame

variable {L A A' D D' : Set M} {α β : Fin 3 → ℤ} (F : LevelFrame L A A' D D' α β)

/-- A turn of the part `i` as in the field `part_winding`. -/
def IsPartTurn (i : Fin 3) (W : M → Circle) : Prop :=
  ContinuousOn W (F.part i) ∧ (∀ x ∈ F.part i ∩ D', W x = 1) ∧
    ∀ k : ℤ, stripPart k = i → ∃ ℓ : ℂ → ℝ, ContinuousOn ℓ (spotStrip k \ spots) ∧
      (∀ z ∈ spotStrip k \ spots, W (F.chart z) = Circle.exp (2 * π * ℓ z)) ∧
      ∀ z ∉ spots, (z.re = k / 2 → ℓ z = (β i * ⌊z.im⌋ : ℤ)) ∧
        (z.re = (k + 1) / 2 → ℓ z = (α i + β i * ⌊z.im⌋ : ℤ))

theorem exists_isPartTurn {i : Fin 3} (hi : i ≠ 0) : ∃ W, F.IsPartTurn i W :=
  F.part_winding i hi

/-- A passage of a return across a strip of the part, or back to the side it came from, is a piece
there, and its turn is read from the sides and the heights of its ends. -/
theorem IsReturn.isPiece_passage {F : LevelFrame L A A' D D' α β} {γ : ℝ → M} {a b : ℝ}
    {c : ℝ → ℂ} (h : F.IsReturn γ a b c) {i : Fin 3} {W : M → Circle} (hW : F.IsPartTurn i W)
    {k : ℤ} (hk : stripPart k = i) {t₁ t₂ : ℝ} (ha : a < t₁) (hlt : t₁ < t₂) (hb : t₂ < b)
    (hin : ∀ t ∈ Ioo t₁ t₂, (c t).re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2)) {x₁ x₂ : ℤ}
    (hx₁ : x₁ = 0 ∨ x₁ = 1) (hx₂ : x₂ = 0 ∨ x₂ = 1) (he₁ : (c t₁).re = (k + x₁) / 2)
    (he₂ : (c t₂).re = (k + x₂) / 2) :
    F.IsPiece γ i t₁ t₂ ∧
      HasWinding W γ t₁ t₂ (α i * (x₂ - x₁) + β i * (⌊(c t₂).im⌋ - ⌊(c t₁).im⌋)) := by
  obtain ⟨ℓ, hℓ, hWℓ, hends⟩ := hW.2.2 k hk
  have hsub : ∀ t ∈ Icc t₁ t₂, t ∈ Ioo a b := fun t ht =>
    ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have hbox : ∀ {x : ℤ}, (x = 0 ∨ x = 1) →
      ((k : ℝ) + x) / 2 ∈ Icc ((k : ℝ) / 2) ((k + 1) / 2) := fun hx => by
    rcases hx with rfl | rfl <;> push_cast <;> constructor <;> linarith
  have hstrip : ∀ t ∈ Icc t₁ t₂, c t ∈ spotStrip k \ spots := by
    intro t ht
    refine ⟨?_, (h.lift t (hsub t ht)).1⟩
    rcases ht.1.eq_or_lt with rfl | h1
    · show (c _).re ∈ Icc _ _
      rw [he₁]
      exact hbox hx₁
    rcases ht.2.eq_or_lt with rfl | h2
    · show (c _).re ∈ Icc _ _
      rw [he₂]
      exact hbox hx₂
    · exact Ioo_subset_Icc_self (hin t ⟨h1, h2⟩)
  have hmem : ∀ t ∈ Icc t₁ t₂, γ t ∈ F.part i ∩ L := fun t ht => by
    rw [← (h.lift t (hsub t ht)).2, ← hk]
    exact ⟨F.image_strip k (mem_image_of_mem _ (hstrip t ht)),
      (F.chart_mem (hstrip t ht).2).1⟩
  have hD' : ∀ {t}, t ∈ Icc t₁ t₂ → (γ t ∈ D' ↔ ∃ j : ℤ, (c t).re = j / 2) := fun {t} ht => by
    rw [← (h.lift t (hsub t ht)).2, F.chart_mem_dividing _ (hstrip t ht).2]
  have hedge : ∀ {t} {x : ℤ}, t ∈ Icc t₁ t₂ → (x = 0 ∨ x = 1) → (c t).re = ((k : ℝ) + x) / 2 →
      ℓ (c t) = (α i * x + β i * ⌊(c t).im⌋ : ℤ) := by
    intro t x ht hx hre
    rcases hx with rfl | rfl
    · rw [(hends _ (hstrip t ht).2).1 (by simpa using hre)]
      simp
    · rw [(hends _ (hstrip t ht).2).2 (by simpa using hre)]
      simp
  have h₁ : t₁ ∈ Icc t₁ t₂ := left_mem_Icc.2 hlt.le
  have h₂ : t₂ ∈ Icc t₁ t₂ := right_mem_Icc.2 hlt.le
  have hcc : ContinuousOn c (Icc t₁ t₂) :=
    h.continuousOn.mono fun t ht => Ioo_subset_Icc_self (hsub t ht)
  have hcγ : ContinuousOn γ (Icc t₁ t₂) := fun t ht =>
    ((F.continuousAt_chart (hstrip t ht).2).comp_continuousWithinAt (hcc t ht)).congr
      (fun y hy => ((h.lift y (hsub y hy)).2).symm) ((h.lift t (hsub t ht)).2).symm
  refine ⟨⟨hlt, hcγ, hmem, (hD' h₁).2 ⟨k + x₁, by push_cast; exact he₁⟩,
    (hD' h₂).2 ⟨k + x₂, by push_cast; exact he₂⟩, fun t ht hd => ?_⟩,
    ⟨fun t => ℓ (c t), hℓ.comp (h.continuousOn.mono fun t ht => Ioo_subset_Icc_self (hsub t ht))
      hstrip, fun t ht => by rw [← hWℓ _ (hstrip t ht), (h.lift t (hsub t ht)).2], ?_⟩⟩
  · obtain ⟨j, hj⟩ := (hD' (Ioo_subset_Icc_self ht)).1 hd
    have := hin t ht
    rw [hj] at this
    have e1 : k < j := by exact_mod_cast (show (k : ℝ) < j by linarith [this.1])
    have e2 : j < k + 1 := by exact_mod_cast (show (j : ℝ) < k + 1 by linarith [this.2])
    omega
  · show ℓ (c t₂) - ℓ (c t₁) = _
    rw [hedge h₁ hx₁ he₁, hedge h₂ hx₂ he₂]
    push_cast
    ring

/-- **Thinness from pieces.** If every piece of a return in the part `i` turns at most once, the
return is thin there. -/
theorem IsReturn.isThinIn {F : LevelFrame L A A' D D' α β} {γ : ℝ → M} {a b : ℝ} {c : ℝ → ℂ}
    (h : F.IsReturn γ a b c) {i : Fin 3} {W : M → Circle} (hW : F.IsPartTurn i W)
    (hpiece : ∀ t₁ t₂, a < t₁ → t₂ < b → F.IsPiece γ i t₁ t₂ →
      ∀ k : ℤ, HasWinding W γ t₁ t₂ k → |k| ≤ 1) : IsThinIn α β i c a b := by
  intro k hk t₁ t₂ ha hlt hb hin x₁ x₂ hx₁ hx₂ he₁ he₂
  obtain ⟨hp, hw⟩ := h.isPiece_passage hW hk ha hlt hb hin hx₁ hx₂ he₁ he₂
  exact hpiece t₁ t₂ ha hb hp _ hw

end LevelFrame

end Manifold3.SeifertIsotopy
