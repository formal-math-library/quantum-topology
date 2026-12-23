/-
The slots of pieces with given ends, in either direction.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertIsotopy.ReturnSlots.BandSlots

/-!
# Slots of pieces with ends

Let the pieces of a band be given by their two ends among the points of the circle, each with a
winding that is that of the band or its negative, as it runs. Turned to run from the left or from
below they fill three blocks.

## Main results

* `Manifold3.SeifertIsotopy.IsBandChords.exists_end_slots`
-/

open Function

namespace Manifold3.SeifertIsotopy

/-- A choice of direction for each of the pieces keeps the ends apart. -/
private theorem bijective_choice {ι P : Type*} {f g s t : P → ι}
    (hfg : Bijective (Sum.elim f g))
    (hor : ∀ p, (s p = f p ∧ t p = g p) ∨ (s p = g p ∧ t p = f p)) :
    Bijective (Sum.elim s t) := by
  classical
  let π : P ⊕ P → P ⊕ P := fun x =>
    x.elim (fun p => if s p = f p then .inl p else .inr p)
      fun p => if s p = f p then .inr p else .inl p
  have hne : ∀ p, f p ≠ g p := fun p e => Sum.inl_ne_inr (hfg.injective (a₁ := .inl p)
    (a₂ := .inr p) e)
  have hπ : ∀ x, π (π x) = x := by
    rintro (p | p) <;> by_cases h : s p = f p <;> simp [π, h]
  have e : Sum.elim s t = Sum.elim f g ∘ π := by
    funext x
    rcases x with p | p <;> rcases hor p with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
      simp [π, h, h', (hne p).symm]
  rw [e]
  exact hfg.comp (Involutive.bijective hπ)

/-- **The slots of pieces with ends.** -/
theorem IsBandChords.exists_end_slots {A : Set (ℝ × ℝ)} {C : Bool → Set (ℝ × ℝ)}
    (h : IsBandChords A C) {ι P : Type*} [Fintype ι] [Fintype P] {φ : ι → ℝ}
    (hφ : Injective fun x => Int.fract (φ x)) {f g : P → ι} (hfg : Bijective (Sum.elim f g))
    {α β : ℤ} {z : P → ℤ}
    (hp : ∀ p, ∃ x y a b, IsBandPiece A C x y a b ∧
      (((∃ n : ℤ, φ (f p) = a + n) ∧ (∃ n : ℤ, φ (g p) = b + n) ∧ z p = α * x + β * y) ∨
        ((∃ n : ℤ, φ (g p) = a + n) ∧ (∃ n : ℤ, φ (f p) = b + n) ∧ z p = -(α * x + β * y)))) :
    ∃ (s t : P → ι) (x y : P → ℤ) (c : ℝ) (j : ℤ) (m₀ m₁ m₂ : ℕ), Bijective (Sum.elim s t) ∧
      (∀ p, (s p = f p ∧ t p = g p ∧ z p = α * x p + β * y p) ∨
        (s p = g p ∧ t p = f p ∧ z p = -(α * x p + β * y p))) ∧
      (Injective fun i => Int.fract (φ i - c)) ∧ m₀ + m₁ + m₂ = Fintype.card P ∧
      ∀ p, ∃ o m i : ℕ, i < m ∧ circleSlot φ c (s p) = o + i ∧
        circleSlot φ c (t p) + i + 1 = Fintype.card P + o + m ∧
        (o = 0 ∧ m = m₀ ∧ x p = 1 ∧ y p = j ∨ o = m₀ ∧ m = m₁ ∧ x p = 1 ∧ y p = j + 1 ∨
          o = m₀ + m₁ ∧ m = m₂ ∧ x p = 0 ∧ y p = 1) := by
  choose x y a b hpiece hends using hp
  have hst : ∀ p, ∃ s t : ι, ((s = f p ∧ t = g p ∧ z p = α * x p + β * y p) ∨
      (s = g p ∧ t = f p ∧ z p = -(α * x p + β * y p))) ∧
      (∃ n : ℤ, φ s = a p + n) ∧ ∃ n : ℤ, φ t = b p + n := fun p => by
    rcases hends p with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
    exacts [⟨_, _, .inl ⟨rfl, rfl, h₃⟩, h₁, h₂⟩, ⟨_, _, .inr ⟨rfl, rfl, h₃⟩, h₁, h₂⟩]
  choose s t hor ha hb using hst
  have hbij := bijective_choice hfg fun p => (hor p).imp (fun e => ⟨e.1, e.2.1⟩)
    fun e => ⟨e.1, e.2.1⟩
  obtain ⟨c, j, m₀, m₁, m₂, hc, hm, hslot⟩ := h.exists_piece_slots hφ hbij ha hb hpiece
  exact ⟨s, t, x, y, c, j, m₀, m₁, m₂, hbij, hor, hc, hm, hslot⟩

end Manifold3.SeifertIsotopy
