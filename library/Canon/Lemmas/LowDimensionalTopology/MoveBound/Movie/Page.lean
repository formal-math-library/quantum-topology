/-
One page of a movie: pairings of points on a line without crossings.
-/
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Logic.Equiv.Basic

/-!
# Pages

A page pairs points on a line without crossings, fixed points being inactive. The property does
not see deletions of chords or cyclic changes of the order, and a block of chords may be put
anywhere. This gives the page of a merge of two partners of a point.

## Main definitions

* `LowDimensionalTopology.Movie.IsPage`: an involution without crossings.

## Main results

* `LowDimensionalTopology.Movie.IsPage.between`
* `LowDimensionalTopology.Movie.IsPage.comap_cyclic`
* `LowDimensionalTopology.Movie.IsPage.comap_block`
* `LowDimensionalTopology.Movie.IsPage.mapsTo_Ioo`
* `LowDimensionalTopology.Movie.IsPage.merge_left`
* `LowDimensionalTopology.Movie.IsPage.merge_right`
-/

open Set Function

namespace LowDimensionalTopology.Movie

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- An involution whose pairs do not interlace; a fixed point is inactive. -/
structure IsPage (f : α → α) : Prop where
  /-- The pairing is symmetric. -/
  involutive : Involutive f
  /-- No two pairs interlace. -/
  noncrossing : ∀ x y, x < y → y < f x → f x < f y → False

variable {f : α → α} {g : β → β}

/-- A point under a chord has its partner there. -/
theorem IsPage.between (hf : IsPage f) {x y : α} (h₁ : x < y) (h₂ : y < f x) :
    x < f y ∧ f y < f x := by
  have hne : ∀ {a b : α}, f a = f b → a = b := fun h => hf.involutive.injective h
  refine ⟨?_, ?_⟩
  · rcases lt_trichotomy (f y) x with h | h | h
    · exact (hf.noncrossing (f y) x h (by rwa [hf.involutive]) (by rwa [hf.involutive])).elim
    · exact absurd (hf.involutive y ▸ congrArg f h) h₂.ne
    · exact h
  · rcases lt_trichotomy (f y) (f x) with h | h | h
    · exact h
    · exact absurd (hne h) h₁.ne'
    · exact (hf.noncrossing x y h₁ h₂ h).elim

/-- The points under a chord are paired among themselves. -/
theorem IsPage.mapsTo_Ioo (hf : IsPage f) {x y : α} (h : f x = y ∨ f y = x) :
    MapsTo f (Ioo x y) (Ioo x y) := by
  have hxy : f x = y := h.elim id fun h => by rw [← h, hf.involutive]
  subst hxy
  exact fun z hz => hf.between hz.1 hz.2

/-- **A page read in a rotated order is a page**: an upper part `U` of the line is put first. -/
theorem IsPage.comap_cyclic (hf : IsPage f) {φ : β → α} (hinj : Injective φ) {U : Set β}
    (hU : IsUpperSet U) (hmono : ∀ x y, x < y → (x ∈ U ↔ y ∈ U) → φ x < φ y)
    (hwrap : ∀ x y, x ∉ U → y ∈ U → φ y < φ x) (hg : ∀ x, φ (g x) = f (φ x)) : IsPage g where
  involutive x := hinj (by rw [hg, hg, hf.involutive])
  noncrossing x y h₁ h₂ h₃ := by
    have hfx : f (φ x) = φ (g x) := (hg x).symm
    have hfy : f (φ y) = φ (g y) := (hg y).symm
    have hfgx : f (φ (g x)) = φ x := by rw [← hfx, hf.involutive]
    have hfgy : f (φ (g y)) = φ y := by rw [← hfy, hf.involutive]
    have up : ∀ {a b}, a < b → a ∈ U → b ∈ U := fun h ha => hU h.le ha
    by_cases hb : x ∈ U
    · have hy := up h₁ hb
      have hx' := up h₂ hy
      exact hf.noncrossing (φ x) (φ y) (hmono _ _ h₁ (by tauto))
        (hfx ▸ hmono _ _ h₂ (by tauto))
        (by rw [hfx, hfy]; exact hmono _ _ h₃ (by have := up h₃ hx'; tauto))
    by_cases hb₂ : y ∈ U
    · have hx' := up h₂ hb₂
      have hy' := up h₃ hx'
      exact hf.noncrossing (φ y) (φ (g x)) (hmono _ _ h₂ (by tauto))
        (by rw [hfy]; exact hmono _ _ h₃ (by tauto)) (by rw [hfy, hfgx]; exact hwrap _ _ hb hy')
    by_cases hb₃ : g x ∈ U
    · exact hf.noncrossing (φ (g x)) (φ (g y)) (hmono _ _ h₃ (by have := up h₃ hb₃; tauto))
        (by rw [hfgx]; exact hwrap _ _ hb (up h₃ hb₃))
        (by rw [hfgx, hfgy]; exact hmono _ _ h₁ (by tauto))
    by_cases hb₄ : g y ∈ U
    · exact hf.noncrossing (φ (g y)) (φ x) (hwrap _ _ hb hb₄)
        (by rw [hfgy]; exact hmono _ _ h₁ (by tauto))
        (by rw [hfgy, hfx]; exact hmono _ _ h₂ (by tauto))
    exact hf.noncrossing (φ x) (φ y) (hmono _ _ h₁ (by tauto))
      (hfx ▸ hmono _ _ h₂ (by tauto)) (by rw [hfx, hfy]; exact hmono _ _ h₃ (by tauto))

/-- **A block of chords put in another place.** The points of a set `B` closed under the pairing
are an interval of the new line in their old order, and so are the other points in theirs. -/
theorem IsPage.comap_block (hf : IsPage f) {φ : β → α} (hinj : Injective φ) {B : Set α}
    (hB : MapsTo f B B) (hconn : (φ ⁻¹' B).OrdConnected)
    (hmono : ∀ x y, x < y → (φ x ∈ B ↔ φ y ∈ B) → φ x < φ y)
    (hg : ∀ x, φ (g x) = f (φ x)) : IsPage g where
  involutive x := hinj (by rw [hg, hg, hf.involutive])
  noncrossing x y h₁ h₂ h₃ := by
    have hinv : ∀ z, φ (g z) ∈ B ↔ φ z ∈ B := fun z => by
      rw [hg]
      exact ⟨fun h => hf.involutive (φ z) ▸ hB h, fun h => hB h⟩
    have hxy : φ x ∈ B ↔ φ y ∈ B :=
      ⟨fun h => hconn.out h ((hinv x).2 h) ⟨h₁.le, h₂.le⟩,
        fun h => (hinv x).1 (hconn.out h ((hinv y).2 h) ⟨h₂.le, h₃.le⟩)⟩
    exact hf.noncrossing (φ x) (φ y) (hmono _ _ h₁ hxy)
      (hg x ▸ hmono _ _ h₂ (hxy.symm.trans (hinv x).symm))
      (by rw [← hg, ← hg]; exact hmono _ _ h₃ (((hinv x).trans hxy).trans (hinv y).symm))

/-- **The page of a merge on which the point is paired with its left partner.** The points `p`
and `s₁` go, and the block between them moves to any place on the line. -/
theorem IsPage.merge_left (hf : IsPage f) {p s₁ : α} (hp : f p = s₁) {φ : β → α}
    (hinj : Injective φ) (hconn : (φ ⁻¹' Ioo s₁ p).OrdConnected)
    (hmono : ∀ x y, x < y → (φ x ∈ Ioo s₁ p ↔ φ y ∈ Ioo s₁ p) → φ x < φ y)
    (hg : ∀ x, φ (g x) = f (φ x)) : IsPage g :=
  hf.comap_block hinj (hf.mapsTo_Ioo (.inr hp)) hconn hmono hg

/-- **The page of a merge on which the point is paired with its right partner.** The point that
stays has the old chord of the left partner `s₁`: the new line is read with `s₁` in the place
of the right partner `s₂`. -/
theorem IsPage.merge_right (hf : IsPage f) {p s₁ s₂ : α} (hp : f p = s₂) {φ : β → α}
    (hinj : Injective φ) (hconn : (Equiv.swap s₁ s₂ ∘ φ ⁻¹' Ioo p s₂).OrdConnected)
    (hmono : ∀ x y, x < y → (Equiv.swap s₁ s₂ (φ x) ∈ Ioo p s₂ ↔
      Equiv.swap s₁ s₂ (φ y) ∈ Ioo p s₂) → Equiv.swap s₁ s₂ (φ x) < Equiv.swap s₁ s₂ (φ y))
    (hg : ∀ x, φ (g x) = Equiv.swap s₁ s₂ (f (Equiv.swap s₁ s₂ (φ x)))) : IsPage g :=
  hf.comap_block ((Equiv.injective _).comp hinj) (hf.mapsTo_Ioo (.inl hp)) hconn hmono
    fun x => by simp [hg]

end LowDimensionalTopology.Movie
