/-
Lightest surfaces with the fewest polygons that are no bigons.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Connected
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Quads
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Stacks

/-!
# Tight surfaces

A tight surface is a lightest connected one with the fewest flags away from bigons among the
surfaces as light as itself.  On the rim of a knot every surface of discs and spheres has a tight
one at most as heavy; the second measure breaks the ties when parallel discs are exchanged.

## Main definitions

* `LowDimensionalTopology.Matching.Sheet.IsTight`.

## Main results

* `LowDimensionalTopology.Matching.Sheet.exists_isTight`.
-/

namespace LowDimensionalTopology.Matching.Sheet

variable {n : ℕ} {R : Rim n} [NeZero n]

/-- Lightest, connected, and with the fewest flags away from bigons among its weight. -/
structure IsTight (S : Sheet R) : Prop where
  /-- It is lightest. -/
  isMinimal : S.IsMinimal
  /-- It is connected. -/
  isConnected : S.IsConnected
  /-- As light surfaces have at least as many flags away from bigons. -/
  saddle_le : ∀ S' : Sheet R, S'.IsSpherical → S'.weight = S.weight →
    Nat.card S.Saddle ≤ Nat.card S'.Saddle

/-- A tight surface has no chord inside a gap. -/
theorem IsTight.noGapChord {S : Sheet R} (h : S.IsTight) : S.NoGapChord := fun k x hx e => by
  obtain ⟨j, hj⟩ := site_eq_inl_iff.1 e
  exact h.isMinimal.mate_inl_ne (g := x.1) (i := x.2) hx j hj

/-- A tight surface is a disc. -/
theorem IsTight.eulerChar_eq_one {S : Sheet R} (h : S.IsTight) :
    FlagSurface.eulerChar S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts) = 1 :=
  S.eulerChar_eq_one h.isMinimal.1 h.isConnected

/-- **A tight surface exists**, no heavier than a given surface of discs and spheres. -/
theorem exists_isTight (hR : R.IsKnot) {S₀ : Sheet R} (h₀ : S₀.IsSpherical) :
    ∃ S : Sheet R, S.IsTight ∧ S.weight ≤ S₀.weight := by
  classical
  obtain ⟨S₁, h₁⟩ := exists_isMinimal ⟨S₀, h₀⟩
  have hex : ∃ k, ∃ S : Sheet R, S.IsMinimal ∧ Nat.card S.Saddle = k := ⟨_, S₁, h₁, rfl⟩
  obtain ⟨S, hS, hcard⟩ := Nat.find_spec hex
  refine ⟨S, ⟨hS, hS.isConnected hR, fun S' hS' hw => hcard ▸ Nat.find_min' hex
    ⟨S', ⟨hS', fun S'' h => hw ▸ hS.2 S'' h⟩, rfl⟩⟩, hS.2 S₀ h₀⟩

end LowDimensionalTopology.Matching.Sheet
