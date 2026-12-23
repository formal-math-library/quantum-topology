/-
The turns of a spine under a tube.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidReduction
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TubeMap

/-!
# Turns under a tube

A tube is inserted at the corners before the first sides of its two discs.  When the sides of the
two discs are in a spine and are left out of the spine with the tube, the turns away from the
discs stay, and the edge of the tube takes the place of the two sides of each disc at its marked
point.

## Main results

* `IsNextIn.tube`: the turns away from the two corners.
* `IsNextIn.tube_into`, `IsNextIn.tube_out`: **the turns at the ends of the tube.**
-/

universe t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CombinatorialMapB StringNet

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {f g : F}

/-- The first side of the disc of an end of the tube. -/
def tubeCorner (base : {b : F → D // ∀ f, M.face (b f) = f}) (f g : F) (i : Bool) : D :=
  base.1 (bif i then g else f)

/-- The rotation at the ends of the tube. -/
theorem tubeMap_rot_corner (h : f ≠ g) (i : Bool) :
    (tubeMap M base h).rot (Sum.inl (tubeCorner base f g i)) = Sum.inr i ∧
      (tubeMap M base h).rot (Sum.inr i) = Sum.inl (M.rot (tubeCorner base f g i)) := by
  classical
  have hne := base_ne M base h
  cases i
  · exact ⟨chordRot_inl_left M hne, chordRot_inr_false M⟩
  · exact ⟨chordRot_inl_right M, chordRot_inr_true M hne⟩

/-- The rotation off the two corners. -/
theorem tubeMap_rot_inl (h : f ≠ g) {x : D} (hx : ∀ i, x ≠ tubeCorner base f g i) :
    (tubeMap M base h).rot (Sum.inl x) = Sum.inl (M.rot x) := by
  classical
  exact chordRot_inl_of_ne M (hx false) (hx true)

/-- Up to the next corner the rotation is the old one. -/
theorem tubeMap_iterate_rot (h : f ≠ g) (x : D) :
    ∀ {n : ℕ}, (∀ m < n, ∀ i, (⇑M.rot)^[m] x ≠ tubeCorner base f g i) →
      (⇑(tubeMap M base h).rot)^[n] (Sum.inl x) = Sum.inl ((⇑M.rot)^[n] x)
  | 0, _ => rfl
  | n + 1, hn => by
    rw [Function.iterate_succ_apply', tubeMap_iterate_rot h x fun m hm => hn m (by omega),
      tubeMap_rot_inl h (hn n (Nat.lt_succ_self n)), Function.iterate_succ_apply']

variable {Γ₀ : Set E} {Γ : Set (E ⊕ PUnit.{t + 1})}

/-- **A turn away from the two corners stays.** -/
theorem IsNextIn.tube {x y : D} (hxy : IsNextIn M Γ₀ x y) (h : f ≠ g)
    (hc : ∀ i, M.edge (tubeCorner base f g i) ∈ Γ₀) (hx : ∀ i, x ≠ tubeCorner base f g i)
    (hsub : ∀ e, Sum.inl e ∈ Γ → e ∈ Γ₀) :
    IsNextIn (tubeMap M base h) Γ (Sum.inl x) (Sum.inl y) := by
  obtain ⟨n, hn, hoff⟩ := hxy
  have hne : ∀ m < n + 1, ∀ i, (⇑M.rot)^[m] x ≠ tubeCorner base f g i := fun m hm i => by
    rcases m with _ | m
    · exact hx i
    · exact fun e => hoff m (by omega) (e ▸ hc i)
  refine ⟨n, by rw [tubeMap_iterate_rot h x hne, hn], fun m hm he => hoff m hm (hsub _ ?_)⟩
  rw [tubeMap_iterate_rot h x fun m' hm' => hne m' (by omega)] at he
  exact he

/-- **The turn to the side before an end of the tube turns into the tube.** -/
theorem IsNextIn.tube_into {x : D} {i : Bool} (hxy : IsNextIn M Γ₀ x (tubeCorner base f g i))
    (h : f ≠ g) (hc : ∀ i, M.edge (tubeCorner base f g i) ∈ Γ₀)
    (hx : ∀ i, x ≠ tubeCorner base f g i) (hsub : ∀ e, Sum.inl e ∈ Γ → e ∈ Γ₀)
    (hi : Sum.inl (M.edge (tubeCorner base f g i)) ∉ Γ) :
    IsNextIn (tubeMap M base h) Γ (Sum.inl x) (Sum.inr i) := by
  obtain ⟨n, hn, hoff⟩ := hxy
  have hne : ∀ m < n + 1, ∀ i, (⇑M.rot)^[m] x ≠ tubeCorner base f g i := fun m hm i => by
    rcases m with _ | m
    · exact hx i
    · exact fun e => hoff m (by omega) (e ▸ hc i)
  refine ⟨n + 1, ?_, fun m hm he => ?_⟩
  · rw [Function.iterate_succ_apply', tubeMap_iterate_rot h x hne, hn]
    exact (tubeMap_rot_corner h i).1
  · rw [tubeMap_iterate_rot h x fun m' hm' => hne m' (by omega)] at he
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
    · exact hoff m hm (hsub _ he)
    · exact hi (by rw [← hn]; exact he)

/-- **The tube turns to what follows the side after its end.** -/
theorem IsNextIn.tube_out {y : D} {i : Bool}
    (hxy : IsNextIn M Γ₀ (M.rot (tubeCorner base f g i)) y) (h : f ≠ g)
    (hc : ∀ i, M.edge (tubeCorner base f g i) ∈ Γ₀)
    (hx : ∀ i', M.rot (tubeCorner base f g i) ≠ tubeCorner base f g i')
    (hsub : ∀ e, Sum.inl e ∈ Γ → e ∈ Γ₀)
    (hi : Sum.inl (M.edge (M.rot (tubeCorner base f g i))) ∉ Γ) :
    IsNextIn (tubeMap M base h) Γ (Sum.inr i) (Sum.inl y) := by
  obtain ⟨n, hn, hoff⟩ := hxy
  set x := M.rot (tubeCorner base f g i)
  have hne : ∀ m < n + 1, ∀ i, (⇑M.rot)^[m] x ≠ tubeCorner base f g i := fun m hm i => by
    rcases m with _ | m
    · exact hx i
    · exact fun e => hoff m (by omega) (e ▸ hc i)
  refine ⟨n + 1, ?_, fun m hm he => ?_⟩
  · rw [Function.iterate_succ_apply, (tubeMap_rot_corner h i).2, tubeMap_iterate_rot h x hne, hn]
  · rw [Function.iterate_succ_apply, (tubeMap_rot_corner h i).2,
      tubeMap_iterate_rot h x fun m' hm' => hne m' (by omega)] at he
    rcases m with _ | m
    · exact hi he
    · exact hoff m (by omega) (hsub _ he)

end ShortProofs.TuraevViroExtended

end
