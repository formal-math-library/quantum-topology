/-
Trees of ideal triangles: the shape of the universal cover of a triangulated surface.
-/
import Canon.Lemmas.Surface.IdealRealization.SimplyConnected

/-!
# Trees of ideal triangles

The universal cover of a surface with an ideal triangulation is glued from the lifts of the
faces, and the lifted faces form a tree: cutting the cover along a lifted edge disconnects it.
This file records that shape for a labelling `side : F → Fin 3 → E` of the sides of a family of
ideal triangles, which may be infinite, and proves the combinatorial facts used when a set that
meets finitely many lifted faces is pushed out of them one face at a time.

## Main definitions and statements

* `Surface.IsTreeLabelling side`: no label is used three times, and from every triangle `f₀` the
  triangles are ranked by their distance to `f₀` as in
  `Surface.IdealRealization.simplyConnectedSpace_of_rank`.
* `Surface.IdealRealization.sideSet side f k`: the side `k` of the triangle `f`, as a subset of
  the glued space.
* `Surface.IsTreeLabelling.ne_of_side_eq`: a triangle of a tree is not glued to itself.
* `Surface.IsTreeLabelling.eq_of_side_eq_of_side_eq`: two triangles of a tree have at most one
  common side.
* `Surface.IsTreeLabelling.exists_leaf`: a finite set of triangles which contains two triangles
  glued to each other and a third triangle has a member, other than these two, all of whose
  neighbours in the set lie across one and the same of its sides.

This file contains lemmas only; its definitions are auxiliary notions for them.
-/

open Set

namespace Surface

variable {F E : Type*}

/-- The labelling `side` of the sides of a family of ideal triangles makes the triangles a
*tree*: no label is used three times, and for every triangle `f₀` there is a rank `d`, vanishing
at `f₀` only, such that two triangles glued along a side have ranks that differ by one and a
triangle of positive rank has exactly one side glued to a triangle of smaller rank. -/
structure IsTreeLabelling (side : F → Fin 3 → E) : Prop where
  /-- No label is used three times. -/
  sideLeTwo : SideLeTwo side
  /-- The triangles are ranked by their distance to any given triangle. -/
  exists_rank : ∀ f₀ : F, ∃ d : F → ℕ, d f₀ = 0 ∧
    (∀ (f g : F) (k l : Fin 3), (f, k) ≠ (g, l) → side f k = side g l →
      d f = d g + 1 ∨ d g = d f + 1) ∧
    (∀ (f g g' : F) (k k' l l' : Fin 3), side f k = side g l → side f k' = side g' l' →
      d f = d g + 1 → d f = d g' + 1 → k = k') ∧
    (∀ f, d f ≠ 0 → ∃ (g : F) (k l : Fin 3), side f k = side g l ∧ d f = d g + 1) ∧
    (∀ f g, d f = 0 → d g = 0 → f = g)

/-- The side `k` of the triangle `f`, as a subset of the glued space: the image of the points of
the triangle whose barycentric coordinate `k + 2` vanishes. -/
def IdealRealization.sideSet (side : F → Fin 3 → E) (f : F) (k : Fin 3) :
    Set (IdealRealization side) :=
  IdealRealization.mk side f '' {x | (x : Fin 3 → ℝ) (k + 2) = 0}

namespace IsTreeLabelling

variable {side : F → Fin 3 → E}

/-- A triangle of a tree is not glued to itself: two different sides with the same label belong
to different triangles. -/
theorem ne_of_side_eq (h : IsTreeLabelling side) {f g : F} {k l : Fin 3}
    (hne : (f, k) ≠ (g, l)) (hs : side f k = side g l) : f ≠ g := by
  obtain ⟨d, -, hd, -, -, -⟩ := h.exists_rank f
  rintro rfl
  rcases hd f f k l hne hs with h1 | h1 <;> omega

/-- Two triangles of a tree have at most one common side. -/
theorem eq_of_side_eq_of_side_eq (h : IsTreeLabelling side) {f g : F} {k k' l l' : Fin 3}
    (hne : (f, k) ≠ (g, l)) (hs : side f k = side g l) (hs' : side f k' = side g l') :
    k = k' ∧ l = l' := by
  have hfg : f ≠ g := h.ne_of_side_eq hne hs
  obtain ⟨d, -, hd, hu, -, -⟩ := h.exists_rank f
  -- a third side with the same label is one of the two
  have key : ∀ {a b : F} {i i' j j' : Fin 3}, a ≠ b → side a i = side b j →
      side a i' = side b j' → i = i' → j = j' := by
    intro a b i i' j j' hab e e' hi
    subst hi
    rcases h.sideLeTwo (b, j) (a, i) (b, j') e.symm e' with h1 | h1 | h1
    · exact absurd (congrArg Prod.fst h1).symm hab
    · exact absurd (congrArg Prod.fst h1) hab
    · exact congrArg Prod.snd h1
  rcases hd f g k l hne hs with h1 | h1
  · have hk : k = k' := hu f g g k k' l l' hs hs' h1 h1
    exact ⟨hk, key hfg hs hs' hk⟩
  · have hl : l = l' := hu g f f l l' k k' hs.symm hs'.symm h1 h1
    exact ⟨key hfg.symm hs.symm hs'.symm hl, hl⟩

/-- **The leaf of a finite set of triangles of a tree.**  Let `𝒯` be a finite set of triangles
of a tree, and let `a` and `b` be two triangles glued to each other.  If `𝒯` has a member other
than `a` and `b`, then it has such a member `Δ` with a side `k₀` across which lie all the
neighbours of `Δ` that belong to `𝒯`: whenever the side `k'` of `Δ` is glued to a side of a
triangle of `𝒯`, `k' = k₀`. -/
theorem exists_leaf (h : IsTreeLabelling side) {𝒯 : Set F} (hfin : 𝒯.Finite) {a b : F}
    {k l : Fin 3} (hne : (a, k) ≠ (b, l)) (hs : side a k = side b l)
    (hthird : ∃ c ∈ 𝒯, c ≠ a ∧ c ≠ b) :
    ∃ Δ ∈ 𝒯, Δ ≠ a ∧ Δ ≠ b ∧ ∃ k₀ : Fin 3, ∀ (k' : Fin 3) (g : F) (l' : Fin 3),
      (Δ, k') ≠ (g, l') → side Δ k' = side g l' → g ∈ 𝒯 → k' = k₀ := by
  obtain ⟨d, hd0, hd, hu, he, h0⟩ := h.exists_rank a
  have hdb : d b = 1 := by
    rcases hd a b k l hne hs with h1 | h1 <;> omega
  set 𝒯' : Set F := 𝒯 \ {a, b} with h𝒯'
  have hfin' : 𝒯'.Finite := hfin.subset sdiff_subset
  have hne' : 𝒯'.Nonempty := by
    obtain ⟨c, hc, hca, hcb⟩ := hthird
    exact ⟨c, hc, by simp [hca, hcb]⟩
  obtain ⟨Δ, hΔ, hmax⟩ := Set.exists_max_image 𝒯' d hfin' hne'
  have hΔa : Δ ≠ a := fun e => hΔ.2 (by simp [e])
  have hΔb : Δ ≠ b := fun e => hΔ.2 (by simp [e])
  have hdΔ : d Δ ≠ 0 := fun e => hΔa (h0 Δ a e hd0)
  obtain ⟨g₀, k₀, l₀, hs₀, hd₀⟩ := he Δ hdΔ
  refine ⟨Δ, hΔ.1, hΔa, hΔb, k₀, fun k' g l' hne₁ hs₁ hg => ?_⟩
  rcases hd Δ g k' l' hne₁ hs₁ with h1 | h1
  · exact hu Δ g g₀ k' k₀ l' l₀ hs₁ hs₀ h1 hd₀
  · exfalso
    by_cases hga : g = a
    · rw [hga, hd0] at h1
      omega
    · by_cases hgb : g = b
      · rw [hgb, hdb] at h1
        omega
      · have := hmax g ⟨hg, by simp [hga, hgb]⟩
        omega

end IsTreeLabelling

end Surface
