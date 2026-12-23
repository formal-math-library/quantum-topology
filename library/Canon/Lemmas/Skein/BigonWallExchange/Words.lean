/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonRightRelators
import Canon.Lemmas.Skein.BigonWallArc.Words
import Canon.Lemmas.Skein.BigonWallExchange.Form
import Canon.Lemmas.Skein.Wall.StrandZone

/-!
# The words of an exchange of states at a wall of the strip

In an exchange of states at a wall of the strip `[0, 1] × ℝ` the first two tangles have two
strands which end on the wall, at two consecutive ends, and the third tangle has a cap instead.
Let `(c₁, a₁)` be a parametrisation of the first tangle with standard strands
(`Skein.KRel.IsStrandParam`) and `(c₃, a₃)` a parametrisation of the third tangle whose ends
are the ends of `(c₁, a₁)` other than the two ends of the strands.  Then the word of the states
of the first tangle on the wall of the picture is the word of the third with the states of the
two ends of the strands inserted at one place, the lower end first; the word of the second
tangle is the same with these two states exchanged; and the words on the other wall are equal.

## Main statements

* `Skein.KRel.IsStrandParam.upper_end`, `Skein.KRel.IsStrandParam.lower_end`: the middle points
  of the two ends of the strands.
* `Skein.Bigon.exists_ends_insert_two`: the lists of the ends on the two walls of two systems
  of arcs, the second of which has the ends of the first and two more ends on one wall.
* `Skein.Bigon.exists_words_insert_two`: the words of the states along these lists.
* `Skein.Bigon.exists_words_exchange`: the words of an exchange of states, at either wall.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

namespace KRel.IsStrandParam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {ju jl : Fin m} {eu el : Bool}
  {μu μl : ℝ}

/-- The middle point of the end of the upper strand of a parametrisation with standard strands:
the point over `(0, -1)` at the height `1` of the picture. -/
theorem upper_end (h : IsStrandParam o ψ f c a ju jl eu el μu μl) :
    a ju (endParam eu, 0) = (ψ (halfPlanePt 0 (-1)), f 1) := by
  have h1 := h.upper' (x := 0) ⟨le_rfl, by norm_num⟩ (s := 0) ⟨by norm_num, by norm_num⟩
  rw [zero_div, fromEnd_zero, upperStrand_apply] at h1
  rw [h1, sub_zero, Real.smoothTransition.one_of_one_le le_rfl, zero_div, add_zero]

/-- The middle point of the end of the lower strand of a parametrisation with standard strands:
the point over `(0, 1)` at the height `0` of the picture. -/
theorem lower_end (h : IsStrandParam o ψ f c a ju jl eu el μu μl) :
    a jl (endParam el, 0) = (ψ (halfPlanePt 0 1), f 0) := by
  have h1 := h.lower' (x := 0) ⟨le_rfl, by norm_num⟩ (s := 0) ⟨by norm_num, by norm_num⟩
  rw [zero_div, fromEnd_zero, lowerStrand_apply] at h1
  rw [h1, zero_div]

end KRel.IsStrandParam

namespace Bigon

open KRel

variable {n₁ m₁ n₃ m₃ : ℕ} {c₁ : Fin n₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a₁ : Fin m₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {c₃ : Fin n₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a₃ : Fin m₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-! ### Two more ends on one wall -/

/-- **The ends of a system of arcs with the ends of another system and two more ends on the
wall `x = e`.**  Let `l`, `l'` be the lists of the ends on the wall `x = e` of the arcs `a₃` and
of the arcs `a₁`, in increasing order of height, and `l₀`, `l₀'` the lists of their ends on
another wall `x = e'`.  Let the ends of `a₁` be the images under `g` of the ends of `a₃`, with
the same middle points, and two more ends `v`, `u` on the wall `x = e`, the end `v` below the
end `u`, at heights from `h₀` to `h₁`; let every end of `a₃` on this wall be below `h₀` or above
`h₁`.  Then `l'` is the image of `l` with `v`, `u` inserted at one place, before which the ends
of `l` are below `h₀` and after which they are above `h₁`, and `l₀'` is the image of `l₀`. -/
theorem exists_ends_insert_two {e e' : ℝ} (hee' : e ≠ e') {l l₀ : List (Fin m₃ × Bool)}
    {l' l₀' : List (Fin m₁ × Bool)}
    (hl : ∀ x, x ∈ l ↔ ((a₃ x.1 (endParam x.2, 0)).1.1 : ℝ) = e)
    (hl' : ∀ x, x ∈ l' ↔ ((a₁ x.1 (endParam x.2, 0)).1.1 : ℝ) = e)
    (hl₀ : ∀ x, x ∈ l₀ ↔ ((a₃ x.1 (endParam x.2, 0)).1.1 : ℝ) = e')
    (hl₀' : ∀ x, x ∈ l₀' ↔ ((a₁ x.1 (endParam x.2, 0)).1.1 : ℝ) = e')
    (hp : l.Pairwise fun x y => endHeight a₃ x < endHeight a₃ y)
    (hp' : l'.Pairwise fun x y => endHeight a₁ x < endHeight a₁ y)
    (hp₀ : l₀.Pairwise fun x y => endHeight a₃ x < endHeight a₃ y)
    (hp₀' : l₀'.Pairwise fun x y => endHeight a₁ x < endHeight a₁ y)
    {g : Fin m₃ × Bool → Fin m₁ × Bool}
    (hg : ∀ x, a₁ (g x).1 (endParam (g x).2, 0) = a₃ x.1 (endParam x.2, 0))
    {u v : Fin m₁ × Bool} (hsurj : ∀ y, y ≠ u → y ≠ v → ∃ x, g x = y)
    (hu : ((a₁ u.1 (endParam u.2, 0)).1.1 : ℝ) = e)
    (hv : ((a₁ v.1 (endParam v.2, 0)).1.1 : ℝ) = e) {h₀ h₁ : ℝ} (hv₀ : h₀ ≤ endHeight a₁ v)
    (hvu : endHeight a₁ v < endHeight a₁ u) (hu₁ : endHeight a₁ u ≤ h₁)
    (hgap : ∀ x ∈ l, endHeight a₃ x < h₀ ∨ h₁ < endHeight a₃ x) :
    ∃ k ≤ l.length, l' = (l.take k).map g ++ v :: u :: (l.drop k).map g ∧ l₀' = l₀.map g ∧
      (∀ x ∈ l.take k, endHeight a₃ x < h₀) ∧ ∀ x ∈ l.drop k, h₁ < endHeight a₃ x := by
  have hgw : ∀ x, ((a₁ (g x).1 (endParam (g x).2, 0)).1.1 : ℝ) =
      ((a₃ x.1 (endParam x.2, 0)).1.1 : ℝ) := fun x => by rw [hg x]
  have hgh : ∀ x, endHeight a₁ (g x) = endHeight a₃ x := fun x => congrArg Prod.snd (hg x)
  -- the ends on the wall of the two ends
  have hmem : ∀ y, y ∈ l' ↔ y = v ∨ y = u ∨ ∃ x ∈ l, g x = y := by
    intro y
    constructor
    · intro hy
      by_cases hyv : y = v
      · exact Or.inl hyv
      by_cases hyu : y = u
      · exact Or.inr (Or.inl hyu)
      obtain ⟨x, rfl⟩ := hsurj y hyu hyv
      exact Or.inr (Or.inr ⟨x, (hl x).2 ((hgw x).symm.trans ((hl' _).1 hy)), rfl⟩)
    · rintro (rfl | rfl | ⟨x, hx, rfl⟩)
      · exact (hl' _).2 hv
      · exact (hl' _).2 hu
      · exact (hl' _).2 ((hgw x).trans ((hl x).1 hx))
  obtain ⟨k, hk, hb, ha⟩ := exists_eq_insert_of_pairwise hp hp' (fun x _ => hgh x) hmem hvu
    fun x hx => (hgap x hx).imp (fun h => h.trans_le hv₀) fun h => hu₁.trans_lt h
  -- the ends on the other wall
  have hmem₀ : ∀ y, y ∈ l₀' ↔ ∃ x ∈ l₀, g x = y := by
    intro y
    constructor
    · intro hy
      have hyu : y ≠ u := by
        rintro rfl
        exact hee' (hu.symm.trans ((hl₀' _).1 hy))
      have hyv : y ≠ v := by
        rintro rfl
        exact hee' (hv.symm.trans ((hl₀' _).1 hy))
      obtain ⟨x, rfl⟩ := hsurj y hyu hyv
      exact ⟨x, (hl₀ x).2 ((hgw x).symm.trans ((hl₀' _).1 hy)), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact (hl₀' _).2 ((hgw x).trans ((hl₀ x).1 hx))
  have h₀' : l₀' = l₀.map g := by
    have : Std.Irrefl fun x y : Fin m₁ × Bool => endHeight a₁ x < endHeight a₁ y :=
      ⟨fun _ => lt_irrefl _⟩
    have : Std.Antisymm fun x y : Fin m₁ × Bool => endHeight a₁ x < endHeight a₁ y :=
      ⟨fun _ _ h1 h2 => absurd h2 (lt_asymm h1)⟩
    refine hp₀'.eq_of_mem_iff (List.pairwise_map.2 (hp₀.imp fun {x y} h => ?_)) fun y => ?_
    · rwa [hgh x, hgh y]
    · rw [hmem₀ y, List.mem_map]
  have hdrop : l.drop (min k l.length) = l.drop k :=
    List.drop_eq_drop_iff.2 (min_eq_left (min_le_right k l.length))
  refine ⟨min k l.length, min_le_right _ _, ?_, h₀', ?_, ?_⟩
  · rw [← List.take_eq_take_min, hdrop]
    exact hk
  · intro x hx
    rw [← List.take_eq_take_min] at hx
    refine (hgap x (List.mem_of_mem_take hx)).resolve_right fun h => ?_
    exact absurd ((hb x hx).trans hvu) (not_lt.2 (hu₁.trans h.le))
  · intro x hx
    rw [hdrop] at hx
    refine (hgap x (List.mem_of_mem_drop hx)).resolve_left fun h => ?_
    exact absurd (hvu.trans (ha x hx)) (not_lt.2 (h.le.trans hv₀))

/-- **The words of a system of arcs with the ends of another system and two more ends on the
wall `x = e`.**  In the situation of `Skein.Bigon.exists_ends_insert_two`, let the states `σ₁`,
`σ₂` of the ends of `a₁` be the states `σ₃` of the corresponding ends of `a₃`, with the states
`μ`, `ν`, respectively `ν`, `μ`, on the upper end `u` and the lower end `v`.  Then the words
along `l'` are the word `p ++ q` along `l` with `ν, μ`, respectively `μ, ν`, inserted at one
place, the words along `l₀'` are the word along `l₀`, and the points of the wall of the ends of
`l'` are those of the ends of `l` with the points of `v`, `u` at this place, before which the
ends of `l` are below `h₀` and after which they are above `h₁`. -/
theorem exists_words_insert_two {e e' : ℝ} (hee' : e ≠ e') {l l₀ : List (Fin m₃ × Bool)}
    {l' l₀' : List (Fin m₁ × Bool)}
    (hl : ∀ x, x ∈ l ↔ ((a₃ x.1 (endParam x.2, 0)).1.1 : ℝ) = e)
    (hl' : ∀ x, x ∈ l' ↔ ((a₁ x.1 (endParam x.2, 0)).1.1 : ℝ) = e)
    (hl₀ : ∀ x, x ∈ l₀ ↔ ((a₃ x.1 (endParam x.2, 0)).1.1 : ℝ) = e')
    (hl₀' : ∀ x, x ∈ l₀' ↔ ((a₁ x.1 (endParam x.2, 0)).1.1 : ℝ) = e')
    (hp : l.Pairwise fun x y => endHeight a₃ x < endHeight a₃ y)
    (hp' : l'.Pairwise fun x y => endHeight a₁ x < endHeight a₁ y)
    (hp₀ : l₀.Pairwise fun x y => endHeight a₃ x < endHeight a₃ y)
    (hp₀' : l₀'.Pairwise fun x y => endHeight a₁ x < endHeight a₁ y)
    {g : Fin m₃ × Bool → Fin m₁ × Bool}
    (hg : ∀ x, a₁ (g x).1 (endParam (g x).2, 0) = a₃ x.1 (endParam x.2, 0))
    {u v : Fin m₁ × Bool} (hsurj : ∀ y, y ≠ u → y ≠ v → ∃ x, g x = y)
    (hu : ((a₁ u.1 (endParam u.2, 0)).1.1 : ℝ) = e)
    (hv : ((a₁ v.1 (endParam v.2, 0)).1.1 : ℝ) = e) {h₀ h₁ : ℝ} (hv₀ : h₀ ≤ endHeight a₁ v)
    (hvu : endHeight a₁ v < endHeight a₁ u) (hu₁ : endHeight a₁ u ≤ h₁)
    (hgap : ∀ x ∈ l, endHeight a₃ x < h₀ ∨ h₁ < endHeight a₃ x)
    {σ₁ σ₂ : Fin m₁ → Bool → ℤˣ} {σ₃ : Fin m₃ → Bool → ℤˣ} {μ ν : ℤˣ}
    (h₁g : ∀ x, σ₁ (g x).1 (g x).2 = σ₃ x.1 x.2) (h₁u : σ₁ u.1 u.2 = μ)
    (h₁v : σ₁ v.1 v.2 = ν) (h₂g : ∀ x, σ₂ (g x).1 (g x).2 = σ₃ x.1 x.2)
    (h₂u : σ₂ u.1 u.2 = ν) (h₂v : σ₂ v.1 v.2 = μ) :
    ∃ p q : List ℤˣ, (l'.map fun x => σ₁ x.1 x.2) = p ++ ν :: μ :: q ∧
      (l'.map fun x => σ₂ x.1 x.2) = p ++ μ :: ν :: q ∧
      (l.map fun x => σ₃ x.1 x.2) = p ++ q ∧
      (l₀'.map fun x => σ₁ x.1 x.2) = l₀.map (fun x => σ₃ x.1 x.2) ∧
      (l₀'.map fun x => σ₂ x.1 x.2) = l₀.map (fun x => σ₃ x.1 x.2) ∧
      l'.map (endPt a₁) = (l.take p.length).map (endPt a₃) ++
        endPt a₁ v :: endPt a₁ u :: (l.drop p.length).map (endPt a₃) ∧
      (∀ x ∈ l.take p.length, endHeight a₃ x < h₀) ∧
      ∀ x ∈ l.drop p.length, h₁ < endHeight a₃ x := by
  obtain ⟨k, hkl, hk, h₀', hb, ha⟩ := exists_ends_insert_two hee' hl hl' hl₀ hl₀' hp hp' hp₀ hp₀'
    hg hsurj hu hv hv₀ hvu hu₁ hgap
  have hlen : ((l.take k).map fun x => σ₃ x.1 x.2).length = k := by
    rw [List.length_map, List.length_take_of_le hkl]
  have hpt : ∀ x, endPt a₁ (g x) = endPt a₃ x := fun x => by
    unfold endPt
    rw [hg x]
  refine ⟨(l.take k).map fun x => σ₃ x.1 x.2, (l.drop k).map fun x => σ₃ x.1 x.2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hk, List.map_append, List.map_cons, List.map_cons, List.map_map, List.map_map, h₁u, h₁v]
    exact congrArg₂ (· ++ ·) (List.map_congr_left fun x _ => h₁g x)
      (congrArg (fun t => ν :: μ :: t) (List.map_congr_left fun x _ => h₁g x))
  · rw [hk, List.map_append, List.map_cons, List.map_cons, List.map_map, List.map_map, h₂u, h₂v]
    exact congrArg₂ (· ++ ·) (List.map_congr_left fun x _ => h₂g x)
      (congrArg (fun t => μ :: ν :: t) (List.map_congr_left fun x _ => h₂g x))
  · rw [← List.map_append, List.take_append_drop]
  · rw [h₀', List.map_map]
    exact List.map_congr_left fun x _ => h₁g x
  · rw [h₀', List.map_map]
    exact List.map_congr_left fun x _ => h₂g x
  · rw [hlen, hk, List.map_append, List.map_cons, List.map_cons, List.map_map, List.map_map]
    exact congrArg₂ (· ++ ·) (List.map_congr_left fun x _ => hpt x)
      (congrArg (fun t => endPt a₁ v :: endPt a₁ u :: t) (List.map_congr_left fun x _ => hpt x))
  · rw [hlen]
    exact hb
  · rw [hlen]
    exact ha

/-! ### The exchange of states -/

/-- **The words of an exchange of states at a wall of the strip.**  Let `(c₁, a₁)` be a
parametrisation with standard strands in the picture `(ψ, f)` at the wall `r` of the strip (the
right wall for `r = true`), and `(c₃, a₃)` a parametrisation of a tangle whose ends have the
middle points of the ends of `(c₁, a₁)` other than the two ends of the strands, every end on
the wall of the picture below the height `h₀ ≤ f 0` or above the height `h₁ ≥ f 1`.  Let the
states `σ₁`, `σ₂` of `(c₁, a₁)` be the states `σ₃` of `(c₃, a₃)` with the labels `μ`, `ν`,
respectively `ν`, `μ`, on the upper and the lower end of the picture.  Then the words on the
wall of the picture are `p ++ ν :: μ :: q`, `p ++ μ :: ν :: q` and `p ++ q`, the three words on
the other wall are equal, the points of the wall of the ends of `a₁` are those of the ends of
`a₃` with the two points of the picture after the first `p.length` of them, and these first
ends of `a₃` are below `h₀`, the other ones above `h₁`. -/
theorem exists_words_exchange {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f : ℝ → ℝ}
    {ju jl : Fin m₁} {eu el : Bool} {μu μl : ℝ}
    (hs : IsStrandParam orientation ψ f c₁ a₁ ju jl eu el μu μl)
    (hp₃ : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c₃ a₃)
    (he₃ : ∀ (j : Fin m₃) (b : Bool), ∃ (j' : Fin m₁) (b' : Bool),
      a₃ j (endParam b, 0) = a₁ j' (endParam b', 0))
    (he₁ : ∀ (j' : Fin m₁) (b' : Bool), (j', b') ≠ (ju, eu) → (j', b') ≠ (jl, el) →
      ∃ (j : Fin m₃) (b : Bool), a₃ j (endParam b, 0) = a₁ j' (endParam b', 0))
    {h₀ h₁ : ℝ} (hh₀ : h₀ ≤ f 0) (hh₁ : f 1 ≤ h₁)
    (hgap : ∀ (j : Fin m₃) (b : Bool), ((a₃ j (endParam b, 0)).1.1 : ℝ) = ((ψ 0).1 : ℝ) →
      (a₃ j (endParam b, 0)).2 < h₀ ∨ h₁ < (a₃ j (endParam b, 0)).2)
    {σ₁ σ₂ : Fin m₁ → Bool → ℤˣ} {σ₃ : Fin m₃ → Bool → ℤˣ} {μ ν : ℤˣ}
    (hσ₁ : bandEnds a₁ σ₁ = addEnds (bandEnds a₃ σ₃) (Prod.map ψ f '' upperEnd)
      (Prod.map ψ f '' lowerEnd) μ ν)
    (hσ₂ : bandEnds a₁ σ₂ = addEnds (bandEnds a₃ σ₃) (Prod.map ψ f '' upperEnd)
      (Prod.map ψ f '' lowerEnd) ν μ)
    {r : Bool} (hr : ((ψ 0).1 : ℝ) = wallX r) :
    ∃ p q u : List ℤˣ, cond r
      (leftWord a₁ σ₁ = u ∧ leftWord a₁ σ₂ = u ∧ leftWord a₃ σ₃ = u ∧
        rightWord a₁ σ₁ = p ++ ν :: μ :: q ∧ rightWord a₁ σ₂ = p ++ μ :: ν :: q ∧
        rightWord a₃ σ₃ = p ++ q ∧
        (rightEnds a₁).map (endPt a₁) = ((rightEnds a₃).take p.length).map (endPt a₃) ++
          ((ψ (halfPlanePt 0 1)).2, f 0) :: ((ψ (halfPlanePt 0 (-1))).2, f 1) ::
            ((rightEnds a₃).drop p.length).map (endPt a₃) ∧
        (∀ x ∈ (rightEnds a₃).take p.length, (endPt a₃ x).2 < h₀) ∧
        ∀ x ∈ (rightEnds a₃).drop p.length, h₁ < (endPt a₃ x).2)
      (rightWord a₁ σ₁ = u ∧ rightWord a₁ σ₂ = u ∧ rightWord a₃ σ₃ = u ∧
        leftWord a₁ σ₁ = p ++ ν :: μ :: q ∧ leftWord a₁ σ₂ = p ++ μ :: ν :: q ∧
        leftWord a₃ σ₃ = p ++ q ∧
        (leftEnds a₁).map (endPt a₁) = ((leftEnds a₃).take p.length).map (endPt a₃) ++
          ((ψ (halfPlanePt 0 1)).2, f 0) :: ((ψ (halfPlanePt 0 (-1))).2, f 1) ::
            ((leftEnds a₃).drop p.length).map (endPt a₃) ∧
        (∀ x ∈ (leftEnds a₃).take p.length, (endPt a₃ x).2 < h₀) ∧
        ∀ x ∈ (leftEnds a₃).drop p.length, h₁ < (endPt a₃ x).2) := by
  have hp₁ := hs.param
  have hU := hs.upper_end
  have hV := hs.lower_end
  have hf01 : f 0 < f 1 := strictMono_of_deriv_pos hs.height.2 zero_lt_one
  -- the correspondence of the ends
  choose gj gb hgj using he₃
  obtain ⟨g, hgdef⟩ : ∃ g : Fin m₃ × Bool → Fin m₁ × Bool, g = fun x => (gj x.1 x.2, gb x.1 x.2) :=
    ⟨_, rfl⟩
  have hg : ∀ x, a₁ (g x).1 (endParam (g x).2, 0) = a₃ x.1 (endParam x.2, 0) := fun x => by
    rw [hgdef]
    exact (hgj x.1 x.2).symm
  have hsurj : ∀ y, y ≠ (ju, eu) → y ≠ (jl, el) → ∃ x, g x = y := by
    rintro ⟨j', b'⟩ hyu hyv
    obtain ⟨j, b, h⟩ := he₁ j' b' hyu hyv
    refine ⟨(j, b), hp₁.eq_of_mem_endSegment (endMid_mem a₁ (g (j, b))) ?_⟩
    rw [hg (j, b), h]
    exact endMid_mem a₁ (j', b')
  -- the two ends of the picture
  have hwu : ((a₁ ju (endParam eu, 0)).1.1 : ℝ) = wallX r := by
    rw [hU, ← hr]
    exact fst_halfPlanePt_eq hs.chart (-1)
  have hwv : ((a₁ jl (endParam el, 0)).1.1 : ℝ) = wallX r := by
    rw [hV, ← hr]
    exact fst_halfPlanePt_eq hs.chart 1
  have hhu : endHeight a₁ (ju, eu) = f 1 := congrArg Prod.snd hU
  have hhv : endHeight a₁ (jl, el) = f 0 := congrArg Prod.snd hV
  have hptu : endPt a₁ (ju, eu) = ((ψ (halfPlanePt 0 (-1))).2, f 1) := by
    unfold endPt
    rw [hU]
  have hptv : endPt a₁ (jl, el) = ((ψ (halfPlanePt 0 1)).2, f 0) := by
    unfold endPt
    rw [hV]
  -- the states
  have hmem₃ : ∀ (x : Fin m₃ × Bool) (μ' ν' : ℤˣ), a₁ (g x).1 (endParam (g x).2, 0) ∈
      addEnds (bandEnds a₃ σ₃) (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ' ν'
        (σ₃ x.1 x.2) := fun x _ _ => by
    rw [hg x]
    exact Or.inl (Or.inl (mem_bandEnds_iff.2 ⟨x, rfl, 0, ⟨by norm_num, by norm_num⟩, rfl⟩))
  have hmemU : ∀ μ' ν' : ℤˣ, a₁ ju (endParam eu, 0) ∈
      addEnds (bandEnds a₃ σ₃) (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ' ν' μ' :=
    fun _ _ => Or.inl (Or.inr ⟨hU ▸ mem_image_upperEnd, rfl⟩)
  have hmemV : ∀ μ' ν' : ℤˣ, a₁ jl (endParam el, 0) ∈
      addEnds (bandEnds a₃ σ₃) (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ' ν' ν' :=
    fun _ _ => Or.inr ⟨hV ▸ mem_image_lowerEnd, rfl⟩
  have h₁g : ∀ x, σ₁ (g x).1 (g x).2 = σ₃ x.1 x.2 := fun x =>
    hp₁.label_eq_of_mem_addEnds hσ₁ (endMid_mem a₁ (g x)) (hmem₃ x μ ν)
  have h₂g : ∀ x, σ₂ (g x).1 (g x).2 = σ₃ x.1 x.2 := fun x =>
    hp₁.label_eq_of_mem_addEnds hσ₂ (endMid_mem a₁ (g x)) (hmem₃ x ν μ)
  have h₁u : σ₁ ju eu = μ :=
    hp₁.label_eq_of_mem_addEnds hσ₁ (endMid_mem a₁ (ju, eu)) (hmemU μ ν)
  have h₁v : σ₁ jl el = ν :=
    hp₁.label_eq_of_mem_addEnds hσ₁ (endMid_mem a₁ (jl, el)) (hmemV μ ν)
  have h₂u : σ₂ ju eu = ν :=
    hp₁.label_eq_of_mem_addEnds hσ₂ (endMid_mem a₁ (ju, eu)) (hmemU ν μ)
  have h₂v : σ₂ jl el = μ :=
    hp₁.label_eq_of_mem_addEnds hσ₂ (endMid_mem a₁ (jl, el)) (hmemV ν μ)
  cases r
  · obtain ⟨p, q, w₁, w₂, w₃, w₀₁, w₀₂, wpt, wb, wa⟩ := exists_words_insert_two
      (a₁ := a₁) (a₃ := a₃) zero_ne_one (fun _ => mem_leftEnds) (fun _ => mem_leftEnds)
      (fun _ => mem_rightEnds) (fun _ => mem_rightEnds) (pairwise_leftEnds hp₃)
      (pairwise_leftEnds hp₁) (pairwise_rightEnds hp₃) (pairwise_rightEnds hp₁) hg hsurj hwu hwv
      (hh₀.trans_eq hhv.symm) (hhv.trans_lt (hf01.trans_eq hhu.symm)) (hhu.trans_le hh₁)
      (fun x hx => hgap x.1 x.2 ((mem_leftEnds.1 hx).trans hr.symm)) h₁g h₁u h₁v h₂g h₂u h₂v
    rw [hptu, hptv] at wpt
    exact ⟨p, q, rightWord a₃ σ₃, w₀₁, w₀₂, rfl, w₁, w₂, w₃, wpt, wb, wa⟩
  · obtain ⟨p, q, w₁, w₂, w₃, w₀₁, w₀₂, wpt, wb, wa⟩ := exists_words_insert_two
      (a₁ := a₁) (a₃ := a₃) one_ne_zero (fun _ => mem_rightEnds) (fun _ => mem_rightEnds)
      (fun _ => mem_leftEnds) (fun _ => mem_leftEnds) (pairwise_rightEnds hp₃)
      (pairwise_rightEnds hp₁) (pairwise_leftEnds hp₃) (pairwise_leftEnds hp₁) hg hsurj hwu hwv
      (hh₀.trans_eq hhv.symm) (hhv.trans_lt (hf01.trans_eq hhu.symm)) (hhu.trans_le hh₁)
      (fun x hx => hgap x.1 x.2 ((mem_rightEnds.1 hx).trans hr.symm)) h₁g h₁u h₁v h₂g h₂u h₂v
    rw [hptu, hptv] at wpt
    exact ⟨p, q, leftWord a₃ σ₃, w₀₁, w₀₂, rfl, w₁, w₂, w₃, wpt, wb, wa⟩

end Bigon

end Skein
