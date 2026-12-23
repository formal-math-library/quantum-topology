import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# A manifold glued from two pieces along a face is unique

Let two manifolds `A` and `B` have a common face `F`, with a collar `c₁` of `F` in `A` and a
collar `c₂` of `F` in `B`. A manifold `X` with maps `j₁ : A → X` and `j₂ : B → X` is the two
pieces glued along the face when the maps are injective, cover `X`, agree exactly on the face,
are local diffeomorphisms off the face, and the two collars make a map `ℝ × F → X` which is a
local diffeomorphism along `0 × F`. Two manifolds that are glued from the same pieces in this
sense are diffeomorphic by a diffeomorphism that matches the pieces.

## Main results

* `Manifold.exists_map_of_cover`, `Manifold.bijective_of_cover`: the bijection between two sets
  covered by the images of the same two pieces which meet in the same way.
* `Manifold.exists_diffeomorph_of_seam`: the diffeomorphism between two gluings of the same
  pieces.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Manifold

section Cover

variable {A B X X' : Type*} {j₁ : A → X} {j₂ : B → X} {j₁' : A → X'} {j₂' : B → X'}

/-- If the images of `j₁ : A → X` and `j₂ : B → X` cover `X`, both maps are injective, and
`j₁' : A → X'` and `j₂' : B → X'` agree wherever `j₁` and `j₂` do, then there is a map
`X → X'` which matches `j₁` with `j₁'` and `j₂` with `j₂'`. -/
theorem exists_map_of_cover (inj₁ : Injective j₁) (inj₂ : Injective j₂)
    (hcov : range j₁ ∪ range j₂ = univ) (hface : ∀ a b, j₁ a = j₂ b → j₁' a = j₂' b) :
    ∃ Φ : X → X', (∀ a, Φ (j₁ a) = j₁' a) ∧ ∀ b, Φ (j₂ b) = j₂' b := by
  classical
  have hx : ∀ x : X, (∃ a, j₁ a = x) ∨ ∃ b, j₂ b = x := fun x =>
    (mem_union x _ _).1 (hcov ▸ mem_univ x)
  refine ⟨fun x => if h : ∃ a, j₁ a = x then j₁' h.choose
    else j₂' ((hx x).resolve_left h).choose, fun a => ?_, fun b => ?_⟩
  · have h : ∃ a', j₁ a' = j₁ a := ⟨a, rfl⟩
    simp only [dif_pos h]
    rw [inj₁ h.choose_spec]
  · by_cases h : ∃ a, j₁ a = j₂ b
    · simp only [dif_pos h]
      exact hface _ _ h.choose_spec
    · simp only [dif_neg h]
      rw [inj₂ ((hx (j₂ b)).resolve_left h).choose_spec]

/-- A map which matches two covering pairs of injective maps that agree at the same pairs of
points is bijective. -/
theorem bijective_of_cover {Φ : X → X'} (h₁ : ∀ a, Φ (j₁ a) = j₁' a)
    (h₂ : ∀ b, Φ (j₂ b) = j₂' b) (hcov : range j₁ ∪ range j₂ = univ)
    (hcov' : range j₁' ∪ range j₂' = univ) (inj₁' : Injective j₁') (inj₂' : Injective j₂')
    (hface' : ∀ a b, j₁' a = j₂' b → j₁ a = j₂ b) : Bijective Φ := by
  have hx : ∀ x : X, (∃ a, j₁ a = x) ∨ ∃ b, j₂ b = x := fun x =>
    (mem_union x _ _).1 (hcov ▸ mem_univ x)
  refine ⟨fun x₁ x₂ h => ?_, fun x' => ?_⟩
  · rcases hx x₁ with ⟨a₁, rfl⟩ | ⟨b₁, rfl⟩ <;> rcases hx x₂ with ⟨a₂, rfl⟩ | ⟨b₂, rfl⟩
    · rw [h₁, h₁] at h
      rw [inj₁' h]
    · rw [h₁, h₂] at h
      exact hface' _ _ h
    · rw [h₂, h₁] at h
      exact (hface' _ _ h.symm).symm
    · rw [h₂, h₂] at h
      rw [inj₂' h]
  · rcases (mem_union x' _ _).1 (hcov' ▸ mem_univ x') with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨j₁ a, h₁ a⟩
    · exact ⟨j₂ b, h₂ b⟩

/-- A point of the product of the half line with `F` whose half-line coordinate is `0` is of the
form `(0, y)`. -/
theorem eq_halfLineMk_zero_prod {F : Type*} {p : EuclideanHalfSpace 1 × F} (h : p.1.1 0 = 0) :
    p = (halfLineMk 0, p.2) :=
  Prod.ext (halfLine_ext (by rw [halfLineCoord_mk, max_self]; exact h)) rfl

end Cover

section Seam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]
  {A : Type*} [TopologicalSpace A] [ChartedSpace H A]
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {X' : Type*} [TopologicalSpace X'] [ChartedSpace H X']
  {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B}
  {j₁ : A → X} {j₂ : B → X} {j₁' : A → X'} {j₂' : B → X'}

/-- **Uniqueness of a gluing along a face.** Let `c₁` be a collar of a face `F` in `A` and `c₂` a
collar of `F` in `B`, and let `j₁ : A → X`, `j₂ : B → X` be injective maps that cover `X`, agree
exactly at the pairs of points `c₁ (0, y)`, `c₂ (0, y)` of the face, are local diffeomorphisms
off the face, and are such that the map `ℝ × F → X` made of `j₁ ∘ c₁` on `s ≤ 0` and of
`j₂ ∘ c₂` on `0 < s` is a local diffeomorphism at the points `(0, y)`. If `j₁' : A → X'` and
`j₂' : B → X'` have the same properties, there is a diffeomorphism of `X` onto `X'` which
matches `j₁` with `j₁'` and `j₂` with `j₂'`. -/
theorem exists_diffeomorph_of_seam (inj : Injective j₁ ∧ Injective j₂)
    (hcov : range j₁ ∪ range j₂ = univ)
    (hface : ∀ a b, j₁ a = j₂ b ↔
      ∃ y : F, a = c₁ (halfLineMk 0, y) ∧ b = c₂ (halfLineMk 0, y))
    (hoff₁ : ∀ a, a ∉ c₁ '' {p | p.1.1 0 = 0} → IsLocalDiffeomorphAt I I ∞ j₁ a)
    (hoff₂ : ∀ b, b ∉ c₂ '' {p | p.1.1 0 = 0} → IsLocalDiffeomorphAt I I ∞ j₂ b)
    (hseam : ∀ y : F, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞
      (fun p : ℝ × F => if p.1 ≤ 0 then j₁ (c₁ (halfLineMk (-p.1), p.2))
        else j₂ (c₂ (halfLineMk p.1, p.2))) (0, y))
    (inj' : Injective j₁' ∧ Injective j₂') (hcov' : range j₁' ∪ range j₂' = univ)
    (hface' : ∀ a b, j₁' a = j₂' b ↔
      ∃ y : F, a = c₁ (halfLineMk 0, y) ∧ b = c₂ (halfLineMk 0, y))
    (hoff₁' : ∀ a, a ∉ c₁ '' {p | p.1.1 0 = 0} → IsLocalDiffeomorphAt I I ∞ j₁' a)
    (hoff₂' : ∀ b, b ∉ c₂ '' {p | p.1.1 0 = 0} → IsLocalDiffeomorphAt I I ∞ j₂' b)
    (hseam' : ∀ y : F, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞
      (fun p : ℝ × F => if p.1 ≤ 0 then j₁' (c₁ (halfLineMk (-p.1), p.2))
        else j₂' (c₂ (halfLineMk p.1, p.2))) (0, y)) :
    ∃ Φ : X ≃ₘ^∞⟮I, I⟯ X', (∀ a, Φ (j₁ a) = j₁' a) ∧ ∀ b, Φ (j₂ b) = j₂' b := by
  obtain ⟨Φ, h₁, h₂⟩ := exists_map_of_cover inj.1 inj.2 hcov
    (fun a b h => (hface' a b).2 ((hface a b).1 h))
  have hbij : Bijective Φ := bijective_of_cover h₁ h₂ hcov hcov' inj'.1 inj'.2
    (fun a b h => (hface a b).2 ((hface' a b).1 h))
  have hβ : ∀ p : ℝ × F,
      Φ (if p.1 ≤ 0 then j₁ (c₁ (halfLineMk (-p.1), p.2)) else j₂ (c₂ (halfLineMk p.1, p.2)))
        = if p.1 ≤ 0 then j₁' (c₁ (halfLineMk (-p.1), p.2))
          else j₂' (c₂ (halfLineMk p.1, p.2)) := by
    intro p
    split_ifs
    exacts [h₁ _, h₂ _]
  have key : ∀ y : F, IsLocalDiffeomorphAt I I ∞ Φ (j₁ (c₁ (halfLineMk 0, y))) := by
    intro y
    have h := isLocalDiffeomorphAt_of_eventually_comp_eq (hseam y) (hseam' y)
      (Filter.Eventually.of_forall hβ)
    simpa using h
  have hloc : IsLocalDiffeomorph I I ∞ Φ := by
    intro x
    rcases (mem_union x _ _).1 (hcov ▸ mem_univ x) with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · by_cases ha : a ∈ c₁ '' {p | p.1.1 0 = 0}
      · obtain ⟨p, hp, rfl⟩ := ha
        rw [eq_halfLineMk_zero_prod hp]
        exact key p.2
      · exact isLocalDiffeomorphAt_of_eventually_comp_eq (hoff₁ a ha) (hoff₁' a ha)
          (Filter.Eventually.of_forall h₁)
    · by_cases hb : b ∈ c₂ '' {p | p.1.1 0 = 0}
      · obtain ⟨p, hp, rfl⟩ := hb
        rw [eq_halfLineMk_zero_prod hp, ← (hface _ _).2 ⟨p.2, rfl, rfl⟩]
        exact key p.2
      · exact isLocalDiffeomorphAt_of_eventually_comp_eq (hoff₂ b hb) (hoff₂' b hb)
          (Filter.Eventually.of_forall h₂)
  exact ⟨hloc.diffeomorphOfBijective hbij, h₁, h₂⟩

end Seam

end Manifold

end
