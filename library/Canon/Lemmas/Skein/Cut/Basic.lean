/-
Cutting a surface along a wall: the vocabulary.
-/
import Canon.Skein.BoundaryTangle
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Cutting a surface along a wall: cut maps and cut band systems

A tangle of a surface `S` that crosses a closed curve `W` of interior points, the *wall*,
vertically and transversally is cut at the wall into a tangle of the surface `S₁` from which `S`
is obtained by gluing boundary arcs.  This file fixes the two notions in which the cutting is
said; the proofs are in the other files of this folder.

## Main definitions

* `Skein.IsCutMap j W`: the smooth map `j : S₁ → S` of surfaces is onto and closed, an immersion
  also at the boundary points, injective off the wall `W`, and over the wall it identifies
  boundary points in pairs.  Gluing two boundary arcs of one surface, or one boundary arc of each
  of two surfaces (then `S₁` is their disjoint union), gives a cut map.
* `Skein.IsCutBandSystem W c A`: closed bands that do not meet the wall, and rectangles that meet
  the boundary and the wall exactly in their two ends, which are vertical segments; two
  rectangles meet only in a common end over the wall, and then they lie on the two sides of the
  wall.  This is what the bands of a tangle that crosses the wall vertically and transversally
  become when they are divided at their crossings.

## Main statements

* `Skein.IsCutMap.mem_boundary_iff`: a point of `S₁` is a boundary point exactly when its image
  is a boundary point or lies on the wall.
* `Skein.IsCutMap.eq_of_notMem_wall`: off the wall a cut map is injective.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

variable {S₁ S : Type*} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The map `j : S₁ → S` *cuts the surface `S` along the wall `W`*: it is smooth with injective
differential at every point, boundary points included, onto and closed; the wall is closed and a
point goes to the wall exactly when it is a boundary point whose image is not a boundary point;
a point that goes to a boundary point is a boundary point; two different points have the same
image only over the wall, at most two points lie over one point, and `j` is injective on every
connected component of the boundary. -/
structure IsCutMap (j : S₁ → S) (W : Set S) : Prop where
  contMDiff : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ j
  injective_mfderiv : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) j x)
  surjective : Function.Surjective j
  isClosedMap : IsClosedMap j
  isClosed_wall : IsClosed W
  mem_wall_iff : ∀ x, j x ∈ W ↔ x ∈ (𝓡∂ 2).boundary S₁ ∧ j x ∉ (𝓡∂ 2).boundary S
  mem_boundary : ∀ x, j x ∈ (𝓡∂ 2).boundary S → x ∈ (𝓡∂ 2).boundary S₁
  eq_of_eq : ∀ x y, j x = j y → x = y ∨ j x ∈ W
  fibre_le_two : ∀ x y z, j x = j y → j y = j z → x = y ∨ y = z ∨ x = z
  eq_of_mem_component : ∀ x y, j x = j y →
    y ∈ connectedComponentIn ((𝓡∂ 2).boundary S₁) x → x = y

namespace IsCutMap

variable {j : S₁ → S} {W : Set S}

/-- The wall of a cut map does not meet the boundary. -/
theorem disjoint_wall_boundary (hj : IsCutMap j W) : Disjoint W ((𝓡∂ 2).boundary S) := by
  rw [Set.disjoint_left]
  intro y hy hb
  obtain ⟨x, rfl⟩ := hj.surjective y
  exact ((hj.mem_wall_iff x).1 hy).2 hb

/-- A point of the cut surface is a boundary point exactly when its image is a boundary point or
lies on the wall. -/
theorem mem_boundary_iff (hj : IsCutMap j W) (x : S₁) :
    x ∈ (𝓡∂ 2).boundary S₁ ↔ j x ∈ (𝓡∂ 2).boundary S ∨ j x ∈ W := by
  constructor
  · intro hx
    by_cases hb : j x ∈ (𝓡∂ 2).boundary S
    · exact Or.inl hb
    · exact Or.inr ((hj.mem_wall_iff x).2 ⟨hx, hb⟩)
  · rintro (hb | hw)
    · exact hj.mem_boundary x hb
    · exact ((hj.mem_wall_iff x).1 hw).1

/-- Off the wall a cut map is injective. -/
theorem eq_of_notMem_wall (hj : IsCutMap j W) {x y : S₁} (h : j x = j y) (hx : j x ∉ W) :
    x = y :=
  (hj.eq_of_eq x y h).resolve_right hx

/-- A cut map is continuous. -/
theorem continuous (hj : IsCutMap j W) : Continuous j :=
  hj.contMDiff.continuous

/-- Every point of the glued surface has finitely many points of the cut surface over it. -/
theorem finite_preimage (hj : IsCutMap j W) (y : S) : (j ⁻¹' {y}).Finite := by
  obtain ⟨x, rfl⟩ := hj.surjective y
  by_cases h : ∃ x', j x' = j x ∧ x' ≠ x
  · obtain ⟨x', hx', hne⟩ := h
    refine (Set.toFinite {x, x'}).subset fun z hz => ?_
    have hz' : j z = j x := hz
    rcases hj.fibre_le_two z x x' hz' hx'.symm with h1 | h1 | h1
    · exact Or.inl h1
    · exact absurd h1.symm hne
    · exact Or.inr h1
  · refine (Set.toFinite {x}).subset fun z hz => ?_
    by_contra hzx
    exact h ⟨z, hz, hzx⟩

end IsCutMap

/-- The maps `c i` and `A k` are a *system of bands cut along the wall `W`*: closed bands which
do not meet the wall, and rectangles which meet the boundary and the wall exactly in their ends;
the ends are vertical segments run through upwards; two rectangles meet only in ends over the
wall, and then the two ends are the same segment with the same parameter; every end over the
wall is an end of a second rectangle, or the other end of the same one; and two different ends
which are the same segment over the wall approach it from the two sides of the wall. -/
structure IsCutBandSystem (W : Set S) {n m : ℕ} (c : Fin n → ℝ × ℝ → S × ℝ)
    (A : Fin m → ℝ × ℝ → S × ℝ) : Prop where
  isBandFamily : IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c
  notMem_wall : ∀ i s t, |t| ≤ 1 → (c i (s, t)).1 ∉ W
  contMDiffOn : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (A k) bandRect
  injective_mfderivWithin : ∀ k, ∀ p ∈ bandRect, Function.Injective
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (A k) bandRect p)
  eq_of_eq : ∀ k k', ∀ p ∈ bandRect, ∀ p' ∈ bandRect, A k p = A k' p' →
    (k = k' ∧ p = p') ∨ ((A k p).1 ∈ W ∧ p.2 = p'.2 ∧
      ∀ s ∈ Icc (-1 : ℝ) 1, A k (p.1, s) = A k' (p'.1, s))
  mem_iff : ∀ k, ∀ p ∈ bandRect,
    ((A k p).1 ∈ (𝓡∂ 2).boundary S ∨ (A k p).1 ∈ W ↔ p.1 = 0 ∨ p.1 = 1)
  disjoint : Disjoint (bandSet c) (arcBandSet A)
  vertical : ∀ k, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, (A k (t, s)).1 = (A k (t, 0)).1
  strictMonoOn : ∀ k, ∀ t ∈ ({0, 1} : Set ℝ), StrictMonoOn (fun s => (A k (t, s)).2) (Icc (-1) 1)
  exists_partner : ∀ k, ∀ t ∈ ({0, 1} : Set ℝ), (A k (t, 0)).1 ∈ W →
    ∃ k', ∃ t' ∈ ({0, 1} : Set ℝ), (k', t') ≠ (k, t) ∧ A k' (t', 0) = A k (t, 0)
  sides : ∀ k k', ∀ t ∈ ({0, 1} : Set ℝ), ∀ t' ∈ ({0, 1} : Set ℝ), (k, t) ≠ (k', t') →
    (A k (t, 0)).1 ∈ W → A k (t, 0) = A k' (t', 0) →
    ∃ U ∈ 𝓝 (A k (t, 0)).1, ∃ φ : S → ℝ, ContinuousOn φ U ∧ W ∩ U = {z ∈ U | φ z = 0} ∧
      ((∀ᶠ τ in 𝓝[Ioo 0 1] t, 0 < φ (A k (τ, 0)).1) ∧
          (∀ᶠ τ in 𝓝[Ioo 0 1] t', φ (A k' (τ, 0)).1 < 0) ∨
        (∀ᶠ τ in 𝓝[Ioo 0 1] t, φ (A k (τ, 0)).1 < 0) ∧
          ∀ᶠ τ in 𝓝[Ioo 0 1] t', 0 < φ (A k' (τ, 0)).1)

end Skein
