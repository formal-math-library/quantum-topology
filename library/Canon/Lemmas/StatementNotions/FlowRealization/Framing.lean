/-
Framed flow categories without smooth structures.
-/
import Canon.StatementNotions.FlowRealization

/-!
# Framed flow categories without smooth structures

The construction of Cohen, Jones and Segal needs little of the smooth structures of a framed flow
category.  This file collects what it needs: the category has finitely many objects and compact
spaces of morphisms, the immersions and the frames are continuous and additive for the composition,
and the spaces of morphisms, thickened by small cubes, are embedded as sets with interior points.

* `StatementNotions.FlowFraming C g d`: immersions and frames for the morphisms of `C`.
* `StatementNotions.FlowFraming.Thickening`: the sizes of the boxes.
* `StatementNotions.FlowFraming.Thickening.realization`: the space of the framed flow category.
-/

universe v u

open CategoryTheory Topology

namespace StatementNotions

variable {N : ℕ} {d : Fin N → ℕ}

/-- Immersions and frames for a flow category `C` in which the object `x` has the level `g x`, as
far as topology goes.

The category has finitely many objects and compact spaces of morphisms, and every morphism is an
identity or goes to an object of a lower level.  A morphism `f` from `x` to `y` is sent to a point
`ι(f)` of the part of the space between the levels of `y` and `x`, and has a vector `φₖ(f)` of this
part for every coordinate `k` of the spaces `ℝ^{dᵢ}` with `g y ≤ i < g x`; for the other coordinates
`k` the vector `φₖ(f)` is zero.  Both are additive for composites: the image of a product of two
spaces of morphisms is the product of the images, and its frame consists of the two frames.  The
coordinates `rᵢ` of `ι(f)` are not negative, and for `g y < i < g x` the coordinate `rᵢ` is zero if
and only if `f` is a composite of two morphisms through an object of the level `i`. -/
structure FlowFraming (C : Type u) [Category.{v} C] [∀ x y : C, TopologicalSpace (x ⟶ y)]
    (g : C → ℕ) (d : Fin N → ℕ) where
  /-- The point `ι(f)`. -/
  immersion : ∀ ⦃x y : C⦄, (x ⟶ y) → FlowSpace d
  /-- The vectors `φₖ(f)`. -/
  frame : ∀ ⦃x y : C⦄, (x ⟶ y) → (Σ i : Fin N, Fin (d i)) → FlowSpace d
  finite : Finite C
  compactSpace : ∀ x y : C, CompactSpace (x ⟶ y)
  eq_id_or_lt : ∀ ⦃x y : C⦄ (f : x ⟶ y), (⟨y, f⟩ : Σ y : C, x ⟶ y) = ⟨x, 𝟙 x⟩ ∨ g y < g x
  level_le : ∀ x : C, g x ≤ N
  continuous_immersion : ∀ x y : C, Continuous fun f : x ⟶ y => immersion f
  continuous_frame : ∀ (x y : C) (k : Σ i : Fin N, Fin (d i)), Continuous fun f : x ⟶ y => frame f k
  isBetween_immersion : ∀ ⦃x y : C⦄ (f : x ⟶ y), (immersion f).IsBetween (g y) (g x)
  isBetween_frame : ∀ ⦃x y : C⦄ (f : x ⟶ y) (k : Σ i : Fin N, Fin (d i)),
    (frame f k).IsBetween (g y) (g x)
  frame_eq_zero : ∀ ⦃x y : C⦄ (f : x ⟶ y) (k : Σ i : Fin N, Fin (d i)),
    ¬ (g y ≤ k.1 ∧ k.1 < g x) → frame f k = 0
  immersion_comp : ∀ ⦃x y z : C⦄ (f : x ⟶ y) (h : y ⟶ z),
    immersion (f ≫ h) = immersion f + immersion h
  frame_comp : ∀ ⦃x y z : C⦄ (f : x ⟶ y) (h : y ⟶ z) (k : Σ i : Fin N, Fin (d i)),
    frame (f ≫ h) k = frame f k + frame h k
  immersion_nonneg : ∀ ⦃x y : C⦄ (f : x ⟶ y) (i : Fin N), 0 ≤ immersion f (.inl i)
  immersion_eq_zero_iff : ∀ ⦃x y : C⦄ (f : x ⟶ y) (i : Fin N), g y < i → i < g x →
    (immersion f (.inl i) = 0 ↔ ∃ (z : C) (h : x ⟶ z) (h' : z ⟶ y), g z = i ∧ h ≫ h' = f)

namespace FlowFraming

variable {C : Type u} [Category.{v} C] [∀ x y : C, TopologicalSpace (x ⟶ y)] {g : C → ℕ}
  (I : FlowFraming C g d)

/-- The point `ι(f) + ∑ bₖ φₖ(f)` of the tube around the image of the space of morphisms. -/
noncomputable def tube ⦃x y : C⦄ (f : x ⟶ y) (b : (Σ i : Fin N, Fin (d i)) → ℝ) : FlowSpace d :=
  I.immersion f + ∑ k, b k • I.frame f k

/-- A small number `ε > 0` and a large number `R > 0`, for which the morphisms between two levels,
with numbers `bₖ` in `[-ε, ε]`, are embedded by `ι(f) + ∑ bₖ φₖ(f)` in the box in which the
coordinates `rᵢ` lie in `[0, R]` and the others in `[-R, R]`.

In detail, for `g y < g x` and `|bₖ| ≤ ε`: the coordinates are less than `R`; the coordinates `rᵢ`
are not negative, and zero only if those of `ι(f)` are; the points are different for different
morphisms between objects of the same two levels, and for different `b`.  The last condition says
that the spaces of morphisms have the right dimension: for `|bₖ| < ε` the points fill a
neighbourhood in the part of the space between the two levels, as far as the coordinates `rᵢ` are
not negative. -/
structure Thickening where
  /-- The number `ε`. -/
  radius : ℝ
  /-- The number `R`. -/
  bound : ℝ
  radius_pos : 0 < radius
  bound_pos : 0 < bound
  tube_lt : ∀ ⦃x y : C⦄ (f : x ⟶ y) (b : (Σ i : Fin N, Fin (d i)) → ℝ), g y < g x →
    (∀ k, |b k| ≤ radius) → ∀ κ, |I.tube f b κ| < bound
  tube_nonneg : ∀ ⦃x y : C⦄ (f : x ⟶ y) (b : (Σ i : Fin N, Fin (d i)) → ℝ), g y < g x →
    (∀ k, |b k| ≤ radius) → ∀ i : Fin N, 0 ≤ I.tube f b (.inl i) ∧
      (I.tube f b (.inl i) = 0 → I.immersion f (.inl i) = 0)
  tube_injective : ∀ ⦃x y x' y' : C⦄ (f : x ⟶ y) (f' : x' ⟶ y')
    (b b' : (Σ i : Fin N, Fin (d i)) → ℝ), g x = g x' → g y = g y' → g y < g x →
      (∀ k, |b k| ≤ radius) → (∀ k, |b' k| ≤ radius) → I.tube f b = I.tube f' b' →
        (⟨x, y, f⟩ : Σ x y : C, x ⟶ y) = ⟨x', y', f'⟩ ∧
          ∀ k : Σ i : Fin N, Fin (d i), g y ≤ k.1 → k.1 < g x → b k = b' k
  tube_surjective : ∀ ⦃x y : C⦄ (f : x ⟶ y) (b : (Σ i : Fin N, Fin (d i)) → ℝ), g y < g x →
    (∀ k, |b k| < radius) → ∀ᶠ v in 𝓝 (I.tube f b), v.IsBetween (g y) (g x) →
      (∀ i : Fin N, 0 ≤ v (.inl i)) → ∃ (f' : x ⟶ y) (b' : (Σ i : Fin N, Fin (d i)) → ℝ),
        (∀ k, |b' k| ≤ radius) ∧ I.tube f' b' = v

namespace Thickening

variable {I} (T : I.Thickening)

/-- The cell of an object of level `m`. -/
abbrev cell (m : ℕ) : Set (FlowSpace d) :=
  FlowSpace.cell d T.radius T.bound m

/-- The interior of the cell of an object of level `m`. -/
abbrev interior (m : ℕ) : Set (FlowSpace d) :=
  FlowSpace.interior d T.radius T.bound m

/-- The point `a` of the cell of `x` is glued to the point `b` of the cell of `y`. -/
abbrev Glues {x y : C} (a : T.cell (g x)) (b : T.cell (g y)) : Prop :=
  FlowGlues g I.tube T.radius T.bound a b

/-- The disjoint union of a point and of the cells of all objects. -/
abbrev Cells : Type u :=
  FlowCells g T.radius T.bound d

/-- The identifications of the points of the cells. -/
abbrev Rel : T.Cells → T.Cells → Prop :=
  FlowRel g I.tube T.radius T.bound

/-- The space of the framed flow category. -/
def realization : PointedTopCat.{u} :=
  flowRealization g I.immersion I.frame T.radius T.bound

theorem realization_eq :
    T.realization = flowRealization g I.immersion I.frame T.radius T.bound :=
  rfl

end Thickening

end FlowFraming

end StatementNotions
