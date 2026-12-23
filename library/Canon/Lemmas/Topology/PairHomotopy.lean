/-
Homotopies of maps of pairs and homotopy equivalences of pointed spaces.
-/
import Canon.Topology.Homotopy.Basic

/-!
# Homotopies of maps of pairs

A homotopy of maps of pairs `(X, A) → (Y, B)` is a continuous map `H : [0, 1] × X → Y` all of
whose stages map `A` into `B`.  This file passes between such maps on the cylinder and the
relation `ContinuousMap.HomotopicOfPairs`, composes the relation with maps of pairs, and shows
that the homotopy equivalences of pointed spaces `ContinuousMap.BasedHomotopyEquiv` can be
reversed and composed.

## Main results

* `ContinuousMap.homotopicOfPairs_of_map`, `ContinuousMap.exists_map_of_homotopicOfPairs`:
  homotopies of pairs and maps on the cylinder.
* `ContinuousMap.homotopicOfPairs_comp_left`, `ContinuousMap.homotopicOfPairs_comp_right`:
  composition with a map of pairs.
* `ContinuousMap.nonempty_basedHomotopyEquiv_refl`,
  `ContinuousMap.nonempty_basedHomotopyEquiv_symm`,
  `ContinuousMap.nonempty_basedHomotopyEquiv_trans`: pointed homotopy equivalence is an
  equivalence relation.
-/

universe u v w

open unitInterval

namespace ContinuousMap

variable {X : Type u} {Y : Type v} {Z : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- A continuous map `H` on the cylinder `[0, 1] × X` which starts at `f₀`, ends at `f₁` and
maps `A` into `B` at every time is a homotopy of maps of pairs from `f₀` to `f₁`. -/
theorem homotopicOfPairs_of_map {f₀ f₁ : C(X, Y)} {A : Set X} {B : Set Y} (H : C(I × X, Y))
    (h0 : ∀ x, H (0, x) = f₀ x) (h1 : ∀ x, H (1, x) = f₁ x) (hH : ∀ t, ∀ x ∈ A, H (t, x) ∈ B) :
    HomotopicOfPairs f₀ f₁ A B :=
  ⟨⟨⟨H, h0, h1⟩, fun t _ hx => hH t _ hx⟩⟩

/-- A homotopy of maps of pairs from `f₀` to `f₁` is given by a continuous map on the cylinder
`[0, 1] × X` which starts at `f₀`, ends at `f₁` and maps `A` into `B` at every time. -/
theorem exists_map_of_homotopicOfPairs {f₀ f₁ : C(X, Y)} {A : Set X} {B : Set Y}
    (h : HomotopicOfPairs f₀ f₁ A B) :
    ∃ H : C(I × X, Y), (∀ x, H (0, x) = f₀ x) ∧ (∀ x, H (1, x) = f₁ x) ∧
      ∀ t, ∀ x ∈ A, H (t, x) ∈ B := by
  obtain ⟨F⟩ := h
  exact ⟨F.toContinuousMap, F.apply_zero, F.apply_one, fun t x hx => F.prop t hx⟩

/-- Homotopic maps of pairs stay homotopic after a map of pairs is applied to them. -/
theorem homotopicOfPairs_comp_left {f₀ f₁ : C(X, Y)} {A : Set X} {B : Set Y} {C : Set Z}
    (g : C(Y, Z)) (hg : Set.MapsTo g B C) (h : HomotopicOfPairs f₀ f₁ A B) :
    HomotopicOfPairs (g.comp f₀) (g.comp f₁) A C := by
  obtain ⟨H, h0, h1, hH⟩ := exists_map_of_homotopicOfPairs h
  exact homotopicOfPairs_of_map (g.comp H) (fun x => congrArg g (h0 x))
    (fun x => congrArg g (h1 x)) fun t x hx => hg (hH t x hx)

/-- Homotopic maps of pairs stay homotopic when they are applied after a map of pairs. -/
theorem homotopicOfPairs_comp_right {g₀ g₁ : C(Y, Z)} {A : Set X} {B : Set Y} {C : Set Z}
    (f : C(X, Y)) (hf : Set.MapsTo f A B) (h : HomotopicOfPairs g₀ g₁ B C) :
    HomotopicOfPairs (g₀.comp f) (g₁.comp f) A C := by
  obtain ⟨H, h0, h1, hH⟩ := exists_map_of_homotopicOfPairs h
  exact homotopicOfPairs_of_map (H.comp (ContinuousMap.prodMap (ContinuousMap.id I) f))
    (fun x => h0 (f x)) (fun x => h1 (f x)) fun t x hx => hH t (f x) (hf hx)

/-- Every pointed space is homotopy equivalent to itself as a pointed space. -/
theorem nonempty_basedHomotopyEquiv_refl (x₀ : X) : Nonempty (BasedHomotopyEquiv x₀ x₀) :=
  ⟨⟨⟨ContinuousMap.id X, rfl⟩, ⟨ContinuousMap.id X, rfl⟩,
    HomotopicWith.refl _ fun _ hx => hx, HomotopicWith.refl _ fun _ hx => hx⟩⟩

/-- Homotopy equivalence of pointed spaces is symmetric. -/
theorem nonempty_basedHomotopyEquiv_symm {x₀ : X} {y₀ : Y}
    (h : Nonempty (BasedHomotopyEquiv x₀ y₀)) : Nonempty (BasedHomotopyEquiv y₀ x₀) := by
  obtain ⟨e⟩ := h
  exact ⟨⟨e.invFun, e.toFun, e.right_inv, e.left_inv⟩⟩

/-- Homotopy equivalence of pointed spaces is transitive. -/
theorem nonempty_basedHomotopyEquiv_trans {x₀ : X} {y₀ : Y} {z₀ : Z}
    (h : Nonempty (BasedHomotopyEquiv x₀ y₀)) (h' : Nonempty (BasedHomotopyEquiv y₀ z₀)) :
    Nonempty (BasedHomotopyEquiv x₀ z₀) := by
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := h'
  have hf : Set.MapsTo e.toFun.1 {x₀} {y₀} := fun x hx => by
    rw [Set.mem_singleton_iff] at hx ⊢
    rw [hx, e.toFun.2]
  have hg : Set.MapsTo e.invFun.1 {y₀} {x₀} := fun y hy => by
    rw [Set.mem_singleton_iff] at hy ⊢
    rw [hy, e.invFun.2]
  have hf' : Set.MapsTo e'.toFun.1 {y₀} {z₀} := fun y hy => by
    rw [Set.mem_singleton_iff] at hy ⊢
    rw [hy, e'.toFun.2]
  have hg' : Set.MapsTo e'.invFun.1 {z₀} {y₀} := fun z hz => by
    rw [Set.mem_singleton_iff] at hz ⊢
    rw [hz, e'.invFun.2]
  refine ⟨⟨⟨e'.toFun.1.comp e.toFun.1, ?_⟩, ⟨e.invFun.1.comp e'.invFun.1, ?_⟩, ?_, ?_⟩⟩
  · rw [ContinuousMap.comp_apply, e.toFun.2, e'.toFun.2]
  · rw [ContinuousMap.comp_apply, e'.invFun.2, e.invFun.2]
  · have h1 : HomotopicOfPairs
        (e.invFun.1.comp ((e'.invFun.1.comp e'.toFun.1).comp e.toFun.1))
        (e.invFun.1.comp ((ContinuousMap.id Y).comp e.toFun.1)) {x₀} {x₀} :=
      homotopicOfPairs_comp_left _ hg (homotopicOfPairs_comp_right _ hf e'.left_inv)
    exact HomotopicWith.trans h1 e.left_inv
  · have h1 : HomotopicOfPairs
        (e'.toFun.1.comp ((e.toFun.1.comp e.invFun.1).comp e'.invFun.1))
        (e'.toFun.1.comp ((ContinuousMap.id Y).comp e'.invFun.1)) {z₀} {z₀} :=
      homotopicOfPairs_comp_left _ hf' (homotopicOfPairs_comp_right _ hg' e.right_inv)
    exact HomotopicWith.trans h1 e'.right_inv

end ContinuousMap
