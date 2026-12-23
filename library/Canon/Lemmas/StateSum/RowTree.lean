/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.Rotation
import Canon.Lemmas.TensorCat.GCentre.Segment

/-!
# The vector of a labelled row of slits

A hexagon with the corners `bottom`, `leftDown`, `leftUp`, `top`, `rightUp`, `rightDown` has some
slits in a row, every one with a left and a right end, and the triangles join the slits and the
gaps between them to the top and the bottom.  Cut open from the bottom to the right end of every
slit it is a polygon, so labels and states give a tree of vectors from the side `leftUp top` into
the product of the other sides.  The block at a slit, the cut on both of its outer sides, goes into
the induced object of the degree of the cut at the two labels of the slit.  This gives a vector in
one space for all labels of inner sides and all states.

The corners of a triangle increase in the order `bottom`, left ends, right lower corner, left
corners, right ends, `rightUp`, `top`, as in the window of a crossing.

## Main definitions

* `StateSum.RowSlot`: what a slit has to itself and the gap after it.
* `StateSum.gapMap`, `StateSum.slotMap`: the trees of a gap and of a slit with the gap after it.
* `StateSum.cutIota`: a block into its induced object.
* `StateSum.slotsMap`: the tree of a part of a row, in front of any morphism at its end.
* `StateSum.RowLabels`, `StateSum.rowVector`: the vector of a row.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat
  TensorCat.Grading.GCentre

universe u u₁ v₁ w

noncomputable section

namespace StateSum

/-- The inner labels and the states at a slit and the gap after it, but the halves of the slit. -/
structure RowSlot (J I₀ : Type*) where
  /-- The cut, from the bottom to the right end. -/
  cut : J
  /-- The side from the right end to the top. -/
  upRight : J
  /-- The side across the gap, from the next left end to the right end. -/
  across : J
  /-- The side from the next left end to the top. -/
  nextUp : J
  /-- The side from the bottom to the next left end. -/
  nextLow : J
  /-- The states above and below the slit, then above and below the gap. -/
  state : Fin 4 → I₀

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {J : Type*} (S S' : J → C)
  (D : ∀ j, TraceDual tr (S j) (S' j)) {I₀ : Type*} (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c))
  (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))

/-- The block of a slit with the labels `hi` and `lo` cut at the label `j`. -/
abbrev cutBlock (hi lo j : J) : C :=
  S' j ⊗ (S hi ⊗ S' lo) ⊗ S j

/-- The tree of a gap: from the side between its left corner and the top, into the sides to its
right corner and the side between the left corner and the bottom. -/
def gapMap (p across low up down : J) (i i' : I₀) : S p ⟶ (S up ⊗ S down) ⊗ S' low :=
  node (vec102 S S' D B B' p up across i) (𝟙 (S up)) (vec201 S S' D B B' across low down i') ≫
    (α_ (S up) (S down) (S' low)).inv

/-- The tree of a slit and the gap after it, from the sides to its left end. -/
def slotMap (hi lo up down : J) (x : RowSlot J I₀) :
    S up ⊗ S down ⟶ (S x.nextUp ⊗ S x.nextLow) ⊗ cutBlock S S' hi lo x.cut :=
  (node (vec012 S S' D B B' x.upRight up hi (x.state 0))
      (gapMap S S' D B B' x.upRight x.across x.cut x.nextUp x.nextLow (x.state 2) (x.state 3))
      (𝟙 (S hi)) ⊗ₘ
    vec021 S S' D B B' lo x.cut down (x.state 1)) ⊗≫
    𝟙 ((S x.nextUp ⊗ S x.nextLow) ⊗ cutBlock S S' hi lo x.cut)

variable [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] {G : Type w}
  [Group G] [DecidableEq G] {γ : Grading G C} {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] {deg : J → G}
  (hS : ∀ j, γ.component (deg j) (S j))

variable (R) in
/-- The induced object at a slit, of the degree of its cut and at its two labels. -/
abbrev cutObj (t : G × J × J) : C :=
  indObj (R t.1) (duals (R t.1)) (S t.2.1 ⊗ S' t.2.2)

/-- A block into the induced object of the degree `t.1`; zero when the cut has another degree. -/
def cutIota (t : G × J × J) (j : J) : cutBlock S S' t.2.1 t.2.2 j ⟶ cutObj S S' R t :=
  if e : deg j = t.1 then
    letI := (D j).exactPairing
    segIota (hR t.1) (S t.2.1 ⊗ S' t.2.2) (S j) (e ▸ hS j) (S' j)
  else 0

variable (R) in
/-- The object `X` with the induced objects of a list of slits, the last one first, on its
right. -/
def slotsObj : List (G × J × J) → C → C
  | [], X => X
  | t :: ts, X => slotsObj ts X ⊗ cutObj S S' R t

/-- **The tree of a part of a row** with the slits `ts`, in front of the morphisms `e` at the sides
after it. -/
def slotsMap : ∀ (ts : List (G × J × J)) (_ : ℕ → RowSlot J I₀) {X : C}
    (_ : ∀ u d, S u ⊗ S d ⟶ X) (up down : J), S up ⊗ S down ⟶ slotsObj S S' R ts X
  | [], _, _, e, up, down => e up down
  | t :: ts, x, _, e, up, down =>
    slotMap S S' D B B' t.2.1 t.2.2 up down (x 0) ≫
      (slotsMap ts (fun i => x (i + 1)) e (x 0).nextUp (x 0).nextLow ⊗ₘ
        cutIota S S' D hR hS t (x 0).cut)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [DecidableEq G] [Group G] in
/-- The objects of a part of a row in front of those of another part are those of both parts. -/
theorem slotsObj_append : ∀ (ts ts' : List (G × J × J)) (X : C),
    slotsObj S S' R ts (slotsObj S S' R ts' X) = slotsObj S S' R (ts ++ ts') X
  | [], _, _ => rfl
  | _ :: ts, ts', X => congrArg (· ⊗ _) (slotsObj_append ts ts' X)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The tree of two parts of a row, one after the other, is that of both. -/
theorem slotsMap_append : ∀ (ts ts' : List (G × J × J)) (x : ℕ → RowSlot J I₀) {X : C}
    (e : ∀ u d, S u ⊗ S d ⟶ X) (up down : J),
    slotsMap S S' D B B' hR hS ts x
        (slotsMap S S' D B B' hR hS ts' (fun i => x (ts.length + i)) e) up down ≫
      eqToHom (slotsObj_append S S' ts ts' X) =
      slotsMap S S' D B B' hR hS (ts ++ ts') x e up down
  | [], ts', x, _, e, up, down => by
    simp only [slotsMap, List.nil_append, List.length_nil, Nat.zero_add]
    exact Category.comp_id _
  | t :: ts, ts', x, X, e, up, down => by
    have ih := slotsMap_append ts ts' (fun i => x (i + 1)) e (x 0).nextUp (x 0).nextLow
    have key : ∀ {A A' P Q W T : C} (h : A = A') (g : W ⟶ P ⊗ Q) (f : P ⟶ A) (c : Q ⟶ T),
        (g ≫ (f ⊗ₘ c)) ≫ eqToHom (congrArg (· ⊗ T) h) = g ≫ ((f ≫ eqToHom h) ⊗ₘ c) := by
      rintro A _ P Q W T rfl g f c
      simp
    simp only [slotsMap, List.cons_append, List.length_cons, ← ih, Nat.add_right_comm _ 1]
    exact key (slotsObj_append S S' ts ts' X) _ _ _

theorem slotsMap_sum_smul {ι : Type*} (s : Finset ι) (c : ι → k) :
    ∀ (ts : List (G × J × J)) (x : ℕ → RowSlot J I₀) {X : C}
      (e : ι → ∀ u d, S u ⊗ S d ⟶ X) (up down : J),
    slotsMap S S' D B B' hR hS ts x (fun u d => ∑ i ∈ s, c i • e i u d) up down =
      ∑ i ∈ s, c i • slotsMap S S' D B B' hR hS ts x (e i) up down
  | [], _, _, _, _, _ => rfl
  | t :: ts, x, _, e, up, down => by
    simp only [slotsMap]
    rw [slotsMap_sum_smul s c ts (fun i => x (i + 1)) e]
    simp only [MonoidalCategory.tensorHom_def, sum_whiskerRight, Preadditive.sum_comp,
      MonoidalLinear.smul_whiskerRight, Linear.smul_comp]
    exact (Preadditive.comp_sum _ _ _).trans
      (Finset.sum_congr rfl fun _ _ => Linear.comp_smul _ _ _ _ _ _)

/-- The labels on the six sides of the rim of a row. -/
structure RimLabels (J : Type*) where
  /-- From the left upper corner to the top. -/
  topLeft : J
  /-- From the left lower to the left upper corner. -/
  leftSide : J
  /-- From the bottom to the left lower corner. -/
  bottomLeft : J
  /-- From the bottom to the right lower corner. -/
  bottomRight : J
  /-- From the right lower to the right upper corner. -/
  rightSide : J
  /-- From the right upper corner to the top. -/
  topRight : J

/-- The inner labels and the states of a row. -/
structure RowLabels (J I₀ : Type*) where
  /-- The side from the bottom to the left upper corner. -/
  firstLow : J
  /-- The side across the first gap. -/
  firstAcross : J
  /-- The side from the right corner of the first gap to the top. -/
  firstUp : J
  /-- The side from the bottom to the right corner of the first gap. -/
  firstDown : J
  /-- The slits with the gaps after them, from the left. -/
  slot : ℕ → RowSlot J I₀
  /-- The states above and below the first gap, then at the left and at the right corner. -/
  state : Fin 4 → I₀

/-- The end of a row: the triangle at the right upper corner. -/
def rowEnd [DecidableEq J] (r : RimLabels J) (i : I₀) (up down : J) :
    S up ⊗ S down ⟶ (S r.topRight ⊗ S r.rightSide) ⊗ S r.bottomRight :=
  if h : down = r.bottomRight then vec012 S S' D B B' r.topRight up r.rightSide i ⊗ₘ
    eqToHom (congrArg S h) else 0

/-- **The vector of a row**: from the side at the left upper corner into the other five sides of
the rim and the induced objects of its slits. -/
def rowVector [DecidableEq J] (r : RimLabels J) (ts : List (G × J × J)) (x : RowLabels J I₀) :
    S r.topLeft ⟶
      slotsObj S S' R ts ((S r.topRight ⊗ S r.rightSide) ⊗ S r.bottomRight) ⊗
        (S' r.bottomLeft ⊗ S' r.leftSide) :=
  gapMap S S' D B B' r.topLeft x.firstAcross x.firstLow x.firstUp x.firstDown
      (x.state 0) (x.state 1) ≫
    (slotsMap S S' D B B' hR hS ts x.slot (rowEnd S S' D B B' r (x.state 3)) x.firstUp x.firstDown ⊗ₘ
      vec210 S S' D B B' r.leftSide x.firstLow r.bottomLeft (x.state 2))

end StateSum
