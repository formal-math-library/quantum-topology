/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.RowTree

/-!
# A window inside a row

In the tree of a row a window is two slits with the gap before them, and this gap hangs on the
slit before it or on the left corner.  So a linear relation between trees of windows, after a
morphism of their two induced objects, is the same relation between trees of rows.

## Main definitions

* `StateSum.slotsWhisker`: a morphism at the end of a part of a row, with the induced objects of
  its slits at its side.
* `StateSum.RowSlot.setGap`: another gap after a slit.

## Main results

* `StateSum.slotsMap_comp_slotsWhisker`: the tree of a part of a row is natural in its end.
* `StateSum.slotMap_window`, `StateSum.rowVector_window`: a relation of windows inside a row.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat
  TensorCat.Grading.GCentre

universe u u₁ v₁ w

noncomputable section

namespace StateSum

variable {J I₀ : Type*}

/-- The slit `x` with another gap after it. -/
def RowSlot.setGap (x : RowSlot J I₀) (across up down : J) (i i' : I₀) : RowSlot J I₀ :=
  ⟨x.cut, x.upRight, across, up, down, ![x.state 0, x.state 1, i, i']⟩

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} (S S' : J → C)
  (D : ∀ j, TraceDual tr (S j) (S' j)) (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c))
  (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b)) [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] {G : Type w} [Group G] [DecidableEq G] {γ : Grading G C} {n : G → ℕ}
  {R : ∀ g, Fin (n g) → C} (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] {deg : J → G}
  (hS : ∀ j, γ.component (deg j) (S j))

variable (R) in
/-- The morphism `φ` with the induced objects of the slits `ts` at its side. -/
def slotsWhisker : ∀ (ts : List (G × J × J)) {X Y : C} (_ : X ⟶ Y),
    slotsObj S S' R ts X ⟶ slotsObj S S' R ts Y
  | [], _, _, φ => φ
  | t :: ts, _, _, φ => slotsWhisker ts φ ▷ cutObj S S' R t

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The tree of a part of a row is natural in its end. -/
theorem slotsMap_comp_slotsWhisker : ∀ (ts : List (G × J × J)) (x : ℕ → RowSlot J I₀) {X Y : C}
    (e : ∀ u d, S u ⊗ S d ⟶ X) (φ : X ⟶ Y) (up down : J),
    slotsMap S S' D B B' hR hS ts x e up down ≫ slotsWhisker S S' R ts φ =
      slotsMap S S' D B B' hR hS ts x (fun u d => e u d ≫ φ) up down
  | [], _, _, _, _, _, _, _ => rfl
  | t :: ts, x, _, _, e, φ, up, down => by
    have key : ∀ {W P Q A A' T : C} (g : W ⟶ P ⊗ Q) (f : P ⟶ A) (b : Q ⟶ T) (h : A ⟶ A'),
        (g ≫ (f ⊗ₘ b)) ≫ h ▷ T = g ≫ ((f ≫ h) ⊗ₘ b) := fun g f b h => by
      simp [← tensorHom_id]
    simp only [slotsMap, slotsWhisker, ← slotsMap_comp_slotsWhisker ts]
    exact key _ _ _ _

/-- **A relation of windows behind a slit**: if the gap and what follows it, after `φ`, is a
linear combination of others, then so is the slit with that gap. -/
theorem slotMap_window (t : G × J × J) (up down : J) (x : RowSlot J I₀) {X Y : C}
    (F : S x.nextUp ⊗ S x.nextLow ⟶ X) (φ : X ⟶ Y) {ι : Type*} (s : Finset ι) (c : ι → k)
    (across u' d' : ι → J) (i i' : ι → I₀) (F' : ∀ j, S (u' j) ⊗ S (d' j) ⟶ Y)
    (h : gapMap S S' D B B' x.upRight x.across x.cut x.nextUp x.nextLow (x.state 2) (x.state 3) ≫
        (F ≫ φ) ▷ S' x.cut =
      ∑ j ∈ s, c j • (gapMap S S' D B B' x.upRight (across j) x.cut (u' j) (d' j) (i j) (i' j) ≫
        F' j ▷ S' x.cut)) :
    slotMap S S' D B B' t.2.1 t.2.2 up down x ≫
        ((F ≫ φ) ⊗ₘ cutIota S S' D hR hS t x.cut) =
      ∑ j ∈ s, c j • (slotMap S S' D B B' t.2.1 t.2.2 up down
          (x.setGap (across j) (u' j) (d' j) (i j) (i' j)) ≫
        (F' j ⊗ₘ cutIota S S' D hR hS t x.cut)) := by
  have key : ∀ (y : RowSlot J I₀) {Z : C} (P : S y.nextUp ⊗ S y.nextLow ⟶ Z),
      slotMap S S' D B B' t.2.1 t.2.2 up down y ≫ (P ⊗ₘ cutIota S S' D hR hS t y.cut) =
        (vec012 S S' D B B' y.upRight up t.2.1 (y.state 0) ⊗ₘ
            vec021 S S' D B B' t.2.2 y.cut down (y.state 1)) ⊗≫
          (gapMap S S' D B B' y.upRight y.across y.cut y.nextUp y.nextLow (y.state 2) (y.state 3) ≫
              P ▷ S' y.cut) ▷ ((S t.2.1 ⊗ S' t.2.2) ⊗ S y.cut) ⊗≫
            Z ◁ cutIota S S' D hR hS t y.cut := by
    intro y Z P
    simp only [slotMap, node, MonoidalCategory.tensorHom_def P]
    monoidal
  rw [key x (F ≫ φ), h]
  simp only [monoidalComp, sum_whiskerRight, MonoidalLinear.smul_whiskerRight,
    Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  exact (key (x.setGap (across j) (u' j) (d' j) (i j) (i' j)) (F' j)).symm

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **A relation of windows at the left of a row**: if the first gap and what follows it, after
`φ`, is a linear combination of others, then so is the row. -/
theorem rowVector_window [DecidableEq J] (r : RimLabels J) (ts : List (G × J × J))
    (x : RowLabels J I₀) {Y : C}
    (φ : slotsObj S S' R ts ((S r.topRight ⊗ S r.rightSide) ⊗ S r.bottomRight) ⟶ Y)
    {ι : Type*} (s : Finset ι) (c : ι → k) (across u' d' : ι → J) (i i' : ι → I₀)
    (F' : ∀ j, S (u' j) ⊗ S (d' j) ⟶ Y)
    (h : gapMap S S' D B B' r.topLeft x.firstAcross x.firstLow x.firstUp x.firstDown
          (x.state 0) (x.state 1) ≫
        (slotsMap S S' D B B' hR hS ts x.slot (rowEnd S S' D B B' r (x.state 3)) x.firstUp
          x.firstDown ≫ φ) ▷ S' x.firstLow =
      ∑ j ∈ s, c j • (gapMap S S' D B B' r.topLeft (across j) x.firstLow (u' j) (d' j) (i j)
          (i' j) ≫ F' j ▷ S' x.firstLow)) :
    rowVector S S' D B B' hR hS r ts x ≫ φ ▷ (S' r.bottomLeft ⊗ S' r.leftSide) =
      ∑ j ∈ s, c j • (gapMap S S' D B B' r.topLeft (across j) x.firstLow (u' j) (d' j) (i j)
          (i' j) ≫ (F' j ⊗ₘ vec210 S S' D B B' r.leftSide x.firstLow r.bottomLeft (x.state 2))) := by
  simp only [rowVector, MonoidalCategory.tensorHom_def, Category.assoc, whisker_exchange]
  rw [← comp_whiskerRight_assoc, reassoc_of% h]
  simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc]

end StateSum
