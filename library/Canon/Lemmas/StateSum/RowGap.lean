/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.RowLetter
import Canon.Lemmas.StateSum.RowWindow
import Canon.Lemmas.StateSum.WindowRow

/-!
# A gap of a row with everything after it

The tree of a gap with the slits after it is a row without its left corner.  Its first slit and
the gap after that slit carry such a tree for the remaining slits, so a linear relation at the
window of a letter goes up slit by slit to the whole row.

## Main definitions

* `StateSum.gapRow`: the tree of a gap with the slits after it.
* `StateSum.RowLabels.tail`, `StateSum.RowLabels.consGap`: without the first slit, and back.
* `StateSum.RowLabels.shift`, `StateSum.RowLabels.replace`: without the first slits, and back.

## Main results

* `StateSum.gapRow_window`: a relation after the first slit is one with it.
* `StateSum.gapRow_letter`: a relation at the window of a letter is one of the whole row.
* `StateSum.RowLabels.replace_shift`: rows that agree before a window.
* `StateSum.rowVector_gapRow`: a relation at the left corner is one of rows.
* `StateSum.gapRow_pair`, `StateSum.letterMap_pushBlock`, `StateSum.pushBlock_letterMap`: a row
  at the window of a letter.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat
  TensorCat.Grading.GCentre

universe u u₁ v₁ w

noncomputable section

namespace StateSum

variable {J I₀ : Type*}

/-- The labels of a row without its first slit. -/
def RowLabels.tail (x : RowLabels J I₀) : RowLabels J I₀ :=
  ⟨(x.slot 0).cut, (x.slot 0).across, (x.slot 0).nextUp, (x.slot 0).nextLow,
    fun i => x.slot (i + 1), ![(x.slot 0).state 2, (x.slot 0).state 3, x.state 2, x.state 3]⟩

/-- The first gap and the first slit of `x` in front of the row `z`. -/
def RowLabels.consGap (x z : RowLabels J I₀) : RowLabels J I₀ :=
  ⟨x.firstLow, x.firstAcross, x.firstUp, x.firstDown,
    fun | 0 => (x.slot 0).setGap z.firstAcross z.firstUp z.firstDown (z.state 0) (z.state 1)
        | i + 1 => z.slot i,
    x.state⟩

/-- The top of the gap after `i` slits of a row with the top `p` at its left. -/
def RowLabels.topAt (x : RowLabels J I₀) (p : J) : ℕ → J
  | 0 => p
  | i + 1 => (x.slot i).upRight

/-- The bottom of the gap after `i` slits of a row with the bottom `low` at its left. -/
def RowLabels.lowAt (x : RowLabels J I₀) (low : J) : ℕ → J
  | 0 => low
  | i + 1 => (x.slot i).cut

/-- The labels of a row without its first `i` slits. -/
def RowLabels.shift : ℕ → RowLabels J I₀ → RowLabels J I₀
  | 0, x => x
  | i + 1, x => RowLabels.shift i x.tail

/-- The first `i` slits of `x` in front of the row `z`. -/
def RowLabels.replace : ℕ → RowLabels J I₀ → RowLabels J I₀ → RowLabels J I₀
  | 0, _, z => z
  | i + 1, x, z => x.consGap (RowLabels.replace i x.tail z)

theorem RowLabels.topAt_tail (x : RowLabels J I₀) (p : J) :
    ∀ i, x.tail.topAt (x.slot 0).upRight i = x.topAt p (i + 1)
  | 0 => rfl
  | _ + 1 => rfl

theorem RowLabels.lowAt_tail (x : RowLabels J I₀) (low : J) :
    ∀ i, x.tail.lowAt (x.slot 0).cut i = x.lowAt low (i + 1)
  | 0 => rfl
  | _ + 1 => rfl

/-- **A row that agrees with `x` up to the gap after `i` slits** is `x` with its own end put in
place of that of `x`. -/
theorem RowLabels.replace_shift : ∀ (i : ℕ) (x y : RowLabels J I₀),
    (0 < i → (x.firstLow = y.firstLow ∧ x.firstAcross = y.firstAcross ∧ x.firstUp = y.firstUp ∧
      x.firstDown = y.firstDown ∧ x.state = y.state)) →
    (∀ l < i, (x.slot l).cut = (y.slot l).cut ∧ (x.slot l).upRight = (y.slot l).upRight ∧
      (x.slot l).state 0 = (y.slot l).state 0 ∧ (x.slot l).state 1 = (y.slot l).state 1) →
    (∀ l, l + 1 < i → x.slot l = y.slot l) →
    x.replace i (y.shift i) = y
  | 0, _, _, _, _, _ => rfl
  | i + 1, x, y, h, hh, hg => by
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h i.succ_pos
    obtain ⟨hc, hu, hs₀, hs₁⟩ := hh 0 i.succ_pos
    rw [RowLabels.replace, RowLabels.shift, RowLabels.replace_shift i x.tail y.tail
      (fun hi => by
        obtain e := hg 0 (Nat.succ_lt_succ hi)
        simp only [RowLabels.tail, e, h₅, and_self])
      (fun l hl => hh (l + 1) (Nat.succ_lt_succ hl))
      (fun l hl => hg (l + 1) (Nat.succ_lt_succ hl))]
    obtain ⟨_, _, _, _, _, _⟩ := y
    simp only [RowLabels.consGap, RowLabels.mk.injEq]
    refine ⟨h₁, h₂, h₃, h₄, funext fun l => ?_, h₅⟩
    match l with
    | 0 =>
      simp only [RowSlot.setGap, RowLabels.tail, hc, hu, hs₀, hs₁, Matrix.cons_val]
      exact congrArg (RowSlot.mk _ _ _ _ _) (funext fun q => by fin_cases q <;> rfl)
    | l + 1 => rfl

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} (S S' : J → C)
  (D : ∀ j, TraceDual tr (S j) (S' j)) (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c))
  (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b)) [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] {G : Type w} [Group G] [DecidableEq G] {γ : Grading G C} {n : G → ℕ}
  {R : ∀ g, Fin (n g) → C} (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] {deg : J → G}
  (hS : ∀ j, γ.component (deg j) (S j))

/-- **The tree of a gap with the slits after it**, from the side at the top of the gap into the
sides after it and the side `low` at its bottom; the label `firstLow` of `x` is not used. -/
def gapRow (p low : J) (ts : List (G × J × J)) {X : C} (e : ∀ u d, S u ⊗ S d ⟶ X)
    (x : RowLabels J I₀) : S p ⟶ slotsObj S S' R ts X ⊗ S' low :=
  gapMap S S' D B B' p x.firstAcross low x.firstUp x.firstDown (x.state 0) (x.state 1) ≫
    slotsMap S S' D B B' hR hS ts x.slot e x.firstUp x.firstDown ▷ S' low

/-- **A relation behind the first slit**: if the rows behind it, after `φ`, are a linear
combination of rows, then so are those with it. -/
theorem gapRow_window (p low : J) (t : G × J × J) (ts ts' : List (G × J × J)) {X : C}
    (e : ∀ u d, S u ⊗ S d ⟶ X) (x : RowLabels J I₀)
    (φ : slotsObj S S' R ts X ⟶ slotsObj S S' R ts' X) {ι : Type*} (s : Finset ι) (c : ι → k)
    (z : ι → RowLabels J I₀)
    (h : gapRow S S' D B B' hR hS (x.slot 0).upRight (x.slot 0).cut ts e x.tail ≫
        φ ▷ S' (x.slot 0).cut =
      ∑ j ∈ s, c j • gapRow S S' D B B' hR hS (x.slot 0).upRight (x.slot 0).cut ts' e (z j)) :
    gapRow S S' D B B' hR hS p low (t :: ts) e x ≫ φ ▷ cutObj S S' R t ▷ S' low =
      ∑ j ∈ s, c j • gapRow S S' D B B' hR hS p low (t :: ts') e (x.consGap (z j)) := by
  have h' := slotMap_window S S' D B B' hR hS t x.firstUp x.firstDown (x.slot 0)
    (slotsMap S S' D B B' hR hS ts (fun i => x.slot (i + 1)) e (x.slot 0).nextUp
      (x.slot 0).nextLow)
    φ s c (fun j => (z j).firstAcross) (fun j => (z j).firstUp) (fun j => (z j).firstDown)
    (fun j => (z j).state 0) (fun j => (z j).state 1)
    (fun j => slotsMap S S' D B B' hR hS ts' (z j).slot e (z j).firstUp (z j).firstDown)
    (by
      rw [comp_whiskerRight]
      exact (Category.assoc _ _ _).symm.trans h)
  have key : ∀ {A A' P Q Y Y' T L W : C} (g : W ⟶ A ⊗ L) (m : A ⟶ P ⊗ Q) (f : P ⟶ Y)
      (b : Q ⟶ T) (ψ : Y ⟶ Y') (_ : A' = Y' ⊗ T),
      (g ≫ (m ≫ (f ⊗ₘ b)) ▷ L) ≫ ψ ▷ T ▷ L = g ≫ (m ≫ ((f ≫ ψ) ⊗ₘ b)) ▷ L :=
    fun g m f b ψ _ => by
      rw [Category.assoc, ← comp_whiskerRight, Category.assoc, ← tensorHom_id ψ,
        tensorHom_comp_tensorHom, Category.comp_id]
  refine (key (A' := slotsObj S S' R ts' X ⊗ cutObj S S' R t) _ _ _ _ φ rfl).trans ?_
  rw [h']
  simp only [sum_whiskerRight, MonoidalLinear.smul_whiskerRight, Preadditive.comp_sum,
    Linear.comp_smul]
  rfl

/-- **A relation at the window of a letter** is one of the whole row. -/
theorem gapRow_letter [PivotalCategoryB C] (b : Bool) :
    ∀ (i : ℕ) (ts : List (G × J × J)) (p low : J) {X : C} (e : ∀ u d, S u ⊗ S d ⟶ X)
      (x : RowLabels J I₀) {ι : Type*} (s : Finset ι) (c : ι → k) (z : ι → RowLabels J I₀),
      i < ts.length →
      gapRow S S' D B B' hR hS (x.topAt p i) (x.lowAt low i) (ts.drop i) e (x.shift i) ≫
          letterMap deg hR D hS 0 b (ts.drop i) X ▷ S' (x.lowAt low i) =
        ∑ j ∈ s, c j • gapRow S S' D B B' hR hS (x.topAt p i) (x.lowAt low i)
          (letterRow deg 0 b (ts.drop i)) e (z j) →
      gapRow S S' D B B' hR hS p low ts e x ≫ letterMap deg hR D hS i b ts X ▷ S' low =
        ∑ j ∈ s, c j • gapRow S S' D B B' hR hS p low (letterRow deg i b ts) e (x.replace i (z j))
  | 0, _, _, _, _, _, _, _, _, _, _, _, h => h
  | i + 1, [], _, _, _, _, _, _, _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | i + 1, t :: ts, p, low, X, e, x, _, s, c, z, hi, h => by
    have ih := gapRow_letter b i ts (x.slot 0).upRight (x.slot 0).cut e x.tail s c z
      (Nat.lt_of_succ_lt_succ hi) (by rw [x.topAt_tail p, x.lowAt_tail low]; exact h)
    exact gapRow_window S S' D B B' hR hS p low t ts (letterRow deg i b ts) e x
      (letterMap deg hR D hS i b ts X) s c (fun j => x.tail.replace i (z j)) ih

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **A relation at the left corner** is one of rows. -/
theorem rowVector_gapRow [DecidableEq J] (r : RimLabels J) (ts ts' : List (G × J × J))
    (x : RowLabels J I₀)
    (φ : slotsObj S S' R ts ((S r.topRight ⊗ S r.rightSide) ⊗ S r.bottomRight) ⟶
      slotsObj S S' R ts' ((S r.topRight ⊗ S r.rightSide) ⊗ S r.bottomRight))
    {ι : Type*} (s : Finset ι) (c : ι → k) (z : ι → RowLabels J I₀)
    (hz : ∀ j ∈ s, (z j).firstLow = x.firstLow ∧ (z j).state 2 = x.state 2 ∧
      (z j).state 3 = x.state 3)
    (h : gapRow S S' D B B' hR hS r.topLeft x.firstLow ts (rowEnd S S' D B B' r (x.state 3)) x ≫
        φ ▷ S' x.firstLow =
      ∑ j ∈ s, c j • gapRow S S' D B B' hR hS r.topLeft x.firstLow ts'
        (rowEnd S S' D B B' r (x.state 3)) (z j)) :
    rowVector S S' D B B' hR hS r ts x ≫ φ ▷ (S' r.bottomLeft ⊗ S' r.leftSide) =
      ∑ j ∈ s, c j • rowVector S S' D B B' hR hS r ts' (z j) := by
  refine (rowVector_window S S' D B B' hR hS r ts x φ s c (fun j => (z j).firstAcross)
    (fun j => (z j).firstUp) (fun j => (z j).firstDown) (fun j => (z j).state 0)
    (fun j => (z j).state 1)
    (fun j => slotsMap S S' D B B' hR hS ts' (z j).slot (rowEnd S S' D B B' r (x.state 3))
      (z j).firstUp (z j).firstDown) ?_).trans
    (Finset.sum_congr rfl fun j hj => congrArg _ ?_)
  · rw [comp_whiskerRight]
    exact (Category.assoc _ _ _).symm.trans h
  · rw [rowVector, (hz j hj).1, (hz j hj).2.1, (hz j hj).2.2]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- At the window of a letter a row is the tree of two slits in front of the rest. -/
theorem gapRow_pair (p low : J) (t t' : G × J × J) (ts : List (G × J × J)) {X : C}
    (e : ∀ u d, S u ⊗ S d ⟶ X) (x : RowLabels J I₀) :
    gapRow S S' D B B' hR hS p low (t :: t' :: ts) e x =
      pairRow S S' D B B' hR hS t t'
        (slotsMap S S' D B B' hR hS ts (fun i => x.slot (i + 2)) e)
        p x.firstAcross low x.firstUp x.firstDown (x.state 0) (x.state 1)
        (x.slot 0) (x.slot 1) :=
  rfl

omit [DecidableEq G] [MonoidalLinear k C] in
/-- A first letter `false` is the push of the right block. -/
theorem letterMap_pushBlock [PivotalCategoryB C]
    (t t' : G × J × J) (ts : List (G × J × J)) (X : C) :
    letterMap deg hR D hS 0 false (t :: t' :: ts) X =
      pushBlock S S' hR t t' (t'.1 * slotDegree deg t) (slotsObj S S' R ts X)
        (component_cutObj deg hR D hS t) rfl :=
  rfl

omit [DecidableEq G] in
/-- A first letter `true` undoes the push. -/
theorem pushBlock_letterMap [PivotalCategoryB C] (t₁ t₂ : G × J × J) (ts : List (G × J × J))
    (X : C) :
    pushBlock S S' hR t₂ (t₁.1 * (slotDegree deg t₂)⁻¹, t₁.2) t₁.1 (slotsObj S S' R ts X)
        (component_cutObj deg hR D hS t₂) (inv_mul_cancel_right _ _) ≫
      letterMap deg hR D hS 0 true (t₁ :: t₂ :: ts) X = 𝟙 _ := by
  simp only [pushBlock, letterMap, Category.assoc, slotsObj]
  erw [Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, segHom_segInv]
  erw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id]

end StateSum
