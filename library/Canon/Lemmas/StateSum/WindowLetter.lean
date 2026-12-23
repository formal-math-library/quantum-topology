/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.RowFrame
import Canon.Lemmas.StateSum.RowGap

/-!
# A letter on the labels of a row

The labels of a window before and after a crossing are labels of a row at its first two slits.
The two trees of the window, with the blocks in the induced objects, are the row before the
letter followed by the push, and the row after it.

## Main definitions

* `StateSum.windowStartLabels`, `StateSum.windowEndLabels`: the labels of a row at a window.

## Main results

* `StateSum.component_slotsObj`: the degree of the objects of a part of a row.
* `StateSum.gapRow_windowStartLabels`, `StateSum.gapRow_windowEndLabels`: the two rows.
* `StateSum.gapRow_windowStartLabels_letterMap`, `StateSum.windowTree0_windowInto_letterMap`: the
  two letters on the window before the crossing.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat
  TensorCat.Grading.GCentre

universe u u₁ v₁ w

noncomputable section

namespace StateSum

variable {J I₀ : Type*}

/-- The labels of a row that begins with the window before a crossing, `y` behind it. -/
def windowStartLabels (L : WindowLabels J) (ℓ : Fin 9 → J) (r : Fin 10 → I₀)
    (y : RowLabels J I₀) : RowLabels J I₀ :=
  ⟨L.pb, ℓ 0, ℓ 2, ℓ 1,
    fun | 0 => ⟨L.bb, ℓ 4, ℓ 3, ℓ 8, ℓ 6, ![r 3, r 2, r 5, r 4]⟩
        | 1 => ⟨ℓ 5, L.et, ℓ 7, L.qt, L.bq, ![r 7, r 6, r 9, r 8]⟩
        | l + 2 => y.slot l,
    ![r 1, r 0, y.state 2, y.state 3]⟩

/-- The labels of a row that begins with the window after a crossing, `y` behind it. -/
def windowEndLabels (L : WindowLabels J) (ℓ : Fin 9 → J) (r : Fin 10 → I₀)
    (y : RowLabels J I₀) : RowLabels J I₀ :=
  ⟨L.pb, ℓ 2, ℓ 8, ℓ 0,
    fun | 0 => ⟨ℓ 4, L.et, ℓ 3, ℓ 6, ℓ 1, ![r 7, r 0, r 4, r 3]⟩
        | 1 => ⟨L.bb, ℓ 7, ℓ 5, L.qt, L.bq, ![r 6, r 2, r 9, r 8]⟩
        | l + 2 => y.slot l,
    ![r 1, r 5, y.state 2, y.state 3]⟩

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} (S S' : J → C)
  (D : ∀ j, TraceDual tr (S j) (S' j)) (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c))
  (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b)) [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] {G : Type w} [Group G] [DecidableEq G] {γ : Grading G C} {n : G → ℕ}
  {R : ∀ g, Fin (n g) → C} (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] {deg : J → G}
  (hS : ∀ j, γ.component (deg j) (S j))

omit [DecidableEq G] [MonoidalLinear k C] in
include hR D hS in
/-- **The objects of a part of a row** have the product of the degrees of the two sides in front
of it as degree. -/
theorem component_slotsObj (rim : RimLabels J) : ∀ ts : List (G × J × J),
    γ.component ((slotsDegrees deg rim ts).1 * (slotsDegrees deg rim ts).2)
      (slotsObj S S' R ts ((S rim.topRight ⊗ S rim.rightSide) ⊗ S rim.bottomRight))
  | [] => γ.tensor_mem (γ.tensor_mem (hS _) (hS _)) (hS _)
  | t :: ts => by
    have h := γ.tensor_mem (component_slotsObj rim ts) (component_cutObj deg hR D hS t)
    rwa [show (slotsDegrees deg rim ts).1 * (slotsDegrees deg rim ts).2 * slotDegree deg t =
        (slotsDegrees deg rim (t :: ts)).1 * (slotsDegrees deg rim (t :: ts)).2 by
      simp [slotsDegrees, slotDegree, mul_assoc]] at h

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A row at the window before a crossing. -/
theorem gapRow_windowStartLabels (L : WindowLabels J) (ℓ : Fin 9 → J) (r : Fin 10 → I₀)
    (y : RowLabels J I₀) (a c : G) (ts : List (G × J × J)) {X : C}
    (e : ∀ u d, S u ⊗ S d ⟶ X) :
    gapRow S S' D B B' hR hS L.pt L.pb ((a, L.au, L.ad) :: (c, L.cu, L.cd) :: ts) e
        (windowStartLabels L ℓ r y) =
      windowStartRow S S' D B B' hR hS L ℓ r a c (slotsMap S S' D B B' hR hS ts y.slot e) :=
  rfl

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A row at the window after a crossing. -/
theorem gapRow_windowEndLabels (L : WindowLabels J) (ℓ : Fin 9 → J) (r : Fin 10 → I₀)
    (y : RowLabels J I₀) (a c : G) (ts : List (G × J × J)) {X : C}
    (e : ∀ u d, S u ⊗ S d ⟶ X) :
    gapRow S S' D B B' hR hS L.pt L.pb ((c, L.cu, L.cd) :: (a, L.au, L.ad) :: ts) e
        (windowEndLabels L ℓ r y) =
      windowEndRow S S' D B B' hR hS L ℓ r a c (slotsMap S S' D B B' hR hS ts y.slot e) :=
  rfl

variable [PivotalCategoryB C]
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
    (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')

include hcyc hsep

/-- **The row before a letter `false`, followed by it**, is the tree of the window with the blocks
in their induced objects. -/
theorem gapRow_windowStartLabels_letterMap (L : WindowLabels J) (ℓ : Fin 9 → J)
    (r : Fin 10 → I₀) (y : RowLabels J I₀) (a : G) {c top z g : G} (ts : List (G × J × J))
    {X : C} (e : ∀ u d, S u ⊗ S d ⟶ X) (hT : γ.component top (S' L.et)) (hc : deg (ℓ 5) = c)
    (hZ : γ.component z (S L.qt ⊗ S L.bq)) (hzX : γ.component z (slotsObj S S' R ts X))
    (htz : top * z = c)
    (hX : γ.component g (slotsObj S S' R ts X ⊗ cutObj S S' R (a, L.au, L.ad)))
    (hg : top * g = c * slotDegree deg (a, L.au, L.ad)) :
    gapRow S S' D B B' hR hS L.pt L.pb ((a, L.au, L.ad) :: (c, L.cu, L.cd) :: ts) e
          (windowStartLabels L ℓ r y) ≫
        letterMap deg hR D hS 0 false ((a, L.au, L.ad) :: (c, L.cu, L.cd) :: ts) X ▷ S' L.pb =
      windowTree0 S S' D B B' L ℓ r ≫ windowInto S S' D hR hS L a
        (c * slotDegree deg (a, L.au, L.ad)) (slotsMap S S' D B B' hR hS ts y.slot e) top hT hX hg :=
  (windowTree0_windowInto S S' D B B' hR hS hcyc hsep L ℓ r
    (slotsMap S S' D B B' hR hS ts y.slot e) hT hc hZ hzX htz
    (component_cutObj deg hR D hS _) rfl hX hg).symm

/-- **The window before a crossing, with the blocks in their induced objects, followed by a letter
`true`**, is the row before the crossing. -/
theorem windowTree0_windowInto_letterMap (L : WindowLabels J) (ℓ : Fin 9 → J)
    (r : Fin 10 → I₀) (y : RowLabels J I₀) (a c' : G) {top z g : G} (ts : List (G × J × J))
    {X : C} (e : ∀ u d, S u ⊗ S d ⟶ X) (hT : γ.component top (S' L.et))
    (hc : deg (ℓ 5) = c' * (slotDegree deg (a, L.au, L.ad))⁻¹)
    (hZ : γ.component z (S L.qt ⊗ S L.bq)) (hzX : γ.component z (slotsObj S S' R ts X))
    (htz : top * z = c' * (slotDegree deg (a, L.au, L.ad))⁻¹)
    (hX : γ.component g (slotsObj S S' R ts X ⊗ cutObj S S' R (a, L.au, L.ad)))
    (hg : top * g = c') :
    (windowTree0 S S' D B B' L ℓ r ≫ windowInto S S' D hR hS L a c'
          (slotsMap S S' D B B' hR hS ts y.slot e) top hT hX hg) ≫
        letterMap deg hR D hS 0 true ((c', L.cu, L.cd) :: (a, L.au, L.ad) :: ts) X ▷ S' L.pb =
      gapRow S S' D B B' hR hS L.pt L.pb
        ((a, L.au, L.ad) :: (c' * (slotDegree deg (a, L.au, L.ad))⁻¹, L.cu, L.cd) :: ts) e
        (windowStartLabels L ℓ r y) := by
  rw [windowTree0_windowInto S S' D B B' hR hS hcyc hsep L ℓ r
    (slotsMap S S' D B B' hR hS ts y.slot e) hT hc hZ hzX htz
    (component_cutObj deg hR D hS _) (inv_mul_cancel_right _ _) hX hg]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _))
  refine (comp_whiskerRight _ _ _).symm.trans ?_
  exact (congrArg (· ▷ S' L.pb)
    (pushBlock_letterMap S S' D hR hS (c', L.cu, L.cd) (a, L.au, L.ad) ts X)).trans
    (id_whiskerRight _ _)

end StateSum
