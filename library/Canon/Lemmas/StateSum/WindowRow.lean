/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.CutGap
import Canon.Lemmas.StateSum.WindowTrees

/-!
# The window of a crossing as a part of a row

With the blocks in the induced objects, the block cut from the top pushed past everything on its
right, the trees of a window before and after a crossing are the trees of the two slits as a part
of a row, in front of any morphisms at the sides after them.  So the crossing is the push of one
block by the other.

## Main definitions

* `StateSum.pairRow`: two slits of a row with the gap before them.
* `StateSum.topSlot`: a slit cut from the top with the gap after it.
* `StateSum.pushBlock`: the push of the right block past the left one.
* `StateSum.windowInto`: the blocks of a window into their induced objects.

## Main results

* `StateSum.topSlot_segHom`: a slit cut from the top pushed past the gap after it.
* `StateSum.windowTree0_windowInto`, `StateSum.windowTree9_windowInto`: the two ends.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat
  TensorCat.Grading.GCentre

universe u u₁ v₁ w

noncomputable section

namespace StateSum

section Node

variable {C' : Type*} [Category C'] [MonoidalCategory C']

theorem node_comp_left {X A B A' A'' B' : C'} (x : X ⟶ A ⊗ B) (f : A ⟶ A') (f' : A' ⟶ A'')
    (g : B ⟶ B') : node x (f ≫ f') g = node x f g ≫ f' ▷ B' := by
  simp [node, ← tensorHom_id]

theorem node_gap {X A B A' B' Q W W' : C'} (x : X ⟶ A ⊗ B) (y : B ⟶ Q ⊗ W) (f : A ⟶ A')
    (g : Q ⟶ B') (h : W ⟶ W') : node x f (node y g h) =
      (node x (𝟙 A) y ≫ (α_ A Q W).inv) ≫ ((f ⊗ₘ g) ⊗ₘ h) ≫ (α_ A' B' W').hom := by
  simp [node, -id_tensorHom]

theorem comp_segment {U A A' E X I I' I'' P : C'} (t : U ⟶ P ⊗ E) (i : P ⟶ I) (e : E ⟶ X)
    (h : I ⊗ X ⟶ X ⊗ I') (j : A ⟶ A') (m : I' ⊗ A' ⟶ A' ⊗ I'') :
    t ▷ A ≫ (α_ P E A).hom ≫ (i ⊗ₘ (e ⊗ₘ j)) ≫ (α_ I X A').inv ≫ h ▷ A' ≫
        (α_ X I' A').hom ≫ X ◁ m =
      ((t ≫ (i ⊗ₘ e) ≫ h) ⊗ₘ j) ≫ (α_ X I' A').hom ≫ X ◁ m := by
  rw [← associator_naturality_assoc, Iso.hom_inv_id_assoc]
  rw [← tensorHom_id t, ← tensorHom_id h, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id, Category.assoc]

end Node

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k}
  {J : Type*} (S S' : J → C) (D : ∀ j, TraceDual tr (S j) (S' j)) {I₀ : Type*}
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] {G : Type w} [Group G]
  [DecidableEq G] {γ : Grading G C} {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] {deg : J → G}
  (hS : ∀ j, γ.component (deg j) (S j))

/-- The morphism of two slits of a row with the gap before them, in front of `e`. -/
def pairRow (t t' : G × J × J) {X : C} (e : ∀ u d, S u ⊗ S d ⟶ X) (p across low up down : J)
    (i i' : I₀) (x x' : RowSlot J I₀) : S p ⟶ slotsObj S S' R [t, t'] X ⊗ S' low :=
  gapMap S S' D B B' p across low up down i i' ≫
    slotsMap S S' D B B' hR hS [t, t'] (fun j => if j = 0 then x else x') e up down ▷ S' low

/-- The tree of a slit cut from the top and the gap after it, the sides after it on the right
of the block. -/
def topSlot (hi lo up down : J) (x : RowSlot J I₀) :
    S up ⊗ S down ⟶
      (S x.upRight ⊗ (S hi ⊗ S' lo) ⊗ S' x.upRight) ⊗ (S x.nextUp ⊗ S x.nextLow) :=
  (vec012 S S' D B B' x.upRight up hi (x.state 0) ⊗ₘ
    (vec021 S S' D B B' lo x.cut down (x.state 1) ≫
      S' lo ◁ node (vec012 S S' D B B' x.across x.cut x.nextLow (x.state 3))
        (vec021 S S' D B B' x.upRight x.nextUp x.across (x.state 2)) (𝟙 (S x.nextLow)))) ⊗≫
    𝟙 ((S x.upRight ⊗ (S hi ⊗ S' lo) ⊗ S' x.upRight) ⊗ (S x.nextUp ⊗ S x.nextLow))

/-- The two slits of a window before the crossing. -/
def windowStartRow (L : WindowLabels J) (ℓ : Fin 9 → J) (r : Fin 10 → I₀) (a c : G) {X : C}
    (e : ∀ u d, S u ⊗ S d ⟶ X) :
    S L.pt ⟶ slotsObj S S' R [(a, L.au, L.ad), (c, L.cu, L.cd)] X ⊗ S' L.pb :=
  pairRow S S' D B B' hR hS (a, L.au, L.ad) (c, L.cu, L.cd) e L.pt (ℓ 0) L.pb (ℓ 2) (ℓ 1)
    (r 1) (r 0) ⟨L.bb, ℓ 4, ℓ 3, ℓ 8, ℓ 6, ![r 3, r 2, r 5, r 4]⟩
    ⟨ℓ 5, L.et, ℓ 7, L.qt, L.bq, ![r 7, r 6, r 9, r 8]⟩

/-- The two slits of a window after the crossing, exchanged. -/
def windowEndRow (L : WindowLabels J) (ℓ : Fin 9 → J) (r : Fin 10 → I₀) (a c : G) {X : C}
    (e : ∀ u d, S u ⊗ S d ⟶ X) :
    S L.pt ⟶ slotsObj S S' R [(c, L.cu, L.cd), (a, L.au, L.ad)] X ⊗ S' L.pb :=
  pairRow S S' D B B' hR hS (c, L.cu, L.cd) (a, L.au, L.ad) e L.pt (ℓ 2) L.pb (ℓ 8) (ℓ 0)
    (r 1) (r 5) ⟨ℓ 4, L.et, ℓ 3, ℓ 6, ℓ 1, ![r 7, r 0, r 4, r 3]⟩
    ⟨L.bb, ℓ 7, ℓ 5, L.qt, L.bq, ![r 6, r 2, r 9, r 8]⟩

/-- The push of the block of `t'` past that of `t`. -/
def pushBlock (t t' : G × J × J) (c : G) (X : C) {g : G} (ht : γ.component g (cutObj S S' R t))
    (hc : t'.1 * g = c) :
    slotsObj S S' R [t, t'] X ⟶ slotsObj S S' R [(c, t'.2), t] X :=
  (α_ X (cutObj S S' R t') (cutObj S S' R t)).hom ≫
    X ◁ segHom (hR t'.1) (hR c) (S t'.2.1 ⊗ S' t'.2.2) (cutObj S S' R t) ((cutObj S S' R t)ᘁ : C)
      ht hc ≫
      (α_ X (cutObj S S' R t) (cutObj S S' R (c, t'.2))).inv

/-- The blocks of a window into their induced objects, the one cut from the top pushed past the
sides on its right. -/
def windowInto (L : WindowLabels J) (a c' : G) {X : C} (e : ∀ u d, S u ⊗ S d ⟶ X)
    (top : G) (hT : γ.component top (S' L.et)) {g : G}
    (hX : γ.component g (X ⊗ cutObj S S' R (a, L.au, L.ad))) (hg : top * g = c') :
    L.sides S S' ⟶ slotsObj S S' R [(c', L.cu, L.cd), (a, L.au, L.ad)] X ⊗ S' L.pb :=
  ((letI := (D L.et).symm.exactPairing; segIota (hR top) (S L.cu ⊗ S' L.cd) (S' L.et) hT (S L.et)) ⊗ₘ
    (e L.qt L.bq ⊗ₘ cutIota S S' D hR hS (a, L.au, L.ad) L.bb ▷ S' L.pb)) ⊗≫
      segHom (hR top) (hR c') (S L.cu ⊗ S' L.cd) (X ⊗ cutObj S S' R (a, L.au, L.ad))
          ((X ⊗ cutObj S S' R (a, L.au, L.ad))ᘁ : C) hX hg ▷ S' L.pb

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] in
/-- The window before the crossing as the gap, the left slit and the right slit cut from the
top. -/
theorem windowTree0_eq (L : WindowLabels J) (ℓ : Fin 9 → J) (r : Fin 10 → I₀) :
    windowTree0 S S' D B B' L ℓ r =
      gapMap S S' D B B' L.pt (ℓ 0) L.pb (ℓ 2) (ℓ 1) (r 1) (r 0) ≫
        (slotMap S S' D B B' L.au L.ad (ℓ 2) (ℓ 1)
            ⟨L.bb, ℓ 4, ℓ 3, ℓ 8, ℓ 6, ![r 3, r 2, r 5, r 4]⟩ ≫
          topSlot S S' D B B' L.cu L.cd (ℓ 8) (ℓ 6)
              ⟨ℓ 5, L.et, ℓ 7, L.qt, L.bq, ![r 7, r 6, r 9, r 8]⟩ ▷
            cutBlock S S' L.au L.ad L.bb) ▷ S' L.pb ⊗≫
        𝟙 (L.sides S S') := by
  rw [windowTree0, node_gap, node_gap, node_comp_left]
  simp only [gapMap, slotMap, topSlot, node, Matrix.cons_val]
  monoidal

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] in
/-- The window after the crossing as the gap, the slit cut from the top and the other slit. -/
theorem windowTree9_eq (L : WindowLabels J) (ℓ : Fin 9 → J) (r : Fin 10 → I₀) :
    windowTree9 S S' D B B' L ℓ r =
      gapMap S S' D B B' L.pt (ℓ 2) L.pb (ℓ 8) (ℓ 0) (r 1) (r 5) ≫
        (topSlot S S' D B B' L.cu L.cd (ℓ 8) (ℓ 0)
            ⟨ℓ 4, L.et, ℓ 3, ℓ 6, ℓ 1, ![r 7, r 0, r 4, r 3]⟩ ≫
          (L.upperBlock S S') ◁ slotMap S S' D B B' L.au L.ad (ℓ 6) (ℓ 1)
            ⟨L.bb, ℓ 7, ℓ 5, L.qt, L.bq, ![r 6, r 2, r 9, r 8]⟩) ▷ S' L.pb ⊗≫
        𝟙 (L.sides S S') := by
  rw [windowTree9, node_gap, ← node_node' (vec012 S S' D B B' (ℓ 3) (ℓ 4) (ℓ 1) (r 3))]
  simp only [gapMap, slotMap, topSlot, node, Matrix.cons_val]
  monoidal

variable (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
    (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')

include hcyc hsep

/-- **A slit cut from the top pushed past the gap after it** is the slit cut from the bottom. -/
theorem topSlot_segHom (hi lo up down : J) (x : RowSlot J I₀) {c top z : G} {X : C}
    (f : S x.nextUp ⊗ S x.nextLow ⟶ X) (hT : γ.component top (S' x.upRight))
    (hc : deg x.cut = c) (hU : γ.component z (S x.nextUp ⊗ S x.nextLow))
    (hX : γ.component z X) (hz : top * z = c) :
    (letI := (D x.upRight).symm.exactPairing
    topSlot S S' D B B' hi lo up down x ≫
      (segIota (hR top) (S hi ⊗ S' lo) (S' x.upRight) hT (S x.upRight) ⊗ₘ f) ≫
        segHom (hR top) (hR c) (S hi ⊗ S' lo) X (Xᘁ : C) hX hz) =
      slotMap S S' D B B' hi lo up down x ≫
        (f ⊗ₘ cutIota S S' D hR hS (c, hi, lo) x.cut) := by
  let _ := (D x.upRight).symm.exactPairing
  let _ := (D x.nextUp).exactPairing
  let _ := (D x.nextLow).exactPairing
  let _ := (D x.cut).exactPairing
  subst hc
  have hgap := segIota_gap hcyc hsep S S' D B B' (hR top) (hR (deg x.cut)) (S hi ⊗ S' lo)
    x.upRight x.cut x.nextUp x.nextLow x.across (x.state 2) (x.state 3) hT (hS _) hU hz
  have hnat := segHom_natural (hR top) (hR (deg x.cut)) (S hi ⊗ S' lo)
    (S x.nextUp ⊗ S x.nextLow) (S' x.nextLow ⊗ S' x.nextUp) X (Xᘁ : C) hU hz hX hz f
  simp only [cutIota, dif_pos trivial]
  calc _ = (vec012 S S' D B B' x.upRight up hi (x.state 0) ⊗ₘ
          vec021 S S' D B B' lo x.cut down (x.state 1)) ⊗≫
        ((S x.upRight ◁ (S hi ⊗ S' lo) ◁
            (node (vec012 S S' D B B' x.across x.cut x.nextLow (x.state 3))
              (vec021 S S' D B B' x.upRight x.nextUp x.across (x.state 2)) (𝟙 (S x.nextLow)) ≫
              (α_ (S' x.upRight) (S x.nextUp) (S x.nextLow)).hom)) ⊗≫
          segIota (hR top) (S hi ⊗ S' lo) (S' x.upRight) hT (S x.upRight) ▷
              (S x.nextUp ⊗ S x.nextLow) ≫
            (cutObj S S' R (top, hi, lo) ◁ f ≫
              segHom (hR top) (hR (deg x.cut)) (S hi ⊗ S' lo) X (Xᘁ : C) hX hz)) := by
        rw [topSlot, tensorHom_def (segIota _ _ _ _ _) f]
        monoidal
    _ = (vec012 S S' D B B' x.upRight up hi (x.state 0) ⊗ₘ
          vec021 S S' D B B' lo x.cut down (x.state 1)) ⊗≫
        (gapMap S S' D B B' x.upRight x.across x.cut x.nextUp x.nextLow (x.state 2) (x.state 3) ▷
            ((S hi ⊗ S' lo) ⊗ S x.cut) ≫
          (α_ _ _ _).hom ≫ (S x.nextUp ⊗ S x.nextLow) ◁
            segIota (hR (deg x.cut)) (S hi ⊗ S' lo) (S x.cut) (hS _) (S' x.cut)) ≫
          f ▷ cutObj S S' R (deg x.cut, hi, lo) := by
        rw [hnat, ← hgap]
        monoidal
    _ = _ := by
        rw [slotMap, MonoidalCategory.tensorHom_def' f]
        simp only [node]
        monoidal

/-- **The window before the crossing** is the two slits with the right block pushed past the
left one. -/
theorem windowTree0_windowInto (L : WindowLabels J) (ℓ : Fin 9 → J) (r : Fin 10 → I₀)
    {a c c' top z g ga : G} {X : C} (e : ∀ u d, S u ⊗ S d ⟶ X)
    (hT : γ.component top (S' L.et)) (hc : deg (ℓ 5) = c)
    (hZ : γ.component z (S L.qt ⊗ S L.bq)) (hzX : γ.component z X) (htz : top * z = c)
    (ha : γ.component ga (cutObj S S' R (a, L.au, L.ad))) (hca : c * ga = c')
    (hX : γ.component g (X ⊗ cutObj S S' R (a, L.au, L.ad))) (hg : top * g = c') :
    windowTree0 S S' D B B' L ℓ r ≫ windowInto S S' D hR hS L a c' e top hT hX hg =
      windowStartRow S S' D B B' hR hS L ℓ r a c e ≫
        pushBlock S S' hR (a, L.au, L.ad) (c, L.cu, L.cd) c' X ha hca ▷ S' L.pb := by
  let _ := (D L.et).symm.exactPairing
  have hslot := topSlot_segHom S S' D B B' hR hS hcyc hsep L.cu L.cd (ℓ 8) (ℓ 6)
    ⟨ℓ 5, L.et, ℓ 7, L.qt, L.bq, ![r 7, r 6, r 9, r 8]⟩ (e L.qt L.bq) hT hc hZ hzX htz
  have hpush := segHom_comp (hR top) (hR c) (hR c') (S L.cu ⊗ S' L.cd) X (Xᘁ : C)
    (cutObj S S' R (a, L.au, L.ad)) ((cutObj S S' R (a, L.au, L.ad))ᘁ : C)
    ((X ⊗ cutObj S S' R (a, L.au, L.ad))ᘁ : C) hzX htz ha hca hX hg
  show _ = (_ : S L.pt ⟶ ((X ⊗ cutObj S S' R (a, L.au, L.ad)) ⊗ cutObj S S' R (c', L.cu, L.cd)) ⊗
    S' L.pb)
  calc _ = gapMap S S' D B B' L.pt (ℓ 0) L.pb (ℓ 2) (ℓ 1) (r 1) (r 0) ≫
        (slotMap S S' D B B' L.au L.ad (ℓ 2) (ℓ 1)
            ⟨L.bb, ℓ 4, ℓ 3, ℓ 8, ℓ 6, ![r 3, r 2, r 5, r 4]⟩ ≫
          (topSlot S S' D B B' L.cu L.cd (ℓ 8) (ℓ 6)
                ⟨ℓ 5, L.et, ℓ 7, L.qt, L.bq, ![r 7, r 6, r 9, r 8]⟩ ▷
              cutBlock S S' L.au L.ad L.bb ≫ (α_ _ _ _).hom ≫
            (segIota (hR top) (S L.cu ⊗ S' L.cd) (S' L.et) hT (S L.et) ⊗ₘ
              (e L.qt L.bq ⊗ₘ cutIota S S' D hR hS (a, L.au, L.ad) L.bb)) ≫ (α_ _ _ _).inv ≫
            segHom (hR top) (hR c) (S L.cu ⊗ S' L.cd) X (Xᘁ : C) hzX htz ▷
              cutObj S S' R (a, L.au, L.ad) ≫ (α_ _ _ _).hom ≫
            X ◁ segHom (hR c) (hR c') (S L.cu ⊗ S' L.cd) (cutObj S S' R (a, L.au, L.ad))
              ((cutObj S S' R (a, L.au, L.ad))ᘁ : C) ha hca)) ▷ S' L.pb ⊗≫
        𝟙 (((X ⊗ cutObj S S' R (a, L.au, L.ad)) ⊗ cutObj S S' R (c', L.cu, L.cd)) ⊗
          S' L.pb) := by
        rw [windowTree0_eq, windowInto, hpush]
        monoidal
    _ = _ := by
        rw [comp_segment, hslot]
        show _ = (gapMap S S' D B B' L.pt (ℓ 0) L.pb (ℓ 2) (ℓ 1) (r 1) (r 0) ≫
          (slotMap S S' D B B' L.au L.ad (ℓ 2) (ℓ 1)
              ⟨L.bb, ℓ 4, ℓ 3, ℓ 8, ℓ 6, ![r 3, r 2, r 5, r 4]⟩ ≫
            ((slotMap S S' D B B' L.cu L.cd (ℓ 8) (ℓ 6)
                ⟨ℓ 5, L.et, ℓ 7, L.qt, L.bq, ![r 7, r 6, r 9, r 8]⟩ ≫
              (e L.qt L.bq ⊗ₘ cutIota S S' D hR hS (c, L.cu, L.cd) (ℓ 5))) ⊗ₘ
              cutIota S S' D hR hS (a, L.au, L.ad) L.bb)) ▷ S' L.pb) ≫ _
        simp only [pushBlock]
        monoidal

/-- **The window after the crossing** is the two slits in the other order. -/
theorem windowTree9_windowInto (L : WindowLabels J) (ℓ : Fin 9 → J) (r : Fin 10 → I₀)
    {a c' top g : G} {X : C} (e : ∀ u d, S u ⊗ S d ⟶ X)
    (hT : γ.component top (S' L.et)) (hc : deg (ℓ 4) = c')
    (hU : γ.component g (S (ℓ 6) ⊗ S (ℓ 1)))
    (hX : γ.component g (X ⊗ cutObj S S' R (a, L.au, L.ad))) (hg : top * g = c') :
    windowTree9 S S' D B B' L ℓ r ≫ windowInto S S' D hR hS L a c' e top hT hX hg =
      windowEndRow S S' D B B' hR hS L ℓ r a c' e := by
  let _ := (D L.et).symm.exactPairing
  have hslot := topSlot_segHom S S' D B B' hR hS hcyc hsep L.cu L.cd (ℓ 8) (ℓ 0)
    ⟨ℓ 4, L.et, ℓ 3, ℓ 6, ℓ 1, ![r 7, r 0, r 4, r 3]⟩
    (slotMap S S' D B B' L.au L.ad (ℓ 6) (ℓ 1)
        ⟨L.bb, ℓ 7, ℓ 5, L.qt, L.bq, ![r 6, r 2, r 9, r 8]⟩ ≫
      (e L.qt L.bq ⊗ₘ cutIota S S' D hR hS (a, L.au, L.ad) L.bb)) hT hc hU hX hg
  show _ = (_ : S L.pt ⟶ ((X ⊗ cutObj S S' R (a, L.au, L.ad)) ⊗ cutObj S S' R (c', L.cu, L.cd)) ⊗
    S' L.pb)
  calc _ = gapMap S S' D B B' L.pt (ℓ 2) L.pb (ℓ 8) (ℓ 0) (r 1) (r 5) ≫
        (topSlot S S' D B B' L.cu L.cd (ℓ 8) (ℓ 0)
            ⟨ℓ 4, L.et, ℓ 3, ℓ 6, ℓ 1, ![r 7, r 0, r 4, r 3]⟩ ≫
          (segIota (hR top) (S L.cu ⊗ S' L.cd) (S' L.et) hT (S L.et) ⊗ₘ
            (slotMap S S' D B B' L.au L.ad (ℓ 6) (ℓ 1)
                ⟨L.bb, ℓ 7, ℓ 5, L.qt, L.bq, ![r 6, r 2, r 9, r 8]⟩ ≫
              (e L.qt L.bq ⊗ₘ cutIota S S' D hR hS (a, L.au, L.ad) L.bb))) ≫
          segHom (hR top) (hR c') (S L.cu ⊗ S' L.cd) (X ⊗ cutObj S S' R (a, L.au, L.ad))
            ((X ⊗ cutObj S S' R (a, L.au, L.ad))ᘁ : C) hX hg) ▷ S' L.pb := by
        rw [windowTree9_eq, windowInto]
        simp only [MonoidalCategory.tensorHom_def', MonoidalCategory.whiskerLeft_comp]
        monoidal
    _ = _ := by
        rw [hslot]
        rfl

end StateSum
