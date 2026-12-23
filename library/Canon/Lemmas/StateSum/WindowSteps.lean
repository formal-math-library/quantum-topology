/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.WindowTrees

/-!
# The flips of a crossing act on the trees of its window

Completeness at the new diagonal of a flip expands the tree of the window before the flip in the
trees after it; the coefficient is the weight of the tetrahedron of the flip times the trace of
the identity of the new label.

## Main results

* `StateSum.windowTree0_eq_sum`, …: the nine flips.
-/

open CategoryTheory MonoidalCategory TensorNetwork

universe u u₁ v₁

namespace StateSum

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {J : Type*} (S S' : J → C)
  (D : ∀ j, TraceDual tr (S j) (S' j)) {I₀ : Type*} [Fintype I₀]
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
  (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
    (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')

include hcyc hB hsep

/-- **The flip 0**: the tree before it in those after it. -/
theorem windowTree0_eq_sum (L : WindowLabels J) (ℓ : Fin 9 → J) (r : Fin 10 → I₀) (A : Finset J)
    (hcompl : ∑ j ∈ A, tr (S j) (𝟙 (S j)) • ∑ i,
        (covec102 S S' D B B' j (ℓ 5) L.bb i) ≫ (vec102 S S' D B B' j (ℓ 5) L.bb i) =
      𝟙 (S (ℓ 5) ⊗ S' L.bb)) :
    windowTree0 S S' D B B' L ℓ r = ∑ j ∈ A, tr (S j) (𝟙 (S j)) • ∑ i, ∑ l,
      (categoryLabelModel tr S B B' hB).gp (ℓ 6) L.bb (ℓ 3) j L.cd (ℓ 5)
        l i (r 6) (r 4) •
        windowTree1 S S' D B B' L (Function.update ℓ 6 j)
          (Function.update (Function.update r 4 i) 6 l) := by
  have hrot := tree_eq_sum_negWeight tr A
      (fun j l => (vec120 S S' D B B' j L.cd (ℓ 3) l))
      (fun j l => (covec120 S S' D B B' j L.cd (ℓ 3) l))
      (fun j i => (vec102 S S' D B B' j (ℓ 5) L.bb i))
      (fun j i => (covec102 S S' D B B' j (ℓ 5) L.bb i))
      hcompl (fun j _ =>
        isDualPair_cornerState S S' D B B' hcyc hB j L.cd (ℓ 3) 1 2 0
        (by decide) (by decide) (by decide))
      (vec021 S S' D B B' L.cd (ℓ 5) (ℓ 6) (r 6))
      (vec201 S S' D B B' (ℓ 3) L.bb (ℓ 6) (r 4))
  have hW : ∀ j i l, _ = (categoryLabelModel tr S B B' hB).gp (ℓ 6) L.bb (ℓ 3) j L.cd (ℓ 5)
        l i (r 6) (r 4) := fun j i l =>
    (negWeight_labelledState S S' D B B' hcyc hB hsep
      ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩
      (pairsFour (ℓ 6) L.bb (ℓ 3) j L.cd (ℓ 5)) (statesFour l i (r 6) (r 4))).trans
      (by rw [if_pos (by decide)]; rfl)
  calc windowTree0 S S' D B B' L ℓ r =
    (node (vec102 S S' D B B' L.pt (ℓ 2) (ℓ 0) (r 1))
      (node (vec012 S S' D B B' (ℓ 4) (ℓ 2) L.au (r 3))
        (node (vec102 S S' D B B' (ℓ 4) (ℓ 8) (ℓ 3) (r 5))
          (node (vec012 S S' D B B' L.et (ℓ 8) L.cu (r 7))
            (𝟙 (S L.et))
            (𝟙 (S L.cu)))
          (node (vec201 S S' D B B' (ℓ 3) L.bb (ℓ 6) (r 4))
    (node (vec021 S S' D B B' L.cd (ℓ 5) (ℓ 6) (r 6))
    (𝟙 (S' L.cd))
    (node (vec012 S S' D B B' (ℓ 7) (ℓ 5) L.bq (r 8))
      (node (vec021 S S' D B B' L.et L.qt (ℓ 7) (r 9))
        (𝟙 (S' L.et))
        (𝟙 (S L.qt)))
      (𝟙 (S L.bq))))
    (𝟙 (S' L.bb)) ≫ (α_ _ _ _).hom))
        (𝟙 (S L.au)))
      (node (vec201 S S' D B B' (ℓ 0) L.pb (ℓ 1) (r 0))
        (node (vec021 S S' D B B' L.ad L.bb (ℓ 1) (r 2))
          (𝟙 (S' L.ad))
          (𝟙 (S L.bb)))
        (𝟙 (S' L.pb)))) ⊗≫
        𝟙 (L.sides S S') := by
        simp only [windowTree0, node]
        monoidal
    _ = _ := by
        rw [node_rotate _ _ _ _ _ _ hrot]
        simp only [Preadditive.sum_comp, Linear.smul_comp,
          node_node, node_sum_left, node_smul_left, node_sum_right, node_smul_right,
          monoidalComp]
        refine Finset.sum_congr rfl fun j _ => ?_
        
        refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_)
        exact congrArg₂ (· • ·) (hW j i l)
          (by simp [windowTree1, monoidalComp, Function.update])

/-- **The flip 1**: the tree before it in those after it. -/
theorem windowTree1_eq_sum (L : WindowLabels J) (ℓ : Fin 9 → J) (r : Fin 10 → I₀) (A : Finset J)
    (hcompl : ∑ j ∈ A, tr (S j) (𝟙 (S j)) • ∑ i,
        (covec021 S S' D B B' (ℓ 3) L.au j i) ≫ (vec021 S S' D B B' (ℓ 3) L.au j i) =
      𝟙 (S' (ℓ 3) ⊗ S L.au)) :
    windowTree1 S S' D B B' L ℓ r = ∑ j ∈ A, tr (S j) (𝟙 (S j)) • ∑ i, ∑ l,
      (categoryLabelModel tr S B B' hB).gp j L.au (ℓ 3) (ℓ 4) (ℓ 8) (ℓ 2)
        (r 5) (r 3) l i •
        windowTree2 S S' D B B' L (Function.update ℓ 4 j)
          (Function.update (Function.update r 3 i) 5 l) := by
  have hrot := tree_eq_sum_negWeight tr A
      (fun j l => (vec012 S S' D B B' (ℓ 8) (ℓ 2) j l))
      (fun j l => (covec012 S S' D B B' (ℓ 8) (ℓ 2) j l))
      (fun j i => (vec021 S S' D B B' (ℓ 3) L.au j i))
      (fun j i => (covec021 S S' D B B' (ℓ 3) L.au j i))
      hcompl (fun j _ =>
        isDualPair_cornerState S S' D B B' hcyc hB (ℓ 8) (ℓ 2) j 0 1 2
        (by decide) (by decide) (by decide))
      (vec102 S S' D B B' (ℓ 4) (ℓ 8) (ℓ 3) (r 5))
      (vec012 S S' D B B' (ℓ 4) (ℓ 2) L.au (r 3))
  have hW : ∀ j i l, _ = (categoryLabelModel tr S B B' hB).gp j L.au (ℓ 3) (ℓ 4) (ℓ 8) (ℓ 2)
        (r 5) (r 3) l i := fun j i l =>
    (negWeight_labelledState S S' D B B' hcyc hB hsep
      ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩
      (pairsFour j L.au (ℓ 3) (ℓ 4) (ℓ 8) (ℓ 2)) (statesFour (r 5) (r 3) l i)).trans
      (by rw [if_pos (by decide)]; rfl)
  calc windowTree1 S S' D B B' L ℓ r =
    (node (vec102 S S' D B B' L.pt (ℓ 2) (ℓ 0) (r 1))
      (node (vec012 S S' D B B' (ℓ 4) (ℓ 2) L.au (r 3))
    (node (vec102 S S' D B B' (ℓ 4) (ℓ 8) (ℓ 3) (r 5))
    (node (vec012 S S' D B B' L.et (ℓ 8) L.cu (r 7))
      (𝟙 (S L.et))
      (𝟙 (S L.cu)))
    (node (vec120 S S' D B B' (ℓ 6) L.cd (ℓ 3) (r 6))
      (𝟙 (S' L.cd))
      (node (vec102 S S' D B B' (ℓ 6) (ℓ 5) L.bb (r 4))
        (node (vec012 S S' D B B' (ℓ 7) (ℓ 5) L.bq (r 8))
          (node (vec021 S S' D B B' L.et L.qt (ℓ 7) (r 9))
            (𝟙 (S' L.et))
            (𝟙 (S L.qt)))
          (𝟙 (S L.bq)))
        (𝟙 (S' L.bb)))))
    (𝟙 (S L.au)) ≫ (α_ _ _ _).hom)
      (node (vec201 S S' D B B' (ℓ 0) L.pb (ℓ 1) (r 0))
        (node (vec021 S S' D B B' L.ad L.bb (ℓ 1) (r 2))
          (𝟙 (S' L.ad))
          (𝟙 (S L.bb)))
        (𝟙 (S' L.pb)))) ⊗≫
        𝟙 (L.sides S S') := by
        simp only [windowTree1, node]
        monoidal
    _ = _ := by
        rw [node_rotate _ _ _ _ _ _ hrot]
        simp only [Preadditive.sum_comp, Linear.smul_comp,
          node_node, node_sum_left, node_smul_left,
          monoidalComp]
        refine Finset.sum_congr rfl fun j _ => ?_
        
        refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_)
        exact congrArg₂ (· • ·) (hW j i l)
          (by simp [windowTree2, monoidalComp, Function.update])

/-- **The flip 2**: the tree before it in those after it. -/
theorem windowTree2_eq_sum (L : WindowLabels J) (ℓ : Fin 9 → J) (r : Fin 10 → I₀) (A : Finset J)
    (hcompl : ∑ j ∈ A, tr (S j) (𝟙 (S j)) • ∑ i,
        (covec201 S S' D B B' j (ℓ 0) (ℓ 4) i) ≫ (vec201 S S' D B B' j (ℓ 0) (ℓ 4) i) =
      𝟙 (S (ℓ 4) ⊗ S' (ℓ 0))) :
    windowTree2 S S' D B B' L ℓ r = ∑ j ∈ A, tr (S j) (𝟙 (S j)) • ∑ i, ∑ l,
      (categoryLabelModel tr S B B' hB).gn (ℓ 4) (ℓ 0) j L.pt (ℓ 8) (ℓ 2)
        l (r 1) (r 5) i •
        windowTree3 S S' D B B' L (Function.update ℓ 2 j)
          (Function.update (Function.update r 5 i) 1 l) := by
  simp only [fun j => ((D j).tr_id_eq hcyc).symm] at hcompl
  have hrot := tree_eq_sum_negWeight tr A
      (fun j l => (vec102 S S' D B B' L.pt (ℓ 8) j l))
      (fun j l => (covec102 S S' D B B' L.pt (ℓ 8) j l))
      (fun j i => (vec201 S S' D B B' j (ℓ 0) (ℓ 4) i))
      (fun j i => (covec201 S S' D B B' j (ℓ 0) (ℓ 4) i))
      hcompl (fun j _ =>
        isDualPair_cornerState S S' D B B' hcyc hB L.pt (ℓ 8) j 1 0 2
        (by decide) (by decide) (by decide))
      (vec012 S S' D B B' (ℓ 8) (ℓ 2) (ℓ 4) (r 5))
      (vec102 S S' D B B' L.pt (ℓ 2) (ℓ 0) (r 1))
  have hW : ∀ j i l, _ = (categoryLabelModel tr S B B' hB).gn (ℓ 4) (ℓ 0) j L.pt (ℓ 8) (ℓ 2)
        l (r 1) (r 5) i := fun j i l =>
    (negWeight_labelledState S S' D B B' hcyc hB hsep
      ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩
      (pairsFour (ℓ 4) (ℓ 0) j L.pt (ℓ 8) (ℓ 2)) (statesFour l (r 1) (r 5) i)).trans
      (by rw [if_neg (by decide)]; rfl)
  calc windowTree2 S S' D B B' L ℓ r =
    (node (vec102 S S' D B B' L.pt (ℓ 2) (ℓ 0) (r 1))
    (node (vec012 S S' D B B' (ℓ 8) (ℓ 2) (ℓ 4) (r 5))
    (node (vec012 S S' D B B' L.et (ℓ 8) L.cu (r 7))
      (𝟙 (S L.et))
      (𝟙 (S L.cu)))
    (node (vec021 S S' D B B' (ℓ 3) L.au (ℓ 4) (r 3))
      (node (vec120 S S' D B B' (ℓ 6) L.cd (ℓ 3) (r 6))
        (𝟙 (S' L.cd))
        (node (vec102 S S' D B B' (ℓ 6) (ℓ 5) L.bb (r 4))
          (node (vec012 S S' D B B' (ℓ 7) (ℓ 5) L.bq (r 8))
            (node (vec021 S S' D B B' L.et L.qt (ℓ 7) (r 9))
              (𝟙 (S' L.et))
              (𝟙 (S L.qt)))
            (𝟙 (S L.bq)))
          (𝟙 (S' L.bb))))
      (𝟙 (S L.au))))
    (node (vec201 S S' D B B' (ℓ 0) L.pb (ℓ 1) (r 0))
      (node (vec021 S S' D B B' L.ad L.bb (ℓ 1) (r 2))
        (𝟙 (S' L.ad))
        (𝟙 (S L.bb)))
      (𝟙 (S' L.pb))) ≫ (α_ _ _ _).hom) ⊗≫
        𝟙 (L.sides S S') := by
        simp only [windowTree2, node]
        monoidal
    _ = _ := by
        rw [node_rotate _ _ _ _ _ _ hrot]
        simp only [Preadditive.sum_comp, Linear.smul_comp,
          node_node,
          monoidalComp]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [(D j).tr_id_eq hcyc]
        refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_)
        exact congrArg₂ (· • ·) (hW j i l)
          (by simp [windowTree3, monoidalComp, Function.update])

/-- **The flip 3**: the tree before it in those after it. -/
theorem windowTree3_eq_sum (L : WindowLabels J) (ℓ : Fin 9 → J) (r : Fin 10 → I₀) (A : Finset J)
    (hcompl : ∑ j ∈ A, tr (S j) (𝟙 (S j)) • ∑ i,
        (covec201 S S' D B B' j L.bb L.bq i) ≫ (vec201 S S' D B B' j L.bb L.bq i) =
      𝟙 (S L.bq ⊗ S' L.bb)) :
    windowTree3 S S' D B B' L ℓ r = ∑ j ∈ A, tr (S j) (𝟙 (S j)) • ∑ i, ∑ l,
      (categoryLabelModel tr S B B' hB).gn L.bq L.bb j (ℓ 6) (ℓ 7) (ℓ 5)
        l (r 4) (r 8) i •
        windowTree4 S S' D B B' L (Function.update ℓ 5 j)
          (Function.update (Function.update r 8 i) 4 l) := by
  simp only [fun j => ((D j).tr_id_eq hcyc).symm] at hcompl
  have hrot := tree_eq_sum_negWeight tr A
      (fun j l => (vec102 S S' D B B' (ℓ 6) (ℓ 7) j l))
      (fun j l => (covec102 S S' D B B' (ℓ 6) (ℓ 7) j l))
      (fun j i => (vec201 S S' D B B' j L.bb L.bq i))
      (fun j i => (covec201 S S' D B B' j L.bb L.bq i))
      hcompl (fun j _ =>
        isDualPair_cornerState S S' D B B' hcyc hB (ℓ 6) (ℓ 7) j 1 0 2
        (by decide) (by decide) (by decide))
      (vec012 S S' D B B' (ℓ 7) (ℓ 5) L.bq (r 8))
      (vec102 S S' D B B' (ℓ 6) (ℓ 5) L.bb (r 4))
  have hW : ∀ j i l, _ = (categoryLabelModel tr S B B' hB).gn L.bq L.bb j (ℓ 6) (ℓ 7) (ℓ 5)
        l (r 4) (r 8) i := fun j i l =>
    (negWeight_labelledState S S' D B B' hcyc hB hsep
      ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩
      (pairsFour L.bq L.bb j (ℓ 6) (ℓ 7) (ℓ 5)) (statesFour l (r 4) (r 8) i)).trans
      (by rw [if_neg (by decide)]; rfl)
  calc windowTree3 S S' D B B' L ℓ r =
    (node (vec102 S S' D B B' L.pt (ℓ 8) (ℓ 2) (r 1))
      (node (vec012 S S' D B B' L.et (ℓ 8) L.cu (r 7))
        (𝟙 (S L.et))
        (𝟙 (S L.cu)))
      (node (vec201 S S' D B B' (ℓ 2) (ℓ 0) (ℓ 4) (r 5))
        (node (vec021 S S' D B B' (ℓ 3) L.au (ℓ 4) (r 3))
          (node (vec120 S S' D B B' (ℓ 6) L.cd (ℓ 3) (r 6))
            (𝟙 (S' L.cd))
            (node (vec102 S S' D B B' (ℓ 6) (ℓ 5) L.bb (r 4))
    (node (vec012 S S' D B B' (ℓ 7) (ℓ 5) L.bq (r 8))
    (node (vec021 S S' D B B' L.et L.qt (ℓ 7) (r 9))
      (𝟙 (S' L.et))
      (𝟙 (S L.qt)))
    (𝟙 (S L.bq)))
    (𝟙 (S' L.bb)) ≫ (α_ _ _ _).hom))
          (𝟙 (S L.au)))
        (node (vec201 S S' D B B' (ℓ 0) L.pb (ℓ 1) (r 0))
          (node (vec021 S S' D B B' L.ad L.bb (ℓ 1) (r 2))
            (𝟙 (S' L.ad))
            (𝟙 (S L.bb)))
          (𝟙 (S' L.pb))))) ⊗≫
        𝟙 (L.sides S S') := by
        simp only [windowTree3, node]
        monoidal
    _ = _ := by
        rw [node_rotate _ _ _ _ _ _ hrot]
        simp only [Preadditive.sum_comp, Linear.smul_comp,
          node_node, node_sum_left, node_smul_left, node_sum_right, node_smul_right,
          monoidalComp]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [(D j).tr_id_eq hcyc]
        refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_)
        exact congrArg₂ (· • ·) (hW j i l)
          (by simp [windowTree4, monoidalComp, Function.update])

/-- **The flip 4**: the tree before it in those after it. -/
theorem windowTree4_eq_sum (L : WindowLabels J) (ℓ : Fin 9 → J) (r : Fin 10 → I₀) (A : Finset J)
    (hcompl : ∑ j ∈ A, tr (S j) (𝟙 (S j)) • ∑ i,
        (covec012 S S' D B B' (ℓ 6) j L.au i) ≫ (vec012 S S' D B B' (ℓ 6) j L.au i) =
      𝟙 (S (ℓ 6) ⊗ S L.au)) :
    windowTree4 S S' D B B' L ℓ r = ∑ j ∈ A, tr (S j) (𝟙 (S j)) • ∑ i, ∑ l,
      (categoryLabelModel tr S B B' hB).gn (ℓ 4) L.au (ℓ 3) (ℓ 6) L.cd j
        (r 6) i l (r 3) •
        windowTree5 S S' D B B' L (Function.update ℓ 3 j)
          (Function.update (Function.update r 6 i) 3 l) := by
  have hrot := tree_eq_sum_negWeight tr A
      (fun j l => (vec021 S S' D B B' L.cd j (ℓ 4) l))
      (fun j l => (covec021 S S' D B B' L.cd j (ℓ 4) l))
      (fun j i => (vec012 S S' D B B' (ℓ 6) j L.au i))
      (fun j i => (covec012 S S' D B B' (ℓ 6) j L.au i))
      hcompl (fun j _ =>
        isDualPair_cornerState S S' D B B' hcyc hB L.cd j (ℓ 4) 0 2 1
        (by decide) (by decide) (by decide))
      (vec120 S S' D B B' (ℓ 6) L.cd (ℓ 3) (r 6))
      (vec021 S S' D B B' (ℓ 3) L.au (ℓ 4) (r 3))
  have hW : ∀ j i l, _ = (categoryLabelModel tr S B B' hB).gn (ℓ 4) L.au (ℓ 3) (ℓ 6) L.cd j
        (r 6) i l (r 3) := fun j i l =>
    (negWeight_labelledState S S' D B B' hcyc hB hsep
      ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩
      (pairsFour (ℓ 4) L.au (ℓ 3) (ℓ 6) L.cd j) (statesFour (r 6) i l (r 3))).trans
      (by rw [if_neg (by decide)]; rfl)
  calc windowTree4 S S' D B B' L ℓ r =
    (node (vec102 S S' D B B' L.pt (ℓ 8) (ℓ 2) (r 1))
      (node (vec012 S S' D B B' L.et (ℓ 8) L.cu (r 7))
        (𝟙 (S L.et))
        (𝟙 (S L.cu)))
      (node (vec201 S S' D B B' (ℓ 2) (ℓ 0) (ℓ 4) (r 5))
        (node (vec021 S S' D B B' (ℓ 3) L.au (ℓ 4) (r 3))
    (node (vec120 S S' D B B' (ℓ 6) L.cd (ℓ 3) (r 6))
    (𝟙 (S' L.cd))
    (node (vec102 S S' D B B' (ℓ 6) (ℓ 7) (ℓ 5) (r 4))
      (node (vec021 S S' D B B' L.et L.qt (ℓ 7) (r 9))
        (𝟙 (S' L.et))
        (𝟙 (S L.qt)))
      (node (vec201 S S' D B B' (ℓ 5) L.bb L.bq (r 8))
        (𝟙 (S L.bq))
        (𝟙 (S' L.bb)))))
    (𝟙 (S L.au)) ≫ (α_ _ _ _).hom)
        (node (vec201 S S' D B B' (ℓ 0) L.pb (ℓ 1) (r 0))
          (node (vec021 S S' D B B' L.ad L.bb (ℓ 1) (r 2))
            (𝟙 (S' L.ad))
            (𝟙 (S L.bb)))
          (𝟙 (S' L.pb))))) ⊗≫
        𝟙 (L.sides S S') := by
        simp only [windowTree4, node]
        monoidal
    _ = _ := by
        rw [node_rotate _ _ _ _ _ _ hrot]
        simp only [Preadditive.sum_comp, Linear.smul_comp,
          node_node, node_sum_left, node_smul_left, node_sum_right, node_smul_right,
          monoidalComp]
        refine Finset.sum_congr rfl fun j _ => ?_
        
        refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_)
        exact congrArg₂ (· • ·) (hW j i l)
          (by simp [windowTree5, monoidalComp, Function.update])

/-- **The flip 5**: the tree before it in those after it. -/
theorem windowTree5_eq_sum (L : WindowLabels J) (ℓ : Fin 9 → J) (r : Fin 10 → I₀) (A : Finset J)
    (hcompl : ∑ j ∈ A, tr (S j) (𝟙 (S j)) • ∑ i,
        (covec102 S S' D B B' j L.qt (ℓ 5) i) ≫ (vec102 S S' D B B' j L.qt (ℓ 5) i) =
      𝟙 (S L.qt ⊗ S' (ℓ 5))) :
    windowTree5 S S' D B B' L ℓ r = ∑ j ∈ A, tr (S j) (𝟙 (S j)) • ∑ i, ∑ l,
      (categoryLabelModel tr S B B' hB).gn (ℓ 5) (ℓ 7) (ℓ 6) L.et j L.qt
        l (r 9) i (r 4) •
        windowTree6 S S' D B B' L (Function.update ℓ 7 j)
          (Function.update (Function.update r 9 i) 4 l) := by
  have hrot := tree_eq_sum_negWeight tr A
      (fun j l => (vec021 S S' D B B' L.et j (ℓ 6) l))
      (fun j l => (covec021 S S' D B B' L.et j (ℓ 6) l))
      (fun j i => (vec102 S S' D B B' j L.qt (ℓ 5) i))
      (fun j i => (covec102 S S' D B B' j L.qt (ℓ 5) i))
      hcompl (fun j _ =>
        isDualPair_cornerState S S' D B B' hcyc hB L.et j (ℓ 6) 0 2 1
        (by decide) (by decide) (by decide))
      (vec021 S S' D B B' L.et L.qt (ℓ 7) (r 9))
      (vec102 S S' D B B' (ℓ 6) (ℓ 7) (ℓ 5) (r 4))
  have hW : ∀ j i l, _ = (categoryLabelModel tr S B B' hB).gn (ℓ 5) (ℓ 7) (ℓ 6) L.et j L.qt
        l (r 9) i (r 4) := fun j i l =>
    (negWeight_labelledState S S' D B B' hcyc hB hsep
      ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩
      (pairsFour (ℓ 5) (ℓ 7) (ℓ 6) L.et j L.qt) (statesFour l (r 9) i (r 4))).trans
      (by rw [if_neg (by decide)]; rfl)
  calc windowTree5 S S' D B B' L ℓ r =
    (node (vec102 S S' D B B' L.pt (ℓ 8) (ℓ 2) (r 1))
      (node (vec012 S S' D B B' L.et (ℓ 8) L.cu (r 7))
        (𝟙 (S L.et))
        (𝟙 (S L.cu)))
      (node (vec201 S S' D B B' (ℓ 2) (ℓ 0) (ℓ 4) (r 5))
        (node (vec021 S S' D B B' L.cd (ℓ 3) (ℓ 4) (r 3))
          (𝟙 (S' L.cd))
          (node (vec012 S S' D B B' (ℓ 6) (ℓ 3) L.au (r 6))
            (node (vec102 S S' D B B' (ℓ 6) (ℓ 7) (ℓ 5) (r 4))
    (node (vec021 S S' D B B' L.et L.qt (ℓ 7) (r 9))
    (𝟙 (S' L.et))
    (𝟙 (S L.qt)))
    (node (vec201 S S' D B B' (ℓ 5) L.bb L.bq (r 8))
      (𝟙 (S L.bq))
      (𝟙 (S' L.bb))) ≫ (α_ _ _ _).hom)
            (𝟙 (S L.au))))
        (node (vec201 S S' D B B' (ℓ 0) L.pb (ℓ 1) (r 0))
          (node (vec021 S S' D B B' L.ad L.bb (ℓ 1) (r 2))
            (𝟙 (S' L.ad))
            (𝟙 (S L.bb)))
          (𝟙 (S' L.pb))))) ⊗≫
        𝟙 (L.sides S S') := by
        simp only [windowTree5, node]
        monoidal
    _ = _ := by
        rw [node_rotate _ _ _ _ _ _ hrot]
        simp only [Preadditive.sum_comp, Linear.smul_comp,
          node_node, node_sum_left, node_smul_left, node_sum_right, node_smul_right,
          monoidalComp]
        refine Finset.sum_congr rfl fun j _ => ?_
        
        refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_)
        exact congrArg₂ (· • ·) (hW j i l)
          (by simp [windowTree6, monoidalComp, Function.update])

/-- **The flip 6**: the tree before it in those after it. -/
theorem windowTree6_eq_sum (L : WindowLabels J) (ℓ : Fin 9 → J) (r : Fin 10 → I₀) (A : Finset J)
    (hcompl : ∑ j ∈ A, tr (S j) (𝟙 (S j)) • ∑ i,
        (covec012 S S' D B B' (ℓ 7) j L.au i) ≫ (vec012 S S' D B B' (ℓ 7) j L.au i) =
      𝟙 (S (ℓ 7) ⊗ S L.au)) :
    windowTree6 S S' D B B' L ℓ r = ∑ j ∈ A, tr (S j) (𝟙 (S j)) • ∑ i, ∑ l,
      (categoryLabelModel tr S B B' hB).gp L.au (ℓ 3) (ℓ 6) L.et (ℓ 7) j
        (r 4) l i (r 6) •
        windowTree7 S S' D B B' L (Function.update ℓ 6 j)
          (Function.update (Function.update r 6 i) 4 l) := by
  have hrot := tree_eq_sum_negWeight tr A
      (fun j l => (vec021 S S' D B B' L.et j (ℓ 3) l))
      (fun j l => (covec021 S S' D B B' L.et j (ℓ 3) l))
      (fun j i => (vec012 S S' D B B' (ℓ 7) j L.au i))
      (fun j i => (covec012 S S' D B B' (ℓ 7) j L.au i))
      hcompl (fun j _ =>
        isDualPair_cornerState S S' D B B' hcyc hB L.et j (ℓ 3) 0 2 1
        (by decide) (by decide) (by decide))
      (vec021 S S' D B B' L.et (ℓ 7) (ℓ 6) (r 4))
      (vec012 S S' D B B' (ℓ 6) (ℓ 3) L.au (r 6))
  have hW : ∀ j i l, _ = (categoryLabelModel tr S B B' hB).gp L.au (ℓ 3) (ℓ 6) L.et (ℓ 7) j
        (r 4) l i (r 6) := fun j i l =>
    (negWeight_labelledState S S' D B B' hcyc hB hsep
      ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩
      (pairsFour L.au (ℓ 3) (ℓ 6) L.et (ℓ 7) j) (statesFour (r 4) l i (r 6))).trans
      (by rw [if_pos (by decide)]; rfl)
  calc windowTree6 S S' D B B' L ℓ r =
    (node (vec102 S S' D B B' L.pt (ℓ 8) (ℓ 2) (r 1))
      (node (vec012 S S' D B B' L.et (ℓ 8) L.cu (r 7))
        (𝟙 (S L.et))
        (𝟙 (S L.cu)))
      (node (vec201 S S' D B B' (ℓ 2) (ℓ 0) (ℓ 4) (r 5))
        (node (vec021 S S' D B B' L.cd (ℓ 3) (ℓ 4) (r 3))
          (𝟙 (S' L.cd))
          (node (vec012 S S' D B B' (ℓ 6) (ℓ 3) L.au (r 6))
    (node (vec021 S S' D B B' L.et (ℓ 7) (ℓ 6) (r 4))
    (𝟙 (S' L.et))
    (node (vec102 S S' D B B' (ℓ 7) L.qt (ℓ 5) (r 9))
      (𝟙 (S L.qt))
      (node (vec201 S S' D B B' (ℓ 5) L.bb L.bq (r 8))
        (𝟙 (S L.bq))
        (𝟙 (S' L.bb)))))
    (𝟙 (S L.au)) ≫ (α_ _ _ _).hom))
        (node (vec201 S S' D B B' (ℓ 0) L.pb (ℓ 1) (r 0))
          (node (vec021 S S' D B B' L.ad L.bb (ℓ 1) (r 2))
            (𝟙 (S' L.ad))
            (𝟙 (S L.bb)))
          (𝟙 (S' L.pb))))) ⊗≫
        𝟙 (L.sides S S') := by
        simp only [windowTree6, node]
        monoidal
    _ = _ := by
        rw [node_rotate _ _ _ _ _ _ hrot]
        simp only [Preadditive.sum_comp, Linear.smul_comp,
          node_node, node_sum_left, node_smul_left, node_sum_right, node_smul_right,
          monoidalComp]
        refine Finset.sum_congr rfl fun j _ => ?_
        
        refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_)
        exact congrArg₂ (· • ·) (hW j i l)
          (by simp [windowTree7, monoidalComp, Function.update])

/-- **The flip 7**: the tree before it in those after it. -/
theorem windowTree7_eq_sum (L : WindowLabels J) (ℓ : Fin 9 → J) (r : Fin 10 → I₀) (A : Finset J)
    (hcompl : ∑ j ∈ A, tr (S j) (𝟙 (S j)) • ∑ i,
        (covec012 S S' D B B' (ℓ 4) j (ℓ 1) i) ≫ (vec012 S S' D B B' (ℓ 4) j (ℓ 1) i) =
      𝟙 (S (ℓ 4) ⊗ S (ℓ 1))) :
    windowTree7 S S' D B B' L ℓ r = ∑ j ∈ A, tr (S j) (𝟙 (S j)) • ∑ i, ∑ l,
      (categoryLabelModel tr S B B' hB).gn (ℓ 1) j (ℓ 4) (ℓ 2) (ℓ 0) L.pb
        (r 5) l (r 0) i •
        windowTree8 S S' D B B' L (Function.update ℓ 0 j)
          (Function.update (Function.update r 0 i) 5 l) := by
  have hrot := tree_eq_sum_posWeight tr A
      (fun j i => (vec012 S S' D B B' (ℓ 4) j (ℓ 1) i))
      (fun j i => (covec012 S S' D B B' (ℓ 4) j (ℓ 1) i))
      (fun j l => (vec201 S S' D B B' (ℓ 2) L.pb j l))
      (fun j l => (covec201 S S' D B B' (ℓ 2) L.pb j l))
      hcompl (fun j _ =>
        isDualPair_cornerState S S' D B B' hcyc hB (ℓ 2) L.pb j 2 0 1
        (by decide) (by decide) (by decide))
      (vec201 S S' D B B' (ℓ 2) (ℓ 0) (ℓ 4) (r 5))
      (vec201 S S' D B B' (ℓ 0) L.pb (ℓ 1) (r 0))
  have hW : ∀ j i l, _ = (categoryLabelModel tr S B B' hB).gn (ℓ 1) j (ℓ 4) (ℓ 2) (ℓ 0) L.pb
        (r 5) l (r 0) i := fun j i l =>
    (posWeight_labelledState S S' D B B' hcyc hB hsep
      ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩
      (pairsFour (ℓ 1) j (ℓ 4) (ℓ 2) (ℓ 0) L.pb) (statesFour (r 5) l (r 0) i)).trans
      (by rw [if_pos (by decide)]; rfl)
  calc windowTree7 S S' D B B' L ℓ r =
    (node (vec102 S S' D B B' L.pt (ℓ 8) (ℓ 2) (r 1))
      (node (vec012 S S' D B B' L.et (ℓ 8) L.cu (r 7))
        (𝟙 (S L.et))
        (𝟙 (S L.cu)))
      (node (vec201 S S' D B B' (ℓ 2) (ℓ 0) (ℓ 4) (r 5))
    (node (vec021 S S' D B B' L.cd (ℓ 3) (ℓ 4) (r 3))
      (𝟙 (S' L.cd))
      (node (vec021 S S' D B B' L.et (ℓ 6) (ℓ 3) (r 4))
        (𝟙 (S' L.et))
        (node (vec012 S S' D B B' (ℓ 7) (ℓ 6) L.au (r 6))
          (node (vec102 S S' D B B' (ℓ 7) L.qt (ℓ 5) (r 9))
            (𝟙 (S L.qt))
            (node (vec201 S S' D B B' (ℓ 5) L.bb L.bq (r 8))
              (𝟙 (S L.bq))
              (𝟙 (S' L.bb))))
          (𝟙 (S L.au)))))
    (node (vec201 S S' D B B' (ℓ 0) L.pb (ℓ 1) (r 0))
    (node (vec021 S S' D B B' L.ad L.bb (ℓ 1) (r 2))
      (𝟙 (S' L.ad))
      (𝟙 (S L.bb)))
    (𝟙 (S' L.pb))) ≫ (α_ _ _ _).inv)) ⊗≫
        𝟙 (L.sides S S') := by
        simp only [windowTree7, node]
        monoidal
    _ = _ := by
        rw [node_rotate_symm _ _ _ _ _ _ hrot]
        simp only [Preadditive.sum_comp, Linear.smul_comp,
          node_node', node_sum_right, node_smul_right,
          monoidalComp]
        refine Finset.sum_congr rfl fun j _ => ?_
        
        refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_)
        exact congrArg₂ (· • ·) (hW j i l)
          (by simp [windowTree8, monoidalComp, Function.update])

/-- **The flip 8**: the tree before it in those after it. -/
theorem windowTree8_eq_sum (L : WindowLabels J) (ℓ : Fin 9 → J) (r : Fin 10 → I₀) (A : Finset J)
    (hcompl : ∑ j ∈ A, tr (S j) (𝟙 (S j)) • ∑ i,
        (covec012 S S' D B B' (ℓ 3) j (ℓ 1) i) ≫ (vec012 S S' D B B' (ℓ 3) j (ℓ 1) i) =
      𝟙 (S (ℓ 3) ⊗ S (ℓ 1))) :
    windowTree8 S S' D B B' L ℓ r = ∑ j ∈ A, tr (S j) (𝟙 (S j)) • ∑ i, ∑ l,
      (categoryLabelModel tr S B B' hB).gp (ℓ 1) (ℓ 0) (ℓ 4) L.cd (ℓ 3) j
        (r 3) l i (r 0) •
        windowTree9 S S' D B B' L (Function.update ℓ 4 j)
          (Function.update (Function.update r 3 i) 0 l) := by
  have hrot := tree_eq_sum_negWeight tr A
      (fun j l => (vec021 S S' D B B' L.cd j (ℓ 0) l))
      (fun j l => (covec021 S S' D B B' L.cd j (ℓ 0) l))
      (fun j i => (vec012 S S' D B B' (ℓ 3) j (ℓ 1) i))
      (fun j i => (covec012 S S' D B B' (ℓ 3) j (ℓ 1) i))
      hcompl (fun j _ =>
        isDualPair_cornerState S S' D B B' hcyc hB L.cd j (ℓ 0) 0 2 1
        (by decide) (by decide) (by decide))
      (vec021 S S' D B B' L.cd (ℓ 3) (ℓ 4) (r 3))
      (vec012 S S' D B B' (ℓ 4) (ℓ 0) (ℓ 1) (r 0))
  have hW : ∀ j i l, _ = (categoryLabelModel tr S B B' hB).gp (ℓ 1) (ℓ 0) (ℓ 4) L.cd (ℓ 3) j
        (r 3) l i (r 0) := fun j i l =>
    (negWeight_labelledState S S' D B B' hcyc hB hsep
      ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩
      (pairsFour (ℓ 1) (ℓ 0) (ℓ 4) L.cd (ℓ 3) j) (statesFour (r 3) l i (r 0))).trans
      (by rw [if_pos (by decide)]; rfl)
  calc windowTree8 S S' D B B' L ℓ r =
    (node (vec102 S S' D B B' L.pt (ℓ 8) (ℓ 2) (r 1))
      (node (vec012 S S' D B B' L.et (ℓ 8) L.cu (r 7))
        (𝟙 (S L.et))
        (𝟙 (S L.cu)))
      (node (vec201 S S' D B B' (ℓ 2) L.pb (ℓ 0) (r 5))
        (node (vec012 S S' D B B' (ℓ 4) (ℓ 0) (ℓ 1) (r 0))
    (node (vec021 S S' D B B' L.cd (ℓ 3) (ℓ 4) (r 3))
    (𝟙 (S' L.cd))
    (node (vec021 S S' D B B' L.et (ℓ 6) (ℓ 3) (r 4))
      (𝟙 (S' L.et))
      (node (vec012 S S' D B B' (ℓ 7) (ℓ 6) L.au (r 6))
        (node (vec102 S S' D B B' (ℓ 7) L.qt (ℓ 5) (r 9))
          (𝟙 (S L.qt))
          (node (vec201 S S' D B B' (ℓ 5) L.bb L.bq (r 8))
            (𝟙 (S L.bq))
            (𝟙 (S' L.bb))))
        (𝟙 (S L.au)))))
    (node (vec021 S S' D B B' L.ad L.bb (ℓ 1) (r 2))
      (𝟙 (S' L.ad))
      (𝟙 (S L.bb))) ≫ (α_ _ _ _).hom)
        (𝟙 (S' L.pb)))) ⊗≫
        𝟙 (L.sides S S') := by
        simp only [windowTree8, node]
        monoidal
    _ = _ := by
        rw [node_rotate _ _ _ _ _ _ hrot]
        simp only [Preadditive.sum_comp, Linear.smul_comp,
          node_node, node_sum_left, node_smul_left, node_sum_right, node_smul_right,
          monoidalComp]
        refine Finset.sum_congr rfl fun j _ => ?_
        
        refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_)
        exact congrArg₂ (· • ·) (hW j i l)
          (by simp [windowTree9, monoidalComp, Function.update])

end StateSum
