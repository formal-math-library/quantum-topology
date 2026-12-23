/-
The vertices of the pants cut along both edges to one leg, merged along either edge.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidFlip
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.WindingVertex

/-!
# The pants cut along the edge and the edge around the other leg

The edge `K` to a disc with the word `B` and the edge `L` that runs to it around `S` cut the
pants into the 2-cell with the sides `A`, `K`, `B`, `L` and the one with the sides `L`, `K`, `S`.
A morphism `w : L ⟶ A ⊗ (K ⊗ B)` gives the vertex of the first and `u : K ⟶ S ⊗ L` that of the
second.  Merged along `L` they are the bent `u ≫ S ◁ w`, merged along `K` the bent
`w ≫ A ◁ u ▷ B`; so the states of the two decompositions with one edge are the two sides of the
flip past the disc.

## Main definitions

* `nearVertex`, `farVertex`: the two vertices.

## Main results

* `sum_scalarDim_smul_merge_old`, `sum_scalarDim_smul_merge_new`: the two merged vertices.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat StringNet TensorNetwork StateSum

namespace ShortProofs.TuraevViroExtended

section Vertices

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The vertex of the 2-cell in front of the new edge `L`, bent from a morphism of `L`. -/
def nearVertex {L W : C} (w : L ⟶ W) : 𝟙_ C ⟶ W ⊗ (Lᘁ : C) :=
  η_ L (Lᘁ : C) ≫ w ▷ (Lᘁ : C)

/-- The vertex of the 2-cell behind the edge `K`, bent from a morphism of `K` and read from the
new edge `L`. -/
noncomputable def farVertex {S L K : C} (u : K ⟶ S ⊗ L) : 𝟙_ C ⟶ L ⊗ ((Kᘁ : C) ⊗ S) :=
  turnEquiv S (L ⊗ (Kᘁ : C)) (η_ K (Kᘁ : C) ≫ u ▷ (Kᘁ : C) ≫ (α_ S L (Kᘁ : C)).hom) ≫
    (α_ L (Kᘁ : C) S).hom

/-- The mate of the near vertex at the new edge. -/
theorem contractLeg_turn_nearVertex {L W : C} (w : L ⟶ W) :
    contractLeg (pivotalEvaluation L) (turnEquiv W (Lᘁ : C) (nearVertex w)) = w := by
  rw [nearVertex, turnEquiv_coevaluation_comp_whiskerRight, contractLeg_pivotalEvaluation_bend]

/-- The mate of the far vertex at the old edge. -/
theorem contractLeg_turn_farVertex {S L K : C} (u : K ⟶ S ⊗ L) :
    contractLeg (pivotalEvaluation K)
        (turnEquiv L ((Kᘁ : C) ⊗ S) (farVertex u) ≫ (α_ (Kᘁ : C) S L).hom) = u := by
  have h := turnEquiv_tensor S L (Kᘁ : C) (η_ K (Kᘁ : C) ≫ u ▷ (Kᘁ : C))
  rw [turnEquiv_coevaluation_comp_whiskerRight, Category.assoc] at h
  rw [farVertex, ← h, contractLeg_pivotalEvaluation_bend]

/-- Merging along the new edge bends `u ≫ S ◁ w`. -/
theorem farVertex_comp_whiskerRight {S L K W : C} (u : K ⟶ S ⊗ L) (w : L ⟶ W) :
    farVertex u ≫ w ▷ ((Kᘁ : C) ⊗ S) =
      turnEquiv S (W ⊗ (Kᘁ : C))
          (η_ K (Kᘁ : C) ≫ (u ≫ S ◁ w) ▷ (Kᘁ : C) ≫ (α_ S W (Kᘁ : C)).hom) ≫
        (α_ W (Kᘁ : C) S).hom := by
  have h : η_ K (Kᘁ : C) ≫ (u ≫ S ◁ w) ▷ (Kᘁ : C) ≫ (α_ S W (Kᘁ : C)).hom =
      (η_ K (Kᘁ : C) ≫ u ▷ (Kᘁ : C) ≫ (α_ S L (Kᘁ : C)).hom) ≫ (𝟙 S ⊗ₘ w ▷ (Kᘁ : C)) := by
    rw [id_tensorHom]; monoidal
  rw [h, turnEquiv_comp_tensorHom, tensorHom_id, farVertex]
  simp

/-- Merging along the old edge bends `w ≫ A ◁ u ▷ B`. -/
theorem turn_nearVertex_comp_whiskerRight {S A B L K : C} (w : L ⟶ A ⊗ (K ⊗ B))
    (u : K ⟶ S ⊗ L) :
    turnEquiv A ((K ⊗ B) ⊗ (Lᘁ : C)) (nearVertex w ≫ (α_ A (K ⊗ B) (Lᘁ : C)).hom) ≫
        u ▷ B ▷ (Lᘁ : C) ▷ A =
      turnEquiv A (((S ⊗ L) ⊗ B) ⊗ (Lᘁ : C)) (η_ L (Lᘁ : C) ≫
        (w ≫ A ◁ u ▷ B) ▷ (Lᘁ : C) ≫ (α_ A ((S ⊗ L) ⊗ B) (Lᘁ : C)).hom) := by
  have h : η_ L (Lᘁ : C) ≫ (w ≫ A ◁ u ▷ B) ▷ (Lᘁ : C) ≫
        (α_ A ((S ⊗ L) ⊗ B) (Lᘁ : C)).hom =
      (nearVertex w ≫ (α_ A (K ⊗ B) (Lᘁ : C)).hom) ≫ (𝟙 A ⊗ₘ u ▷ B ▷ (Lᘁ : C)) := by
    rw [id_tensorHom, nearVertex]; monoidal
  rw [h, turnEquiv_comp_tensorHom, tensorHom_id]

end Vertices

section Fusion

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]
  (k : Type w) [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

omit [IsAlgClosed k] [Linear k C] [MonoidalLinear k C] in
/-- Turning carries a sum to the sum of the turned morphisms. -/
theorem turnEquiv_sum {A W : C} {ι : Type*} (s : Finset ι) (ψ : ι → (𝟙_ C ⟶ A ⊗ W)) :
    turnEquiv A W (∑ i ∈ s, ψ i) = ∑ i ∈ s, turnEquiv A W (ψ i) :=
  map_sum (AddMonoidHom.mk' (turnEquiv A W) (turnEquiv_add A W)) ψ s

/-- **Merged along the new edge**, the sum over its colours is the vertex with the old edge. -/
theorem sum_scalarDim_smul_merge_old (hC : IsFusion k C) [Fintype (SimpleClass C)] {S A Y K : C}
    (p : K ⟶ (S ⊗ A) ⊗ Y) {ι : SimpleClass C → Type*} [∀ L, Fintype (ι L)]
    (β : ∀ L, ι L → ((Sᘁ : C) ⊗ K ⟶ L.out)) (β' : ∀ L, ι L → (L.out ⟶ (Sᘁ : C) ⊗ K))
    (h : ∀ L, IsDualPair (tracePairing (scalarTraceForm k) ((Sᘁ : C) ⊗ K) L.out) (β L) (β' L)) :
    ∑ L : SimpleClass C, PivotalCategoryB.scalarDim k L.out • ∑ t,
        farVertex (capLeft S K ≫ S ◁ β L t) ≫ (β' L t ≫ capFirst p) ▷ ((Kᘁ : C) ⊗ S) =
      turnEquiv S ((A ⊗ Y) ⊗ (Kᘁ : C))
          (η_ K (Kᘁ : C) ≫ (p ≫ (α_ S A Y).hom) ▷ (Kᘁ : C) ≫ (α_ S (A ⊗ Y) (Kᘁ : C)).hom) ≫
        (α_ (A ⊗ Y) (Kᘁ : C) S).hom := by
  conv_rhs => rw [← sum_scalarDim_smul_split k hC p β β' h]
  simp only [farVertex_comp_whiskerRight, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Preadditive.sum_comp, Linear.smul_comp, sum_whiskerRight, MonoidalLinear.smul_whiskerRight,
    Preadditive.comp_sum, Linear.comp_smul, turnEquiv_sum, turnEquiv_smul]

/-- **Merged along the old edge**, the sum over its colours is the vertex with the new edge and
the word `S` carried to the other side. -/
theorem sum_scalarDim_smul_merge_new (hC : IsFusion k C) [Fintype (SimpleClass C)]
    (y : Center C) {S A B : C} (R : y.1 ⟶ S ⊗ A) (v : 𝟙_ C ⟶ y.1 ⊗ B) (L : C)
    {ι : SimpleClass C → Type*} [∀ κ, Fintype (ι κ)]
    (β : ∀ κ, ι κ → ((Sᘁ : C) ⊗ κ.out ⟶ L)) (β' : ∀ κ, ι κ → (L ⟶ (Sᘁ : C) ⊗ κ.out))
    (h : ∀ κ, IsDualPair (tracePairing (scalarTraceForm k) ((Sᘁ : C) ⊗ κ.out) L) (β κ) (β' κ)) :
    ∑ κ : SimpleClass C, PivotalCategoryB.scalarDim k κ.out • ∑ t,
        turnEquiv A ((κ.out ⊗ B) ⊗ (Lᘁ : C))
            (nearVertex (β' κ t ≫ capFirst (strand y R v κ.out)) ≫
              (α_ A (κ.out ⊗ B) (Lᘁ : C)).hom) ≫
          (capLeft S κ.out ≫ S ◁ β κ t) ▷ B ▷ (Lᘁ : C) ▷ A =
      turnEquiv A (((S ⊗ L) ⊗ B) ⊗ (Lᘁ : C)) (η_ L (Lᘁ : C) ≫
        (strand y (swapLeg y R) v L ≫ (α_ A S (L ⊗ B)).hom ≫ A ◁ (α_ S L B).inv) ▷ (Lᘁ : C) ≫
        (α_ A ((S ⊗ L) ⊗ B) (Lᘁ : C)).hom) := by
  conv_rhs => rw [← sum_scalarDim_smul_flipPastDisc k hC y R v L β β' h]
  simp only [turn_nearVertex_comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
    Category.comp_id, Preadditive.sum_comp, Linear.smul_comp, sum_whiskerRight,
    MonoidalLinear.smul_whiskerRight, Preadditive.comp_sum, Linear.comp_smul, turnEquiv_sum,
    turnEquiv_smul]

end Fusion

end ShortProofs.TuraevViroExtended
