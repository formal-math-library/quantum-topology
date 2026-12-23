/-
A spoke of a tree slid out of the loop of another edge.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Braid

/-!
# A spoke slid out of a loop

On the vertices of a sphere with discs coloured in the Drinfeld centre every edge of a tree is a
loop around the discs beyond it, crossing their strands by the half-braidings.  The spoke `K` to
a disc inside the loop `J` is slid along `J`: the new spoke `L` and the loop `J` around the other
discs, summed over the colours of `L` with the dimensions and contracted along a dual pair for
`J ⊗ K` and `L`, are the old vertex.  Nothing is assumed on `J` and `K`, so `J` may be the
product along a path.

## Main definitions

* `slideCap`: the contraction along a pair `β : J ⊗ K ⟶ L`, `β' : L ⟶ J ⊗ K`.

## Main results

* `loopLeg_tensor_comp_slideCap`: the contraction of two loops is natural in the pair.
* `sum_scalarDim_smul_loopLeg_slide`: the slide.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat StringNet TensorNetwork StateSum

namespace ShortProofs.TuraevViroExtended

section Slide

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The strand `β : J ⊗ K ⟶ L` bent to the legs `Lᘁ`, `J` and `Kᘁ`. -/
def slideCorner {J K L : C} (β : J ⊗ K ⟶ L) : (Lᘁ : C) ⊗ J ⟶ (Kᘁ : C) :=
  capRight K ((Lᘁ : C) ⊗ J) ≫
    ((α_ (Lᘁ : C) J K).hom ≫ (Lᘁ : C) ◁ β ≫ ε_ L (Lᘁ : C)) ▷ (Kᘁ : C) ≫ (λ_ (Kᘁ : C)).hom

/-- The vertex with the two legs `L A Lᘁ` and `J B Jᘁ` contracted along `β` and `β'` to one with
the legs `J K A Kᘁ B Jᘁ`. -/
def slideCap (A B : C) {J K L : C} (β : J ⊗ K ⟶ L) (β' : L ⟶ J ⊗ K) :
    (L ⊗ (A ⊗ (Lᘁ : C))) ⊗ (J ⊗ (B ⊗ (Jᘁ : C))) ⟶
      J ⊗ (((K ⊗ (A ⊗ (Kᘁ : C))) ⊗ B) ⊗ (Jᘁ : C)) :=
  𝟙 _ ⊗≫ β' ▷ (A ⊗ (((Lᘁ : C) ⊗ J) ⊗ (B ⊗ (Jᘁ : C)))) ⊗≫
    ((J ⊗ K) ⊗ A) ◁ slideCorner β ▷ (B ⊗ (Jᘁ : C)) ⊗≫ 𝟙 _

/-- The coevaluation of `L` under the pair and the bent strand is the composite of the pair
beside a coevaluation of `K`. -/
theorem coevaluation_comp_slideCorner {J K L : C} (β : J ⊗ K ⟶ L) (β' : L ⟶ J ⊗ K) :
    𝟙 J ⊗≫ (η_ L (Lᘁ : C) ≫ β' ▷ (Lᘁ : C)) ▷ J ⊗≫ (J ⊗ K) ◁ slideCorner β =
      𝟙 J ⊗≫ J ◁ η_ K (Kᘁ : C) ⊗≫ (β ≫ β') ▷ (Kᘁ : C) := by
  calc
    _ = 𝟙 _ ⊗≫ η_ L (Lᘁ : C) ▷ J ⊗≫
          (β' ▷ ((Lᘁ : C) ⊗ J) ≫
            (J ⊗ K) ◁ ((ρ_ ((Lᘁ : C) ⊗ J)).inv ≫ ((Lᘁ : C) ⊗ J) ◁ η_ K (Kᘁ : C))) ⊗≫
          (J ⊗ K) ◁ (((Lᘁ : C) ◁ β ≫ ε_ L (Lᘁ : C)) ▷ (Kᘁ : C)) ⊗≫ 𝟙 _ := by
      dsimp only [slideCorner, capRight]
      monoidal
    _ = 𝟙 _ ⊗≫ (η_ L (Lᘁ : C) ▷ J ≫ (L ⊗ (Lᘁ : C)) ◁ ((ρ_ J).inv ≫ J ◁ η_ K (Kᘁ : C))) ⊗≫
          (β' ▷ (((Lᘁ : C) ⊗ (J ⊗ K))) ≫
            (J ⊗ K) ◁ ((Lᘁ : C) ◁ β ≫ ε_ L (Lᘁ : C))) ▷ (Kᘁ : C) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ J ◁ η_ K (Kᘁ : C) ⊗≫
          (η_ L (Lᘁ : C) ▷ (J ⊗ K) ≫ (L ⊗ (Lᘁ : C)) ◁ β) ▷ (Kᘁ : C) ⊗≫
          L ◁ ε_ L (Lᘁ : C) ▷ (Kᘁ : C) ⊗≫ β' ▷ (Kᘁ : C) := by
      rw [← whisker_exchange, ← whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ J ◁ η_ K (Kᘁ : C) ⊗≫ β ▷ (Kᘁ : C) ⊗≫
          (η_ L (Lᘁ : C) ▷ L ⊗≫ L ◁ ε_ L (Lᘁ : C)) ▷ (Kᘁ : C) ⊗≫ β' ▷ (Kᘁ : C) := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']
      monoidal

/-- The two loops with the endomorphism `X` of `J ⊗ K` in the place of the contracted edge. -/
def slideVertex (z₁ z₂ : Center C) {A B : C} (R₁ : z₁.1 ⟶ A) (R₂ : z₂.1 ⟶ B) (J K : C)
    (X : J ⊗ K ⟶ J ⊗ K) : z₁.1 ⊗ z₂.1 ⟶ J ⊗ (((K ⊗ (A ⊗ (Kᘁ : C))) ⊗ B) ⊗ (Jᘁ : C)) :=
  𝟙 _ ⊗≫ z₁.1 ◁ (z₂.1 ◁ η_ J (Jᘁ : C) ⊗≫ (z₂.2.β J).hom ▷ (Jᘁ : C)) ⊗≫
    z₁.1 ◁ (J ◁ η_ K (Kᘁ : C) ⊗≫ X ▷ (Kᘁ : C)) ▷ (z₂.1 ⊗ (Jᘁ : C)) ⊗≫
    (z₁.2.β (J ⊗ K)).hom ▷ ((Kᘁ : C) ⊗ (z₂.1 ⊗ (Jᘁ : C))) ⊗≫
    (J ⊗ K) ◁ R₁ ▷ ((Kᘁ : C) ⊗ (z₂.1 ⊗ (Jᘁ : C))) ⊗≫
    ((J ⊗ K) ⊗ (A ⊗ (Kᘁ : C))) ◁ R₂ ▷ (Jᘁ : C) ⊗≫ 𝟙 _

/-- **The contraction of two loops**: it depends on the pair through its composite. -/
theorem loopLeg_tensor_comp_slideCap (z₁ z₂ : Center C) {A B : C} (R₁ : z₁.1 ⟶ A)
    (R₂ : z₂.1 ⟶ B) {J K L : C} (β : J ⊗ K ⟶ L) (β' : L ⟶ J ⊗ K) :
    (loopLeg z₁ R₁ L ⊗ₘ loopLeg z₂ R₂ J) ≫ slideCap A B β β' =
      slideVertex z₁ z₂ R₁ R₂ J K (β ≫ β') := by
  calc
    _ = 𝟙 _ ⊗≫ z₁.1 ◁ (z₂.1 ◁ η_ J (Jᘁ : C) ⊗≫ (z₂.2.β J).hom ▷ (Jᘁ : C)) ⊗≫
          ((z₁.1 ⊗ J) ◁ R₂ ▷ (Jᘁ : C) ≫ (loopLeg z₁ R₁ L ▷ J) ▷ (B ⊗ (Jᘁ : C))) ⊗≫
          β' ▷ (A ⊗ (((Lᘁ : C) ⊗ J) ⊗ (B ⊗ (Jᘁ : C)))) ⊗≫
          ((J ⊗ K) ⊗ A) ◁ slideCorner β ▷ (B ⊗ (Jᘁ : C)) ⊗≫ 𝟙 _ := by
      dsimp only [slideCap]
      rw [tensorHom_def']
      dsimp only [loopLeg]
      monoidal
    _ = 𝟙 _ ⊗≫ z₁.1 ◁ (z₂.1 ◁ η_ J (Jᘁ : C) ⊗≫ (z₂.2.β J).hom ▷ (Jᘁ : C)) ⊗≫
          loopLeg z₁ R₁ L ▷ (J ⊗ (z₂.1 ⊗ (Jᘁ : C))) ⊗≫
          (L ◁ ((A ⊗ ((Lᘁ : C) ⊗ J)) ◁ R₂ ▷ (Jᘁ : C)) ≫
            β' ▷ ((A ⊗ ((Lᘁ : C) ⊗ J)) ⊗ (B ⊗ (Jᘁ : C)))) ⊗≫
          ((J ⊗ K) ⊗ A) ◁ slideCorner β ▷ (B ⊗ (Jᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ z₁.1 ◁ (z₂.1 ◁ η_ J (Jᘁ : C) ⊗≫ (z₂.2.β J).hom ▷ (Jᘁ : C)) ⊗≫
          loopLeg z₁ R₁ L ▷ (J ⊗ (z₂.1 ⊗ (Jᘁ : C))) ⊗≫
          β' ▷ ((A ⊗ ((Lᘁ : C) ⊗ J)) ⊗ (z₂.1 ⊗ (Jᘁ : C))) ⊗≫
          ((J ⊗ K) ⊗ A) ◁ (((Lᘁ : C) ⊗ J) ◁ R₂ ▷ (Jᘁ : C) ≫
            slideCorner β ▷ (B ⊗ (Jᘁ : C))) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ z₁.1 ◁ (z₂.1 ◁ η_ J (Jᘁ : C) ⊗≫ (z₂.2.β J).hom ▷ (Jᘁ : C)) ⊗≫
          z₁.1 ◁ η_ L (Lᘁ : C) ▷ (J ⊗ (z₂.1 ⊗ (Jᘁ : C))) ⊗≫
          (z₁.2.β L).hom ▷ (((Lᘁ : C) ⊗ J) ⊗ (z₂.1 ⊗ (Jᘁ : C))) ⊗≫
          (L ◁ R₁ ▷ (((Lᘁ : C) ⊗ J) ⊗ (z₂.1 ⊗ (Jᘁ : C))) ≫
            β' ▷ (A ⊗ (((Lᘁ : C) ⊗ J) ⊗ (z₂.1 ⊗ (Jᘁ : C))))) ⊗≫
          ((J ⊗ K) ⊗ A) ◁ slideCorner β ▷ (z₂.1 ⊗ (Jᘁ : C)) ⊗≫
          ((J ⊗ K) ⊗ (A ⊗ (Kᘁ : C))) ◁ R₂ ▷ (Jᘁ : C) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      dsimp only [loopLeg]
      monoidal
    _ = 𝟙 _ ⊗≫ z₁.1 ◁ (z₂.1 ◁ η_ J (Jᘁ : C) ⊗≫ (z₂.2.β J).hom ▷ (Jᘁ : C)) ⊗≫
          z₁.1 ◁ η_ L (Lᘁ : C) ▷ (J ⊗ (z₂.1 ⊗ (Jᘁ : C))) ⊗≫
          (z₁.2.β L).hom ▷ (((Lᘁ : C) ⊗ J) ⊗ (z₂.1 ⊗ (Jᘁ : C))) ⊗≫
          β' ▷ (z₁.1 ⊗ (((Lᘁ : C) ⊗ J) ⊗ (z₂.1 ⊗ (Jᘁ : C)))) ⊗≫
          (J ⊗ K) ◁ (R₁ ▷ (((Lᘁ : C) ⊗ J) ⊗ (z₂.1 ⊗ (Jᘁ : C))) ≫ A ◁ slideCorner β ▷ (z₂.1 ⊗ (Jᘁ : C))) ⊗≫
          ((J ⊗ K) ⊗ (A ⊗ (Kᘁ : C))) ◁ R₂ ▷ (Jᘁ : C) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ z₁.1 ◁ (z₂.1 ◁ η_ J (Jᘁ : C) ⊗≫ (z₂.2.β J).hom ▷ (Jᘁ : C)) ⊗≫
          z₁.1 ◁ η_ L (Lᘁ : C) ▷ (J ⊗ (z₂.1 ⊗ (Jᘁ : C))) ⊗≫
          ((z₁.2.β L).hom ▷ (((Lᘁ : C) ⊗ J) ⊗ (z₂.1 ⊗ (Jᘁ : C))) ≫
            ((β' ▷ z₁.1) ▷ (((Lᘁ : C) ⊗ J) ⊗ (z₂.1 ⊗ (Jᘁ : C))))) ⊗≫
          ((J ⊗ K) ⊗ z₁.1) ◁ slideCorner β ▷ (z₂.1 ⊗ (Jᘁ : C)) ⊗≫
          (J ⊗ K) ◁ R₁ ▷ ((Kᘁ : C) ⊗ (z₂.1 ⊗ (Jᘁ : C))) ⊗≫
          ((J ⊗ K) ⊗ (A ⊗ (Kᘁ : C))) ◁ R₂ ▷ (Jᘁ : C) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ z₁.1 ◁ (z₂.1 ◁ η_ J (Jᘁ : C) ⊗≫ (z₂.2.β J).hom ▷ (Jᘁ : C)) ⊗≫
          z₁.1 ◁ (η_ L (Lᘁ : C) ≫ β' ▷ (Lᘁ : C)) ▷ (J ⊗ (z₂.1 ⊗ (Jᘁ : C))) ⊗≫
          ((z₁.2.β (J ⊗ K)).hom ▷ (((Lᘁ : C) ⊗ J) ⊗ (z₂.1 ⊗ (Jᘁ : C))) ≫
            ((J ⊗ K) ⊗ z₁.1) ◁ slideCorner β ▷ (z₂.1 ⊗ (Jᘁ : C))) ⊗≫
          (J ⊗ K) ◁ R₁ ▷ ((Kᘁ : C) ⊗ (z₂.1 ⊗ (Jᘁ : C))) ⊗≫
          ((J ⊗ K) ⊗ (A ⊗ (Kᘁ : C))) ◁ R₂ ▷ (Jᘁ : C) ⊗≫ 𝟙 _ := by
      rw [← comp_whiskerRight (z₁.2.β L).hom (β' ▷ z₁.1), ← z₁.2.naturality]
      monoidal
    _ = 𝟙 _ ⊗≫ z₁.1 ◁ (z₂.1 ◁ η_ J (Jᘁ : C) ⊗≫ (z₂.2.β J).hom ▷ (Jᘁ : C)) ⊗≫
          z₁.1 ◁ (𝟙 J ⊗≫ (η_ L (Lᘁ : C) ≫ β' ▷ (Lᘁ : C)) ▷ J ⊗≫ (J ⊗ K) ◁ slideCorner β) ▷
            (z₂.1 ⊗ (Jᘁ : C)) ⊗≫
          (z₁.2.β (J ⊗ K)).hom ▷ ((Kᘁ : C) ⊗ (z₂.1 ⊗ (Jᘁ : C))) ⊗≫
          (J ⊗ K) ◁ R₁ ▷ ((Kᘁ : C) ⊗ (z₂.1 ⊗ (Jᘁ : C))) ⊗≫
          ((J ⊗ K) ⊗ (A ⊗ (Kᘁ : C))) ◁ R₂ ▷ (Jᘁ : C) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by
      rw [coevaluation_comp_slideCorner]
      dsimp only [slideVertex]
      monoidal

/-- With the identity in the place of the contracted edge the loop `J` runs around both. -/
theorem slideVertex_id (z₁ z₂ : Center C) {A B : C} (R₁ : z₁.1 ⟶ A) (R₂ : z₂.1 ⟶ B) (J K : C) :
    slideVertex z₁ z₂ R₁ R₂ J K (𝟙 _) =
      loopLeg (z₁ ⊗ z₂) (loopLeg z₁ R₁ K ⊗ₘ R₂) J := by
  dsimp only [slideVertex, loopLeg]
  rw [z₁.2.monoidal]
  simp only [Center.tensor_β, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ z₁.1 ◁ (z₂.1 ◁ η_ J (Jᘁ : C) ⊗≫ (z₂.2.β J).hom ▷ (Jᘁ : C)) ⊗≫
          (((z₁.1 ⊗ J) ◁ η_ K (Kᘁ : C) ≫ (z₁.2.β J).hom ▷ (K ⊗ (Kᘁ : C))) ▷
            (z₂.1 ⊗ (Jᘁ : C))) ⊗≫
          J ◁ (z₁.2.β K).hom ▷ ((Kᘁ : C) ⊗ (z₂.1 ⊗ (Jᘁ : C))) ⊗≫
          (J ⊗ K) ◁ R₁ ▷ ((Kᘁ : C) ⊗ (z₂.1 ⊗ (Jᘁ : C))) ⊗≫
          ((J ⊗ K) ⊗ (A ⊗ (Kᘁ : C))) ◁ R₂ ▷ (Jᘁ : C) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [whisker_exchange, tensorHom_def]
      monoidal

end Slide

section Linear

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C]

/-- **The slide of a spoke out of a loop**: the spoke `L` to the first disc and the loop `J`
around the second, summed over `L` with the dimensions and contracted, are the loop `J` around
both, with the spoke `K` inside. -/
theorem sum_scalarDim_smul_loopLeg_slide (hC : IsFusion k C) [Fintype (SimpleClass C)]
    (z₁ z₂ : Center C) {A B : C} (R₁ : z₁.1 ⟶ A) (R₂ : z₂.1 ⟶ B) (J K : C)
    {ι : SimpleClass C → Type*} [∀ κ, Fintype (ι κ)] (β : ∀ κ, ι κ → (J ⊗ K ⟶ κ.out))
    (β' : ∀ κ, ι κ → (κ.out ⟶ J ⊗ K))
    (h : ∀ κ, IsDualPair (tracePairing (scalarTraceForm k) κ.out (J ⊗ K)) (β' κ) (β κ)) :
    ∑ κ : SimpleClass C, PivotalCategoryB.scalarDim k κ.out • ∑ t,
        (loopLeg z₁ R₁ κ.out ⊗ₘ loopLeg z₂ R₂ J) ≫ slideCap A B (β κ t) (β' κ t) =
      loopLeg (z₁ ⊗ z₂) (loopLeg z₁ R₁ K ⊗ₘ R₂) J := by
  have hid : ∑ κ : SimpleClass C, PivotalCategoryB.scalarDim k κ.out •
      ∑ t, β κ t ≫ β' κ t = 𝟙 (J ⊗ K) :=
    sum_scalarDim_smul_sum_comp k hC (J ⊗ K) β' β h
  simp only [loopLeg_tensor_comp_slideCap]
  rw [← slideVertex_id, ← hid]
  simp only [slideVertex, monoidalComp, sum_whiskerRight, MonoidalLinear.smul_whiskerRight,
    whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, Preadditive.sum_comp, Preadditive.comp_sum,
    Linear.smul_comp, Linear.comp_smul]

end Linear

end ShortProofs.TuraevViroExtended
