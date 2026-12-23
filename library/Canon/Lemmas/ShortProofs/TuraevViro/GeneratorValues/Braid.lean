/-
The flip of an edge of the pants as the braiding of the two legs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidFlip

/-!
# The half twist of the pants on the vertices of the Drinfeld centre

The pants with discs coloured by objects of the Drinfeld centre are one 2-cell with an edge from
the first disc to each of the other two.  A vertex of the centre gives the vertex of this 2-cell
in which the legs run into the loops of the two edges.  The half twist that exchanges the two
other discs is one flip of an edge, and on these vertices, summed over the colours of the edge
with the dimensions, the flip is the braiding of the two legs.

## Main definitions

* `loopKinkHom`: the kink of an object of the centre as a morphism of the centre.
* `loopLeg`: the mate of a disc inside the loop of the edge to it.

## Main results

* `circleVertex_eq_comp_loopLeg`: the vertex of two discs with the second inside its loop.
* `sum_scalarDim_smul_flipPastDisc_eq_braiding`: the flip is the braiding.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat StringNet TensorNetwork StateSum

namespace ShortProofs.TuraevViroExtended

section Hom

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The vertex of the tube is natural in the object of the centre. -/
theorem strand_comp_hom {y y' : Center C} (f : y ⟶ y') {A B : C} (R : y'.1 ⟶ A)
    (v : 𝟙_ C ⟶ y.1 ⊗ B) (K : C) : strand y (f.f ≫ R) v K = strand y' R (v ≫ f.f ▷ B) K := by
  have h : (y.2.β K).inv ≫ f.f ▷ K = K ◁ f.f ≫ (y'.2.β K).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, f.comm]
  simp only [strand, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← h, comp_whiskerRight,
    Category.assoc, associator_naturality_left_assoc]

variable [RightRigidCategory C]

/-- The mate `R` of a disc inside the loop of the edge coloured `K` to this disc. -/
def loopLeg (z : Center C) {A : C} (R : z.1 ⟶ A) (K : C) : z.1 ⟶ K ⊗ (A ⊗ (Kᘁ : C)) :=
  (ρ_ z.1).inv ≫ z.1 ◁ η_ K (Kᘁ : C) ≫ (α_ z.1 K (Kᘁ : C)).inv ≫
    (z.2.β K).hom ▷ (Kᘁ : C) ≫ (α_ K z.1 (Kᘁ : C)).hom ≫ K ◁ R ▷ (Kᘁ : C)

/-- The vertex of two discs joined by an edge, on a vertex of the centre, is that vertex with the
second disc inside the loop of the edge. -/
theorem circleVertex_eq_comp_loopLeg (y z : Center C) (u : 𝟙_ (Center C) ⟶ y ⊗ z) {A B : C}
    (R : y.1 ⟶ A) (R₁ : z.1 ⟶ B) (K : C) (g : 𝟙_ C ⟶ y.1 ⊗ z.1) (hg : g = u.f) :
    circleVertex y R (g ≫ y.1 ◁ R₁) K = g ≫ (R ⊗ₘ loopLeg z R₁ K) := by
  calc
    _ = 𝟙 _ ⊗≫ η_ K (Kᘁ : C) ⊗≫ (K ◁ g) ▷ (Kᘁ : C) ⊗≫
          ((K ⊗ y.1) ◁ (R₁ ▷ (Kᘁ : C)) ≫ (y.2.β K).inv ▷ (B ⊗ (Kᘁ : C))) ⊗≫
          R ▷ (K ⊗ (B ⊗ (Kᘁ : C))) ⊗≫ 𝟙 _ := by
      dsimp only [circleVertex, crossCup]
      monoidal
    _ = 𝟙 _ ⊗≫ η_ K (Kᘁ : C) ⊗≫
          (K ◁ g ≫ (α_ K y.1 z.1).inv ≫ (y.2.β K).inv ▷ z.1 ≫ (α_ y.1 K z.1).hom) ▷ (Kᘁ : C) ⊗≫
          (y.1 ◁ (K ◁ R₁ ▷ (Kᘁ : C)) ≫ R ▷ (K ⊗ (B ⊗ (Kᘁ : C)))) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ ((𝟙_ C) ◁ η_ K (Kᘁ : C) ≫ g ▷ (K ⊗ (Kᘁ : C))) ⊗≫
          y.1 ◁ (z.2.β K).hom ▷ (Kᘁ : C) ⊗≫
          (y.1 ◁ (K ◁ R₁ ▷ (Kᘁ : C)) ≫ R ▷ (K ⊗ (B ⊗ (Kᘁ : C)))) ⊗≫ 𝟙 _ := by
      rw [whiskerLeft_comp_halfBraiding_inv y z u K g hg]
      monoidal
    _ = _ := by
      rw [whisker_exchange, tensorHom_def']
      dsimp only [loopLeg]
      monoidal

end Hom

section Centre

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]

/-- The kink of an object of the Drinfeld centre commutes with its half-braiding. -/
theorem loopKink_comm (z : DrinfeldCenter C) (U : C) :
    loopKink (z : Center C) ▷ U ≫ ((z : Center C).2.β U).hom =
      ((z : Center C).2.β U).hom ≫ U ◁ loopKink (z : Center C) := by
  have h : (DrinfeldCenter.forget C).map ((λ_ z).inv ≫ pivotalCoevaluation z ▷ z ≫
      (α_ _ _ _).hom ≫ (zᘁ : DrinfeldCenter C) ◁ (β_ z z).inv ≫ (α_ _ _ _).inv ≫
      ε_ z (zᘁ : DrinfeldCenter C) ▷ z ≫ (λ_ z).hom) = loopKink (z : Center C) := by
    simp only [loopKink, pivotalCoevaluation, Functor.map_comp,
      DrinfeldCenter.forget_map_whiskerLeft, DrinfeldCenter.forget_map_whiskerRight,
      DrinfeldCenter.forget_map_associator_hom, DrinfeldCenter.forget_map_associator_inv,
      DrinfeldCenter.forget_map_leftUnitor_hom, DrinfeldCenter.forget_map_leftUnitor_inv,
      DrinfeldCenter.forget_map_braiding_inv, comp_whiskerRight, Category.assoc]
    rfl
  rw [← h]
  exact DrinfeldCenter.halfBraiding_comm _ U

/-- The kink of an object of the centre as a morphism of the centre. -/
def loopKinkHom (z : Center C) : z ⟶ z :=
  ⟨loopKink z, loopKink_comm z⟩

variable (k : Type w) [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- **The half twist of the pants**: the flip of the edge to the second disc past the third,
summed over the classes of simple objects with the dimensions, carries the vertex of a morphism
of the centre into that of its composite with the braiding of the two legs. -/
theorem sum_scalarDim_smul_flipPastDisc_eq_braiding (hC : IsFusion k C)
    [Fintype (SimpleClass C)] (z₀ z₁ z₂ : Center C) {S A B : C} (a : z₂.1 ⟶ S) (R₀ : z₀.1 ⟶ A)
    (R₁ : z₁.1 ⟶ B) (u : 𝟙_ (Center C) ⟶ z₂ ⊗ (z₀ ⊗ z₁))
    (g : 𝟙_ C ⟶ z₂.1 ⊗ (z₀.1 ⊗ z₁.1)) (hg : g = u.f) (L : C)
    {ι : SimpleClass C → Type*} [∀ κ, Fintype (ι κ)]
    (β : ∀ κ, ι κ → ((Sᘁ : C) ⊗ κ.out ⟶ L)) (β' : ∀ κ, ι κ → (L ⟶ (Sᘁ : C) ⊗ κ.out))
    (h : ∀ κ, IsDualPair (tracePairing (scalarTraceForm k) ((Sᘁ : C) ⊗ κ.out) L) (β κ) (β' κ)) :
    ∑ κ : SimpleClass C, PivotalCategoryB.scalarDim k κ.out • ∑ t,
        β' κ t ≫ capFirst (strand (z₂ ⊗ z₀) (a ⊗ₘ R₀)
            (g ≫ (α_ z₂.1 z₀.1 z₁.1).inv ≫ (z₂.1 ⊗ z₀.1) ◁ R₁) κ.out) ≫
          A ◁ ((capLeft S κ.out ≫ S ◁ β κ t) ▷ B) ≫
          A ◁ (α_ S L B).hom ≫ (α_ A S (L ⊗ B)).inv =
      strand (z₀ ⊗ z₂) (R₀ ⊗ₘ a)
        (turnEquiv z₂.1 (z₀.1 ⊗ z₁.1) g ≫ (α_ z₀.1 z₁.1 z₂.1).hom ≫
          z₀.1 ◁ (z₁.2.β z₂.1).hom ≫ (α_ z₀.1 z₂.1 z₁.1).inv ≫ (z₀.1 ⊗ z₂.1) ◁ R₁) L := by
  let F : z₂ ⊗ z₀ ⟶ z₀ ⊗ z₂ := loopKinkHom z₂ ▷ z₀ ≫ (β_ z₀ z₂).inv
  have hF : F.f = loopKink z₂ ▷ z₀.1 ≫ (z₀.2.β z₂.1).inv := by
    have hb : (β_ z₀ z₂).inv.f = (z₀.2.β z₂.1).inv :=
      (Iso.inv_ext (f := z₀.2.β z₂.1)
        (congrArg Center.Hom.f (β_ z₀ z₂).hom_inv_id)).symm
    exact congrArg (loopKink z₂ ▷ z₀.1 ≫ ·) hb
  refine (sum_scalarDim_smul_flipPastDisc k hC (z₂ ⊗ z₀) (a ⊗ₘ R₀) _ L β β' h).trans ?_
  rw [swapLeg_tensorHom, ← Category.assoc (loopKink z₂ ▷ z₀.1), ← hF]
  refine (strand_comp_hom F (R₀ ⊗ₘ a) _ L).trans (congrArg (strand (z₀ ⊗ z₂) (R₀ ⊗ₘ a) · L) ?_)
  rw [hF]
  have hk : g ≫ loopKink z₂ ▷ (z₀.1 ⊗ z₁.1) = turnEquiv z₂.1 (z₀.1 ⊗ z₁.1) g ≫
      (α_ z₀.1 z₁.1 z₂.1).hom ≫ z₀.1 ◁ (z₁.2.β z₂.1).hom ≫ (α_ z₀.1 z₂.1 z₁.1).inv ≫
      (z₀.2.β z₂.1).hom ▷ z₁.1 ≫ (α_ z₂.1 z₀.1 z₁.1).hom := by
    subst hg
    refine (comp_loopKink z₂ (z₀ ⊗ z₁) u).trans (congrArg (_ ≫ ·) ?_)
    simp
  change (g ≫ (α_ z₂.1 z₀.1 z₁.1).inv ≫ (z₂.1 ⊗ z₀.1) ◁ R₁) ≫
      (loopKink z₂ ▷ z₀.1 ≫ (z₀.2.β z₂.1).inv) ▷ B = _
  simp only [Category.assoc]
  rw [whisker_exchange, comp_whiskerRight, Category.assoc,
    ← associator_inv_naturality_left_assoc, reassoc_of% hk]
  simp

end Centre

end ShortProofs.TuraevViroExtended
