/-
The mates of the two vertices at a tube between the trees of two spheres.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorCross
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.LoopLemma
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.WindingVertex
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.CircleVertex
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeMate

/-!
# The mates at a tube

A tube joins the disc of the root side of one tree sphere to the disc of a leaf of another.  The
vertex of the tube, merged with the tree of the first sphere, carries the evaluation of that tree,
bent by the pairing of the two colours, across the tube.

## Main results

* `contractLeg_turnEquiv_comp`: the evaluation bent by a pairing.
* `crossCup_merge`: the vertex of the tube merged with the first tree.
* `tubeMate`, `tubeMate_hom`: the mate at the tube and its value on a morphism of the centre.
* `contractLeg_tube`: the mate of the vertex of the tube merged with the first tree and read
  across its edge.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism on the legs of a mated vertex other than the first comes after the mate. -/
theorem contractLeg_comp_tensorHom {A B A₀ W W' : C} (e : B ⊗ A ⟶ 𝟙_ C) (φ : 𝟙_ C ⟶ A₀ ⊗ W)
    (a : A₀ ⟶ A) (g : W ⟶ W') :
    contractLeg e (φ ≫ (a ⊗ₘ g)) = contractLeg e (φ ≫ a ▷ W) ≫ g := by
  rw [tensorHom_def, ← Category.assoc]
  exact contractLeg_comp_whiskerLeft e _ g

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- **The evaluation of the first tree, bent by the pairing of the colours.**  `u` is the vertex
of the disc on the root side and `φ` that of the 2-cell from the root side; `val` is the value of
the rest of the tree. -/
theorem contractLeg_turnEquiv_comp {z₁ z₂ A A' W B : C} (π : z₂ ⊗ z₁ ⟶ 𝟙_ C)
    (e : A ⊗ A' ⟶ 𝟙_ C) (u : 𝟙_ C ⟶ z₁ ⊗ A') (φ : 𝟙_ C ⟶ A ⊗ W) (val : W ⟶ B) :
    contractLeg π (φ ≫ (contractLeg e (turnEquiv z₁ A' u) ⊗ₘ val)) =
      contractLeg π u ≫ contractLeg (bentPairing e) φ ≫ val := by
  have h : φ ≫ contractLeg e (turnEquiv z₁ A' u) ▷ W =
      u ≫ z₁ ◁ contractLeg (bentPairing e) φ := by
    apply (turnEquiv z₁ W).injective
    rw [turnEquiv_contractLeg]
    conv_rhs => rw [← id_tensorHom, turnEquiv_comp_tensorHom, tensorHom_id]
  rw [tensorHom_def, ← Category.assoc, contractLeg_comp_whiskerLeft, h,
    contractLeg_comp_whiskerLeft, Category.assoc]

/-- **The vertex of the tube merged with the first tree**: the mate of the first disc is the
bent evaluation of that tree. -/
theorem crossCup_merge {z₁ z₂ A' W B K K' A₂ : C} (π : z₂ ⊗ z₁ ⟶ 𝟙_ C) {A : C}
    (e : A ⊗ A' ⟶ 𝟙_ C) (c : K ⊗ z₂ ⟶ z₂ ⊗ K) (cup : 𝟙_ C ⟶ K ⊗ K') (u : 𝟙_ C ⟶ z₁ ⊗ A')
    (v : 𝟙_ C ⟶ z₂ ⊗ A₂) (φ : 𝟙_ C ⟶ A ⊗ W) (val : W ⟶ B) :
    (crossCup c (contractLeg π u) cup v ≫
        contractLeg (bentPairing e) φ ▷ (K ⊗ (A₂ ⊗ K'))) ≫ val ▷ _ =
      crossCup c (contractLeg π (φ ≫ (contractLeg e (turnEquiv z₁ A' u) ⊗ₘ val))) cup v := by
  rw [contractLeg_turnEquiv_comp, Category.assoc, ← comp_whiskerRight]
  dsimp only [crossCup]
  simp only [Category.assoc, ← comp_whiskerRight]

/-- The mate of the vertex of a disc, read from the leaf, is the bent vertex. -/
theorem contractLeg_turnEquiv_mate {z zl A A' : C} (e : A ⊗ A' ⟶ 𝟙_ C) (φ : zl ⟶ A')
    (j : (zlᘁ : C) ⟶ z) :
    contractLeg e (turnEquiv z A' (pivotalCoevaluation zl ≫ (j ⊗ₘ φ))) =
      mateThrough (yd := (zlᘁ : C)) e φ ≫ j := by
  rw [turnEquiv_comp_tensorHom, turnEquiv_pivotalCoevaluation]
  refine (contractLeg_comp_tensorHom e (η_ zl (zlᘁ : C)) φ j).trans ?_
  refine congrArg (· ≫ j) ?_
  dsimp only [contractLeg, mateThrough]
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc]

/-- The mate at the leaf of the vertex of a tube whose first disc has the mate `f`, turned and
carried across the new edge of colour `X`. -/
def tubeMate {z₂ B : Center C} {A₂ A₂' : C} (X : C) (e₂ : A₂ ⊗ A₂' ⟶ 𝟙_ C)
    (v : 𝟙_ C ⟶ z₂.1 ⊗ A₂') (f : z₂.1 ⟶ B.1) : A₂ ⟶ B.1 :=
  contractLeg e₂ (turnEquiv (B.1 ⊗ X) (A₂' ⊗ (Xᘁ : C))
      (crossCup (z₂.2.β X).inv f (η_ X (Xᘁ : C)) v ≫ (α_ B.1 X (A₂' ⊗ (Xᘁ : C))).inv) ≫
    (α_ A₂' (Xᘁ : C) (B.1 ⊗ X)).hom) ≫
    (Xᘁ : C) ◁ B.1 ◁ (ρ_ X).inv ≫ crossPair B (ε_ X (Xᘁ : C)) (𝟙_ C) ≫ (ρ_ B.1).hom

/-- When the mate of the first disc is a morphism of the centre, the loop is the scalar of its
colour. -/
theorem tubeMate_hom {z₂ B : Center C} {A₂ A₂' : C} (X : C) (e₂ : A₂ ⊗ A₂' ⟶ 𝟙_ C)
    (v : 𝟙_ C ⟶ z₂.1 ⊗ A₂') (h : z₂ ⟶ B) :
    tubeMate X e₂ v h.f =
      contractLeg e₂ ((pivotalCoevaluation X ≫ ε_ X (Xᘁ : C)) ≫ turnEquiv z₂.1 A₂' v) ≫ h.f := by
  rw [tubeMate, ← contractLeg_comp_whiskerLeft, ← contractLeg_comp_whiskerLeft]
  refine congrArg (contractLeg e₂) ?_
  simp only [Category.assoc]
  rw [turnEquiv_crossCup_crossPair, ← tensorHom_id, turnEquiv_comp_tensorHom, id_tensorHom]
  simp only [Category.assoc]

variable [Preadditive C] [MonoidalPreadditive C] {k : Type w} [Field k] [Linear k C]
  [MonoidalLinear k C] in
/-- The mate at the tube is linear in the mate of the first disc. -/
theorem tubeMate_linear {z₂ B : Center C} {A₂ A₂' : C} (X : C) (e₂ : A₂ ⊗ A₂' ⟶ 𝟙_ C)
    (v : 𝟙_ C ⟶ z₂.1 ⊗ A₂') (a b : k) (f g : z₂.1 ⟶ B.1) :
    tubeMate X e₂ v (a • f + b • g) = a • tubeMate X e₂ v f + b • tubeMate X e₂ v g := by
  simp only [tubeMate, crossCup, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
    Linear.comp_smul, MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight,
    turnEquiv_add, turnEquiv_smul, contractLeg_add, contractLeg_smul]

/-- **The tube read from the leaf.**  The vertex of the tube merged with the first tree, turned,
mated along the leaf and carried across the new edge, is the mate at the tube of the bent
evaluation of the first tree. -/
theorem contractLeg_tube {z₂ B : Center C} {z₁ A A' W A₂ A₂' K : C} (π : z₂.1 ⊗ z₁ ⟶ 𝟙_ C)
    (e : A ⊗ A' ⟶ 𝟙_ C) (e₂ : A₂ ⊗ A₂' ⟶ 𝟙_ C) (u : 𝟙_ C ⟶ z₁ ⊗ A') (v : 𝟙_ C ⟶ z₂.1 ⊗ A₂')
    (φ : 𝟙_ C ⟶ A ⊗ W) (val : W ⟶ B.1) :
    contractLeg e₂ (turnEquiv (W ⊗ K) (A₂' ⊗ (Kᘁ : C))
          ((crossCup (z₂.2.β K).inv (contractLeg π u) (η_ K (Kᘁ : C)) v ≫
              contractLeg (bentPairing e) φ ▷ (K ⊗ (A₂' ⊗ (Kᘁ : C)))) ≫
            (α_ W K (A₂' ⊗ (Kᘁ : C))).inv) ≫ (α_ A₂' (Kᘁ : C) (W ⊗ K)).hom) ≫
        (Kᘁ : C) ◁ (val ⊗ₘ (ρ_ K).inv) ≫ crossPair B (ε_ K (Kᘁ : C)) (𝟙_ C) ≫ (ρ_ B.1).hom =
      tubeMate K e₂ v (contractLeg π (φ ≫ (contractLeg e (turnEquiv z₁ A' u) ⊗ₘ val))) := by
  set θ := contractLeg (bentPairing e) φ
  set R := contractLeg π u
  set χ := crossCup (z₂.2.β K).inv R (η_ K (Kᘁ : C)) v ≫ θ ▷ (K ⊗ (A₂' ⊗ (Kᘁ : C))) with hχ
  set hm := contractLeg π (φ ≫ (contractLeg e (turnEquiv z₁ A' u) ⊗ₘ val))
  have hval : turnEquiv (W ⊗ K) (A₂' ⊗ (Kᘁ : C)) (χ ≫ (α_ W K (A₂' ⊗ (Kᘁ : C))).inv) ≫
      (A₂' ⊗ (Kᘁ : C)) ◁ val ▷ K =
      turnEquiv (B.1 ⊗ K) (A₂' ⊗ (Kᘁ : C))
        (crossCup (z₂.2.β K).inv hm (η_ K (Kᘁ : C)) v ≫ (α_ B.1 K _).inv) := by
    have h := crossCup_merge π e (z₂.2.β K).inv (η_ K (Kᘁ : C)) u v φ val
    rw [show hm = _ from rfl, ← h, ← id_tensorHom (A₂' ⊗ (Kᘁ : C)), ← turnEquiv_comp_tensorHom,
      tensorHom_id, hχ]
    simp only [Category.assoc, associator_inv_naturality_left, associator_inv_naturality_left_assoc,
      R, θ]
  rw [tubeMate, ← contractLeg_comp_whiskerLeft, ← contractLeg_comp_whiskerLeft]
  refine congrArg (contractLeg e₂) ?_
  have hsplit : (α_ A₂' (Kᘁ : C) (W ⊗ K)).hom ≫ A₂' ◁ ((Kᘁ : C) ◁ (val ⊗ₘ (ρ_ K).inv) ≫
      crossPair B (ε_ K (Kᘁ : C)) (𝟙_ C) ≫ (ρ_ B.1).hom) =
      (A₂' ⊗ (Kᘁ : C)) ◁ val ▷ K ≫ (α_ A₂' (Kᘁ : C) (B.1 ⊗ K)).hom ≫
        A₂' ◁ ((Kᘁ : C) ◁ B.1 ◁ (ρ_ K).inv ≫ crossPair B (ε_ K (Kᘁ : C)) (𝟙_ C) ≫
          (ρ_ B.1).hom) := by
    simp [tensorHom_def]
  simp only [Category.assoc]
  rw [hsplit, reassoc_of% hval]

end ShortProofs.TuraevViroExtended
