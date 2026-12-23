/-
A loop around a branch, seen from the back of the sphere.
-/
import Canon.Lemmas.Bimod.HalfBraidingShift
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.CircleVertex
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeCarry
import Canon.Lemmas.StringNet.RebaseTrans

/-!
# A loop around a branch

When two discs are glued along a circle, a strand coloured `K` runs around the vertex of one of
them and crosses its leg, which lies in the Drinfeld centre, by the inverse half-braiding.  If the
vertex is turned so that this leg is last, and the strand is then carried across it and closed,
the two crossings cancel and the loop contributes the scalar `pivotalCoevaluation K ≫ ε_ K Kᘁ`.

## Main results

* `comp_whiskerLeft_whiskerRight_scalar`: an endomorphism of the unit object next to a leg in the
  centre passes to the front of a vertex.
* `turnEquiv_crossCup_crossPair`: a loop around a branch turned to the back of the sphere is the
  scalar of its colour.
-/

universe v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An endomorphism of the unit object next to a leg in the centre passes to the front of a
vertex. -/
theorem comp_whiskerLeft_whiskerRight_scalar {A : C} (B : Center C) (s : 𝟙_ C ⟶ 𝟙_ C)
    (f : 𝟙_ C ⟶ A ⊗ B.1) :
    f ≫ A ◁ ((λ_ B.1).inv ≫ s ▷ B.1 ≫ (λ_ B.1).hom) = s ≫ f := by
  have hs : (λ_ B.1).inv ≫ s ▷ B.1 ≫ (λ_ B.1).hom = (ρ_ B.1).inv ≫ B.1 ◁ s ≫ (ρ_ B.1).hom := by
    have h := whiskerRight_halfBraiding_inv B s
    rw [B.2.β_unit_inv] at h
    calc
      _ = (λ_ B.1).inv ≫ (s ▷ B.1 ≫ (λ_ B.1).hom ≫ (ρ_ B.1).inv) ≫ (ρ_ B.1).hom := by simp
      _ = _ := by rw [h]; simp
  rw [hs]
  calc
    _ = 𝟙 _ ⊗≫ (f ▷ 𝟙_ C ≫ (A ⊗ B.1) ◁ s) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C) ◁ s ⊗≫ f ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by monoidal

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- **A loop around a branch** turned to the back of the sphere is the scalar of its colour. -/
theorem turnEquiv_crossCup_crossPair {z B : Center C} (h : z ⟶ B) {A : C} (K : C)
    (v : 𝟙_ C ⟶ z.1 ⊗ A) :
    turnEquiv (B.1 ⊗ K) (A ⊗ (Kᘁ : C))
        (crossCup (z.2.β K).inv h.f (η_ K (Kᘁ : C)) v ≫ (α_ B.1 K (A ⊗ (Kᘁ : C))).inv) ≫
      (α_ A (Kᘁ : C) (B.1 ⊗ K)).hom ≫ A ◁ ((Kᘁ : C) ◁ B.1 ◁ (ρ_ K).inv ≫
        crossPair B (ε_ K (Kᘁ : C)) (𝟙_ C) ≫ (ρ_ B.1).hom) =
      (pivotalCoevaluation K ≫ ε_ K (Kᘁ : C)) ≫ turnEquiv B.1 A (v ≫ h.f ▷ A) := by
  have hcross : (z.2.β K).inv ≫ h.f ▷ K = K ◁ h.f ≫ (B.2.β K).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, h.comm]
  have hψ : crossCup (z.2.β K).inv h.f (η_ K (Kᘁ : C)) v ≫ (α_ B.1 K (A ⊗ (Kᘁ : C))).inv =
      (η_ K (Kᘁ : C) ≫ K ◁ ((λ_ (Kᘁ : C)).inv ≫ (v ≫ h.f ▷ A) ▷ (Kᘁ : C) ≫
          (α_ B.1 A (Kᘁ : C)).hom) ≫ (α_ K B.1 (A ⊗ (Kᘁ : C))).inv) ≫
        ((B.2.β K).inv ⊗ₘ 𝟙 (A ⊗ (Kᘁ : C))) := by
    calc
      _ = η_ K (Kᘁ : C) ⊗≫ K ◁ v ▷ (Kᘁ : C) ⊗≫
          ((z.2.β K).inv ≫ h.f ▷ K) ▷ (A ⊗ (Kᘁ : C)) ⊗≫ 𝟙 _ := by
        dsimp only [crossCup]
        monoidal
      _ = _ := by
        rw [hcross, tensorHom_id]
        monoidal
  have hturn : turnEquiv K (B.1 ⊗ (A ⊗ (Kᘁ : C))) (η_ K (Kᘁ : C) ≫
      K ◁ ((λ_ (Kᘁ : C)).inv ≫ (v ≫ h.f ▷ A) ▷ (Kᘁ : C) ≫ (α_ B.1 A (Kᘁ : C)).hom)) ≫
        (α_ B.1 (A ⊗ (Kᘁ : C)) K).hom =
      (v ≫ h.f ▷ A) ≫ (𝟙 B.1 ⊗ₘ
        ((ρ_ A).inv ≫ A ◁ pivotalCoevaluation K ≫ (α_ A (Kᘁ : C) K).inv)) := by
    rw [turnEquiv_coevaluation_comp, id_tensorHom]
    generalize v ≫ h.f ▷ A = w
    calc
      _ = 𝟙 _ ⊗≫ ((𝟙_ C) ◁ pivotalCoevaluation K ≫ w ▷ ((Kᘁ : C) ⊗ K)) ⊗≫ 𝟙 _ := by
        monoidal
      _ = _ := by
        rw [whisker_exchange]
        monoidal
  have hback : (Kᘁ : C) ◁ (B.2.β K).inv ≫ (Kᘁ : C) ◁ B.1 ◁ (ρ_ K).inv ≫
      crossPair B (ε_ K (Kᘁ : C)) (𝟙_ C) ≫ (ρ_ B.1).hom =
        (α_ (Kᘁ : C) K B.1).inv ≫ ε_ K (Kᘁ : C) ▷ B.1 ≫ (λ_ B.1).hom := by
    have hε := whiskerRight_halfBraiding_inv B (ε_ K (Kᘁ : C))
    rw [halfBraiding_tensor_inv', B.2.β_unit_inv] at hε
    calc
      _ = (α_ (Kᘁ : C) K B.1).inv ≫ (((α_ (Kᘁ : C) K B.1).hom ≫
            (Kᘁ : C) ◁ (B.2.β K).inv ≫ (α_ (Kᘁ : C) B.1 K).inv ≫
            (B.2.β (Kᘁ : C)).inv ▷ K ≫ (α_ B.1 (Kᘁ : C) K).hom) ≫
          B.1 ◁ ε_ K (Kᘁ : C)) ≫ (ρ_ B.1).hom := by
        dsimp only [crossPair]
        monoidal
      _ = _ := by
        rw [← hε]
        simp
  rw [hψ, turnEquiv_comp_tensorHom, turnEquiv_tensor, ← Category.assoc (η_ K _),
    Category.assoc _ (α_ K B.1 _).inv, Iso.inv_hom_id, Category.comp_id, hturn,
    turnEquiv_comp_tensorHom]
  rw [← comp_whiskerLeft_whiskerRight_scalar B (pivotalCoevaluation K ≫ ε_ K (Kᘁ : C)),
    tensorHom_id, id_tensorHom]
  simp only [Category.assoc]
  congr 1
  calc
    _ = 𝟙 _ ⊗≫ A ◁ (pivotalCoevaluation K ▷ B.1 ⊗≫
        ((Kᘁ : C) ◁ (B.2.β K).inv ≫ (Kᘁ : C) ◁ B.1 ◁ (ρ_ K).inv ≫
          crossPair B (ε_ K (Kᘁ : C)) (𝟙_ C) ≫ (ρ_ B.1).hom)) := by monoidal
    _ = _ := by
      rw [hback]
      monoidal

end ShortProofs.TuraevViroExtended
