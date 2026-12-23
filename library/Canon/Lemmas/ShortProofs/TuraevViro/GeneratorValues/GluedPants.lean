/-
The values in the centre of pants glued through a tube.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.GluedAlgebra

/-!
# Pants glued along a leg

The value of a tree grafted through a tube has underlying morphism a multiple of the value of the
upper tree followed at the leg by the mate, under the evaluation of the colour of the glued
circle, of the lower value carried to the colours of the discs.  In the centre, with the leaves
carried to the colours of the discs, it is that multiple of the upper value followed by the bent
lower one.

## Main results

* `bent_pants_right`, `bent_pants_left`: **the values of glued pants.**
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet TensorCat

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  {A A' E E' z z' x P V : DrinfeldCenter C}

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The mate across the glued circle of the underlying morphisms is that in the centre under the
evaluation moved along the identifications `a` and `b` of both sides. -/
theorem comp_contractLeg_forget (a : z' ⟶ (xᘁ : DrinfeldCenter C)) (b : z ⟶ x)
    (φ : 𝟙_ (DrinfeldCenter C) ⟶ z ⊗ P) :
    (DrinfeldCenter.forget C).map a ≫
        contractLeg (C := C) ((DrinfeldCenter.forget C).map (ε_ x (xᘁ : DrinfeldCenter C)))
          ((DrinfeldCenter.forget C).map φ ≫
            (DrinfeldCenter.forget C).map b ▷ (DrinfeldCenter.forget C).obj P) =
      (DrinfeldCenter.forget C).map
        (contractLeg ((a ⊗ₘ b) ≫ ε_ x (xᘁ : DrinfeldCenter C)) φ) := by
  have h : a ≫ contractLeg (ε_ x (xᘁ : DrinfeldCenter C)) (φ ≫ b ▷ P) =
      contractLeg ((a ⊗ₘ b) ≫ ε_ x (xᘁ : DrinfeldCenter C)) φ := by
    rw [contractLeg_comp_whiskerRight, comp_contractLeg]
    refine congrArg (contractLeg · φ) ?_
    rw [tensorHom_def, Category.assoc]
  rw [← h, Functor.map_comp]
  refine congrArg (_ ≫ ·) ?_
  rw [forget_map_contractLeg, Functor.map_comp, DrinfeldCenter.forget_map_whiskerRight]
  rfl

/-- **Pants glued at the right leg.** -/
theorem bent_pants_right (j₀ : A ⟶ A') (j₁ : E ⟶ E') (a : z' ⟶ (xᘁ : DrinfeldCenter C))
    (b : z ⟶ x) (f : 𝟙_ (DrinfeldCenter C) ⟶ A ⊗ ((E ⊗ 𝟙_ _) ⊗ ((z' ⊗ 𝟙_ _) ⊗ 𝟙_ _)))
    (φ : 𝟙_ (DrinfeldCenter C) ⟶ z ⊗ P) (u : P ⟶ V) (c : k)
    (G : 𝟙_ (DrinfeldCenter C) ⟶ A ⊗ ((E ⊗ 𝟙_ _) ⊗ ((P ⊗ 𝟙_ _) ⊗ 𝟙_ _)))
    (hG : (DrinfeldCenter.forget C).map G =
      c • ((DrinfeldCenter.forget C).map f ≫ (𝟙 _ ⊗ₘ ((𝟙 _ ⊗ₘ 𝟙 (𝟙_ C)) ⊗ₘ
        ((((DrinfeldCenter.forget C).map a ≫
          contractLeg (C := C) ((DrinfeldCenter.forget C).map (ε_ x (xᘁ : DrinfeldCenter C)))
            ((DrinfeldCenter.forget C).map φ ≫
              (DrinfeldCenter.forget C).map b ▷
                (DrinfeldCenter.forget C).obj P)) ⊗ₘ 𝟙 (𝟙_ C)) ⊗ₘ 𝟙 (𝟙_ C)))))) :
    G ≫ pantsLegs j₀ j₁ u =
      c • ((f ≫ pantsLegs j₀ j₁ a) ≫
        A' ◁ (E' ◁ Pieces.bendEquiv k x V (φ ≫ (b ⊗ₘ u)))) := by
  obtain rfl : G = c • (f ≫ (𝟙 _ ⊗ₘ ((𝟙 _ ⊗ₘ 𝟙 _) ⊗ₘ ((contractLeg
      ((a ⊗ₘ b) ≫ ε_ x (xᘁ : DrinfeldCenter C)) φ ⊗ₘ 𝟙 _) ⊗ₘ 𝟙 _)))) :=
    DrinfeldCenter.hom_ext (hG.trans (congrArg (fun m => c • (_ ≫ (_ ⊗ₘ (_ ⊗ₘ ((m ⊗ₘ _) ⊗ₘ _)))))
      (comp_contractLeg_forget a b φ)))
  rw [Linear.smul_comp, Category.assoc, pantsLegs_grafted_right (k := k) rfl, Category.id_comp,
    Category.id_comp]

/-- **Pants glued at the left leg.** -/
theorem bent_pants_left (j₀ : A ⟶ A') (j₁ : E ⟶ E') (a : z' ⟶ (xᘁ : DrinfeldCenter C))
    (b : z ⟶ x) (f : 𝟙_ (DrinfeldCenter C) ⟶ A ⊗ ((z' ⊗ 𝟙_ _) ⊗ ((E ⊗ 𝟙_ _) ⊗ 𝟙_ _)))
    (φ : 𝟙_ (DrinfeldCenter C) ⟶ z ⊗ P) (u : P ⟶ V) (c : k)
    (G : 𝟙_ (DrinfeldCenter C) ⟶ A ⊗ ((P ⊗ 𝟙_ _) ⊗ ((E ⊗ 𝟙_ _) ⊗ 𝟙_ _)))
    (hG : (DrinfeldCenter.forget C).map G =
      c • ((DrinfeldCenter.forget C).map f ≫ (𝟙 _ ⊗ₘ
        ((((DrinfeldCenter.forget C).map a ≫
          contractLeg (C := C) ((DrinfeldCenter.forget C).map (ε_ x (xᘁ : DrinfeldCenter C)))
            ((DrinfeldCenter.forget C).map φ ≫
              (DrinfeldCenter.forget C).map b ▷
                (DrinfeldCenter.forget C).obj P)) ⊗ₘ 𝟙 (𝟙_ C)) ⊗ₘ
          ((𝟙 _ ⊗ₘ 𝟙 (𝟙_ C)) ⊗ₘ 𝟙 (𝟙_ C)))))) :
    G ≫ pantsLegs j₀ u j₁ =
      c • ((f ≫ pantsLegs j₀ a j₁) ≫
        A' ◁ (Pieces.bendEquiv k x V (φ ≫ (b ⊗ₘ u)) ▷ E')) := by
  obtain rfl : G = c • (f ≫ (𝟙 _ ⊗ₘ ((contractLeg
      ((a ⊗ₘ b) ≫ ε_ x (xᘁ : DrinfeldCenter C)) φ ⊗ₘ 𝟙 _) ⊗ₘ ((𝟙 _ ⊗ₘ 𝟙 _) ⊗ₘ 𝟙 _)))) :=
    DrinfeldCenter.hom_ext (hG.trans (congrArg (fun m => c • (_ ≫ (_ ⊗ₘ ((m ⊗ₘ _) ⊗ₘ _))))
      (comp_contractLeg_forget a b φ)))
  rw [Linear.smul_comp, Category.assoc, pantsLegs_grafted_left (k := k) rfl, Category.id_comp,
    Category.id_comp]

end ShortProofs.TuraevViroExtended

end
