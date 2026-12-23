import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Mate
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.Coherence
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorFunctor

/-!
# Reflecting compatibility through a tensor product

Let `c : 1 ⟶ w ⊗ z` and `k : y ⊗ w ⟶ v` be such that inserting `c` and then applying `k` is
invertible up to invertible 2-cells. A 2-morphism into `y` of a presented bicategory commutes with
given squares as soon as its product with `w`, followed by `k`, does.
-/

universe w₀ v₀ u u'

namespace Canon.SymmetricMonoidalPresentation.Free.Components

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData
  SymmetricMonoidalComputad

variable {P : SymmetricMonoidalPresentation.{u}}

/-- The 1-morphism inserting `c` behind `x`. -/
abbrev insertion {w z : P.Free} (c : unit ⟶ tensorObj w z) (x : P.Free) :
    x ⟶ tensorObj (tensorObj x w) z :=
  (SymmetricMonoidalBicategoryData.rightUnitor x).hom ≫ tensorHom (𝟙 x) c ≫
    (SymmetricMonoidalBicategoryData.associator x w z).inv

/-- The square inserting `c` behind a 1-morphism `f`. -/
abbrev insertSquare {x y w z : P.Free} (c : unit ⟶ tensorObj w z) (f : x ⟶ y) :
    BicatSquare (insertion c x) (insertion c y) f (tensorHom (tensorHom f (𝟙 w)) (𝟙 z)) :=
  BicatSquare.paste (rightUnitorNat f) (BicatSquare.paste
    (BicatSquare.changeSides (Iso.refl _) (tensorIso (Iso.refl f) (tensorId w z).symm)
      (BicatSquare.tensor (BicatSquare.id f) (BicatSquare.idSides c)))
    (associatorInvNat f (𝟙 w) (𝟙 z)))

/-- Inserting `c` is natural. -/
theorem isNatural_insertSquare {x y w z : P.Free} (c : unit ⟶ tensorObj w z) {f g : x ⟶ y}
    (η : f ⟶ g) :
    BicatSquare.IsNatural (insertSquare c f) (insertSquare c g) η
      (tensorHom₂ (tensorHom₂ η (𝟙 (𝟙 w))) (𝟙 (𝟙 z))) := by
  have h₁ : BicatSquare.IsNatural (rightUnitorNat f) (rightUnitorNat g) η
      (tensorHom₂ η (𝟙 (𝟙 unit))) :=
    SymmetricMonoidalBicategory.isTransformation.rightUnitorNat_natural η
  have h₂ : BicatSquare.IsNatural
      (BicatSquare.changeSides (Iso.refl _) (tensorIso (Iso.refl f) (tensorId w z).symm)
        (BicatSquare.tensor (BicatSquare.id f) (BicatSquare.idSides c)))
      (BicatSquare.changeSides (Iso.refl _) (tensorIso (Iso.refl g) (tensorId w z).symm)
        (BicatSquare.tensor (BicatSquare.id g) (BicatSquare.idSides c)))
      (tensorHom₂ η (𝟙 (𝟙 unit))) (tensorHom₂ η (tensorHom₂ (𝟙 (𝟙 w)) (𝟙 (𝟙 z)))) := by
    refine ((BicatSquare.isNatural_id η).tensor
      (BicatSquare.isNatural_refl (BicatSquare.idSides c))).changeSides (by simp) ?_
    change tensorHom₂ (𝟙 f) (tensorId w z).inv ≫ tensorHom₂ η (tensorHom₂ (𝟙 (𝟙 w)) (𝟙 (𝟙 z))) =
      tensorHom₂ η (𝟙 (𝟙 (tensorObj w z))) ≫ tensorHom₂ (𝟙 g) (tensorId w z).inv
    rw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp, HomFunctor.tensorHom₂_id]
    simp
  have h₃ : BicatSquare.IsNatural (associatorInvNat f (𝟙 w) (𝟙 z))
      (associatorInvNat g (𝟙 w) (𝟙 z)) (tensorHom₂ η (tensorHom₂ (𝟙 (𝟙 w)) (𝟙 (𝟙 z))))
      (tensorHom₂ (tensorHom₂ η (𝟙 (𝟙 w))) (𝟙 (𝟙 z))) :=
    BicatSquare.mate_natural _ _ _ _
      (SymmetricMonoidalBicategory.isTransformation.associatorNat_natural η (𝟙 (𝟙 w)) (𝟙 (𝟙 z)))
  exact h₁.paste (h₂.paste h₃)

variable {C : Type u'} [Bicategory.{w₀, v₀} C] [SymmetricMonoidalBicategory C]
  {H K : SymmetricMonoidalHomomorphism P.Free C}
  {D : Components H.toSymmetricMonoidalHomomorphismData K.toSymmetricMonoidalHomomorphismData}
  {σ : ∀ {x y : Word P.Obj} (f : P.Hom x y), D.SquareAt (ofHom f)}

namespace IsSquareCompatible

set_option synthInstance.maxHeartbeats 400000 in
-- Compatibility of the pasting is found by instance search.
set_option synthInstance.maxSize 4000 in
/-- A 2-morphism is compatible when its product with `w`, followed by `k`, is. -/
theorem of_tensor_whiskerRight {x y w z v : P.Free} {f g : x ⟶ y} {η : f ⟶ g}
    (c : unit ⟶ tensorObj w z) (k : tensorObj y w ⟶ v) {k₀ : tensorObj v z ⟶ y}
    (i : WeakInverse (insertion c y ≫ tensorHom k (𝟙 z)) k₀)
    (h : D.IsSquareCompatible σ (tensorHom₂ η (𝟙 (𝟙 w)) ▷ k)) :
    D.IsSquareCompatible σ η := by
  have e := tensor.map₂_whisker_right (f := (tensorHom f (𝟙 w)) ×ₘ (𝟙 z))
    (g := (tensorHom g (𝟙 w)) ×ₘ (𝟙 z)) (tensorHom₂ η (𝟙 (𝟙 w)), 𝟙 (𝟙 z)) (k ×ₘ 𝟙 z)
  change tensorHom₂ (tensorHom₂ η (𝟙 (𝟙 w)) ▷ k) (𝟙 (𝟙 z) ▷ 𝟙 z) = _ at e
  have : D.IsSquareCompatible σ (tensorHom₂ (tensorHom₂ η (𝟙 (𝟙 w)) ▷ k) (𝟙 (𝟙 z) ▷ 𝟙 z)) :=
    inferInstance
  have h₁ := (congrArg (D.IsSquareCompatible σ) e).mp this
  change D.IsSquareCompatible σ
    ((tensor.mapComp ((tensorHom f (𝟙 w)) ×ₘ (𝟙 z)) (k ×ₘ 𝟙 z)).hom ≫
      tensorHom₂ (tensorHom₂ η (𝟙 (𝟙 w))) (𝟙 (𝟙 z)) ▷ tensorHom k (𝟙 z) ≫
        (tensor.mapComp ((tensorHom g (𝟙 w)) ×ₘ (𝟙 z)) (k ×ₘ 𝟙 z)).inv) at h₁
  rw [comp_left_iff, comp_right_iff] at h₁
  have hn : η ▷ (insertion c y) ≫
      (insertSquare c g).hom = (insertSquare c f).hom ≫
        (insertion c x) ◁
          tensorHom₂ (tensorHom₂ η (𝟙 (𝟙 w))) (𝟙 (𝟙 z)) := isNatural_insertSquare c η
  refine IsSquareCompatible.of_whiskerRight i ?_
  rw [whiskerRight_comp, comp_left_iff, comp_right_iff]
  rw [← Iso.eq_comp_inv] at hn
  rw [hn]
  simp only [comp_whiskerRight, whisker_assoc]
  have := h₁
  infer_instance

end IsSquareCompatible

end Canon.SymmetricMonoidalPresentation.Free.Components
