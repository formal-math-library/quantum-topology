/-
Contractions of graphs whose vertices are surrounded by a strand.
-/
import Canon.Lemmas.StringNet.Planar.Contraction
import Canon.Lemmas.StringNet.Planar.Ringed
import Canon.Lemmas.TensorCat.PivotalDim

/-!
# Contractions and strands around the vertices

Let a strand of one colour `A` run around every vertex of a graph and between its legs.  Contracted
along the strands of the graph, the strands around the vertices become one strand around the
contracted part, and a loop for every strand of the graph that is joined at both ends to it.

## Main results

* `StringNet.Contraction.ringWord_comp_eval`: the contraction with the strands.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous PivotalCategoryB

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- A loop of the strand may be removed. -/
theorem ringSplit_cap_smul (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) (A : C)
    {X Y : C} (Z : C) (e : X ⊗ Y ⟶ 𝟙_ C) :
    ringSplit A X (Y ⊗ Z) ≫ (((Aᘁ : C) ⊗ X) ⊗ A) ◁ ringSplit A Y Z ≫ (α_ _ _ _).inv ≫
        nestPairing (pivotalEvaluation A) e (ε_ A (Aᘁ : C)) ▷ (((Aᘁ : C) ⊗ Z) ⊗ A) ≫ (λ_ _).hom =
      scalarDim k A • ((Aᘁ : C) ◁ ((α_ _ _ _).inv ≫ e ▷ Z ≫ (λ_ _).hom)) ▷ A := by
  have h : η_ A (Aᘁ : C) ≫ pivotalEvaluation A = scalarDim k A • 𝟙 (𝟙_ C) := by
    rw [scalarDim, TensorCat.endScalar_smul_id_eq hunit, dim, IsSpherical.leftTrace_eq_rightTrace,
      rightTrace, Category.id_comp, pivotalEvaluation]
  rw [ringSplit_cap, h]
  simp only [monoidalComp, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul]
  refine congrArg (scalarDim k A • ·) ?_
  monoidal

omit [PivotalCategoryB C] [IsSpherical C] [Preadditive C] [MonoidalPreadditive C]
  [RightRigidCategory C] in
private theorem cap_naturality {X Y Z Z' : C} (e : X ⊗ Y ⟶ 𝟙_ C) (r : Z ⟶ Z') :
    X ◁ Y ◁ r ≫ (α_ _ _ _).inv ≫ e ▷ Z' ≫ (λ_ _).hom =
      ((α_ _ _ _).inv ≫ e ▷ Z ≫ (λ_ _).hom) ≫ r := by
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  simp

namespace Contraction

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {base : F → D}

/-- **Contraction of vertices surrounded by a strand.** -/
theorem ringWord_comp_eval (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) (A : C)
    {L : D → C} (e : ∀ d, L (M.flip d) ⊗ L d ⟶ 𝟙_ C)
    (ψ : ∀ f, 𝟙_ C ⟶ listObj L (walk M (base f))) {a b : List D} (s : Contraction M base a b) :
    ringWord L A a ≫ s.eval (fun d => ((Aᘁ : C) ⊗ L d) ⊗ A)
        (fun d => nestPairing (pivotalEvaluation A) (e d) (ε_ A (Aᘁ : C)))
        (fun f => ringVertex A (ψ f) ≫ ringWord L A (walk M (base f))) =
      scalarDim k A ^ s.caps • (((Aᘁ : C) ◁ s.eval L e ψ) ▷ A ≫ ringWord L A b) := by
  induction s with
  | refl a =>
    rw [eval, eval, caps, pow_zero, one_smul]
    simp
  | trans s s' ih ih' =>
    rw [eval, eval, caps, reassoc_of% ih, Linear.smul_comp, Category.assoc, ih', Linear.comp_smul,
      smul_smul, pow_add, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  | cons d s ih =>
    rw [eval, eval, caps, ringWord, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ih,
      MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, MonoidalCategory.whiskerLeft_comp,
      reassoc_of% ringSplit_comp_whiskerLeft]
    rfl
  | cap d a =>
    have h := ringSplit_cap_smul k hunit A (listObj L a) (e d)
    rw [eval, eval, caps, pow_one, ringWord, ringWord, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, Category.assoc, cap_naturality]
    refine Eq.trans ?_ ((congrArg (· ≫ ringWord L A a) h).trans (Linear.smul_comp _ _ _ _ _ _))
    simp only [Category.assoc]
  | join f d w a h =>
    have h1 : (ringVertex A (ψ f) ≫ ringWord L A (walk M (base f))) ≫
        (castIso (fun d => ((Aᘁ : C) ⊗ L d) ⊗ A) h).hom =
          (ringVertex A (ψ f ≫ (castIso L h).hom) ≫ ringSplit A (L d) (listObj L w)) ≫
            (((Aᘁ : C) ⊗ L d) ⊗ A) ◁ ringWord L A w := by
      rw [Category.assoc, Category.assoc]
      exact ringVertex_comp_ringWord_castIso L A (ψ f) h
    have h2 : ringWord L A (w ++ a) = ((Aᘁ : C) ◁ (appIso L w a).hom) ▷ A ≫
        ringSplit A (listObj L w) (listObj L a) ≫ (ringWord L A w ⊗ₘ ringWord L A a) ≫
          (appIso (fun d => ((Aᘁ : C) ⊗ L d) ⊗ A) w a).inv := by
      rw [← Category.assoc, ← Category.assoc, Iso.eq_comp_inv, Category.assoc, ringWord_append]
    rw [eval, eval, caps, pow_zero, one_smul, h1, contractLeg_comp_whiskerLeft, ringSplit_join, h2]
    have h3 := whiskerRight_comp_ringSplit A (listObj L a)
      (contractLeg (e d) (ψ f ≫ (castIso L h).hom))
    simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [← comp_whiskerRight_assoc ((Aᘁ : C) ◁ (appIso L w a).inv), ←
      MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      id_whiskerRight, Category.id_comp, reassoc_of% h3, tensorHom_def', ringWord]
    simp only [Category.assoc]
    rw [whisker_exchange_assoc]

end Contraction

end StringNet
