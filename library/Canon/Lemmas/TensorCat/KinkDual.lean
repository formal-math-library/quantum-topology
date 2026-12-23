import Canon.Lemmas.Pivotal.Linear
import Canon.Lemmas.TensorCat.PivotalDim

/-!
# Kinks and duals

In a spherical category let `e : X ⊗ Xᘁ ≅ Y ⊗ X` and `d : Y ⊗ Y ⟶ Xᘁ ⊗ Y` be related as a
crossed braiding and the crossed self-braiding of `Y ≅ Xᘁ` are by the hexagon identity and
naturality. When `Xᘁ` has scalar endomorphisms and non-zero dimension, the kink of `d` carries
the evaluation of `X` to `e⁻¹` followed by the other evaluation
(`CategoryTheory.PivotalCategoryB.kink_whiskerRight_evaluation`): the twist is self-dual.
-/

universe w v u

noncomputable section

namespace CategoryTheory.PivotalCategoryB

open MonoidalCategory Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

attribute [local instance] leftDualPairing

/-- The kink of `d` carries the evaluation of `X` to `e⁻¹` followed by the other evaluation. -/
theorem kink_whiskerRight_evaluation {k : Type w} [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] {X Y : C}
    (e : X ⊗ (Xᘁ : C) ≅ Y ⊗ X) (d : Y ⊗ Y ⟶ (Xᘁ : C) ⊗ Y)
    (H : d ▷ X ≫ (α_ (Xᘁ : C) Y X).hom ≫
        (Xᘁ : C) ◁ (e.inv ≫ ε_ (Xᘁ : C) X) ≫ (ρ_ (Xᘁ : C)).hom =
      (α_ Y Y X).hom ≫ Y ◁ e.inv ≫ (α_ Y X (Xᘁ : C)).inv ≫
        (e.inv ≫ ε_ (Xᘁ : C) X) ▷ (Xᘁ : C) ≫ (λ_ (Xᘁ : C)).hom)
    (hend : ∀ f : (Xᘁ : C) ⟶ (Xᘁ : C), ∃ c : k, f = c • 𝟙 _)
    (hschur : ∀ f : Y ⟶ (Xᘁ : C), f ≠ 0 → IsIso f)
    (hdim : PivotalCategoryB.leftTrace (𝟙 (Xᘁ : C)) ≠ 0) :
    Pivotal.rightPartialTrace Y (Yᘁ : C) d ▷ X ≫ ε_ X (Xᘁ : C) =
      e.inv ≫ ε_ (Xᘁ : C) X := by
  set E : Y ⊗ X ⟶ 𝟙_ C := e.inv ≫ ε_ (Xᘁ : C) X with hE
  let L : Y ⟶ (Xᘁ : C) := (ρ_ Y).inv ≫ Y ◁ η_ X (Xᘁ : C) ≫ (α_ Y X (Xᘁ : C)).inv ≫
    E ▷ (Xᘁ : C) ≫ (λ_ (Xᘁ : C)).hom
  have hL : L ▷ X ≫ ε_ X (Xᘁ : C) = E := by
    dsimp only [L]
    calc _ = 𝟙 _ ⊗≫ Y ◁ η_ X (Xᘁ : C) ▷ X ⊗≫
          (E ▷ ((Xᘁ : C) ⊗ X) ≫ 𝟙_ C ◁ ε_ X (Xᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ Y ◁ (η_ X (Xᘁ : C) ▷ X ⊗≫ X ◁ ε_ X (Xᘁ : C)) ⊗≫ E ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  have hP0 : 𝟙 (Xᘁ : C) ≠ 0 := fun h0 => hdim (by
    rw [leftTrace_eq, h0]
    simp [Pivotal.leftTrace])
  have hL0 : L ≠ 0 := by
    intro h0
    rw [h0, MonoidalPreadditive.zero_whiskerRight, zero_comp] at hL
    have hε : ε_ (Xᘁ : C) X = 0 := by
      rw [← e.hom_inv_id_assoc (ε_ (Xᘁ : C) X), ← hE, ← hL, comp_zero]
    have z := ExactPairing.evaluation_coevaluation (Xᘁ : C) X
    rw [hε, MonoidalPreadditive.whiskerLeft_zero, comp_zero, comp_zero] at z
    refine hP0 ?_
    calc 𝟙 (Xᘁ : C) = (λ_ _).inv ≫ ((λ_ (Xᘁ : C)).hom ≫ (ρ_ (Xᘁ : C)).inv) ≫ (ρ_ _).hom := by simp
      _ = 0 := by rw [← z]; simp
  have := hschur L hL0
  let N : (Xᘁ : C) ⊗ Y ⟶ (Xᘁ : C) ⊗ (Xᘁ : C) :=
    𝟙 _ ⊗≫ (Xᘁ : C) ◁ Y ◁ η_ X (Xᘁ : C) ⊗≫ (Xᘁ : C) ◁ e.inv ▷ (Xᘁ : C) ⊗≫
      ε_ X (Xᘁ : C) ▷ ((Xᘁ : C) ⊗ (Xᘁ : C)) ⊗≫ 𝟙 _
  have hd : d ≫ (Xᘁ : C) ◁ L = L ▷ Y ≫ N := by
    dsimp only [L, N]
    calc _ = 𝟙 _ ⊗≫ (d ▷ 𝟙_ C ≫ ((Xᘁ : C) ⊗ Y) ◁ η_ X (Xᘁ : C)) ⊗≫
          (Xᘁ : C) ◁ E ▷ (Xᘁ : C) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (Y ⊗ Y) ◁ η_ X (Xᘁ : C) ⊗≫ (d ▷ X ≫ (α_ (Xᘁ : C) Y X).hom ≫
          (Xᘁ : C) ◁ E ≫ (ρ_ (Xᘁ : C)).hom) ▷ (Xᘁ : C) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ Y ◁ Y ◁ η_ X (Xᘁ : C) ⊗≫ Y ◁ e.inv ▷ (Xᘁ : C) ⊗≫
          E ▷ ((Xᘁ : C) ⊗ (Xᘁ : C)) ⊗≫ 𝟙 _ := by rw [H]; monoidal
      _ = 𝟙 _ ⊗≫ Y ◁ Y ◁ η_ X (Xᘁ : C) ⊗≫
          (Y ◁ (e.inv ▷ (Xᘁ : C)) ≫ L ▷ ((X ⊗ (Xᘁ : C)) ⊗ (Xᘁ : C))) ⊗≫
            ε_ X (Xᘁ : C) ▷ ((Xᘁ : C) ⊗ (Xᘁ : C)) ⊗≫ 𝟙 _ := by
        rw [← hL]; monoidal
      _ = 𝟙 _ ⊗≫ (Y ◁ (Y ◁ η_ X (Xᘁ : C)) ≫ L ▷ (Y ⊗ (X ⊗ (Xᘁ : C)))) ⊗≫
          (Xᘁ : C) ◁ e.inv ▷ (Xᘁ : C) ⊗≫
            ε_ X (Xᘁ : C) ▷ ((Xᘁ : C) ⊗ (Xᘁ : C)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  have hd' : d = L ▷ Y ≫ N ≫ (Xᘁ : C) ◁ inv L := by
    rw [← reassoc_of% hd, ← MonoidalCategory.whiskerLeft_comp, IsIso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  let D : (Xᘁ : C) ⊗ (Xᘁ : C) ⟶ (Xᘁ : C) ⊗ (Xᘁ : C) := (Xᘁ : C) ◁ inv L ≫ N
  have hright : Pivotal.rightPartialTrace Y (Yᘁ : C) d =
      L ≫ Pivotal.rightPartialTrace (Xᘁ : C) ((Xᘁ : C)ᘁ : C) D := by
    rw [hd', Pivotal.rightPartialTrace_comp_left,
      Pivotal.rightPartialTrace_cyclic _ _ _ _ (inv L) (matesAgree (inv L))]
  have hN : Pivotal.leftPartialTrace (Xᘁ : C) X N = L := by
    dsimp only [Pivotal.leftPartialTrace, N, L]
    calc _ = 𝟙 _ ⊗≫ (η_ X (Xᘁ : C) ▷ (Y ⊗ 𝟙_ C) ≫
          (X ⊗ (Xᘁ : C)) ◁ (Y ◁ η_ X (Xᘁ : C))) ⊗≫ X ◁ (Xᘁ : C) ◁ e.inv ▷ (Xᘁ : C) ⊗≫
          X ◁ ε_ X (Xᘁ : C) ▷ ((Xᘁ : C) ⊗ (Xᘁ : C)) ⊗≫
            ε_ (Xᘁ : C) X ▷ (Xᘁ : C) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ Y ◁ η_ X (Xᘁ : C) ⊗≫ (η_ X (Xᘁ : C) ▷ ((Y ⊗ X) ⊗ (Xᘁ : C)) ≫
          (X ⊗ (Xᘁ : C)) ◁ (e.inv ▷ (Xᘁ : C))) ⊗≫
          X ◁ ε_ X (Xᘁ : C) ▷ ((Xᘁ : C) ⊗ (Xᘁ : C)) ⊗≫
            ε_ (Xᘁ : C) X ▷ (Xᘁ : C) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ Y ◁ η_ X (Xᘁ : C) ⊗≫ e.inv ▷ (Xᘁ : C) ⊗≫
          (η_ X (Xᘁ : C) ▷ X ⊗≫ X ◁ ε_ X (Xᘁ : C)) ▷ ((Xᘁ : C) ⊗ (Xᘁ : C)) ⊗≫
            ε_ (Xᘁ : C) X ▷ (Xᘁ : C) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.evaluation_coevaluation'', hE]; monoidal
  have hleft : Pivotal.leftPartialTrace (Xᘁ : C) ((Xᘁ : C)ᘁ : C) D = 𝟙 _ := by
    rw [← Pivotal.leftPartialTrace_eq_of_matesAgree (Xᘁ : C) X ((Xᘁ : C)ᘁ : C)
        (matesAgree_id_rightDual X) D, Pivotal.leftPartialTrace_comp_left, hN,
      IsIso.inv_hom_id]
  obtain ⟨c, hc⟩ := hend (Pivotal.rightPartialTrace (Xᘁ : C) ((Xᘁ : C)ᘁ : C) D)
  have hc1 : c = 1 := by
    have ht := IsSpherical.leftTrace_eq_rightTrace D
    rw [leftTrace_tensor, rightTrace_tensor, hleft, hc] at ht
    have hs : PivotalCategoryB.rightTrace (c • 𝟙 (Xᘁ : C)) =
        c • PivotalCategoryB.rightTrace (𝟙 (Xᘁ : C)) := by
      rw [rightTrace_eq, rightTrace_eq, Pivotal.rightTrace_smul]
    rw [hs, ← IsSpherical.leftTrace_eq_rightTrace] at ht
    exact (smul_left_injective k hdim (a₁ := c) (a₂ := 1) (by simpa using ht.symm))
  rw [hright, hc, hc1, one_smul, Category.comp_id, hL]

end CategoryTheory.PivotalCategoryB
