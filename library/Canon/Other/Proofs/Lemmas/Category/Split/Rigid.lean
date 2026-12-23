import Canon.Other.Proofs.Category.Ribbon
import Canon.Other.Proofs.Lemmas.Category.Rigidity.DualPairing
import Canon.Other.Proofs.Lemmas.Category.GradedVect.Mat
import Canon.Other.Proofs.Lemmas.Category.FusionBases.Ribbon
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Duals and twists in split categories

An object decomposed into objects with duals has a dual, so a split category is rigid as soon as
the members of the family have duals, and a natural twist that respects the tensor product is a
ribbon structure as soon as it respects the duals of the members.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits

noncomputable section

namespace Canon

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] {ι : Type*} [Fintype ι] {X Y : C} {S T : ι → C}

/-- Orthonormal decompositions of two objects into paired objects pair the two objects. -/
theorem nonempty_exactPairing_of_decomposition [∀ a, ExactPairing (S a) (T a)]
    (p : ∀ a, X ⟶ S a) (q : ∀ a, S a ⟶ X) (p' : ∀ a, Y ⟶ T a) (q' : ∀ a, T a ⟶ Y)
    (hX : ∑ a, p a ≫ q a = 𝟙 X) (hY : ∑ a, p' a ≫ q' a = 𝟙 Y)
    (hne : ∀ a b, a ≠ b → q a ≫ p b = 0 ∧ q' a ≫ p' b = 0)
    (hself : ∀ a, q a ≫ p a = 𝟙 (S a) ∧ q' a ≫ p' a = 𝟙 (T a)) :
    Nonempty (ExactPairing X Y) := by
  classical
  refine ⟨{ coevaluation' := ∑ a, η_ (S a) (T a) ≫ (q a ⊗ₘ q' a)
            evaluation' := ∑ a, (p' a ⊗ₘ p a) ≫ ε_ (S a) (T a)
            coevaluation_evaluation' := ?_
            evaluation_coevaluation' := ?_ }⟩
  · have key : ∀ a b, Y ◁ (η_ (S a) (T a) ≫ (q a ⊗ₘ q' a)) ≫ (α_ Y X Y).inv ≫
        ((p' b ⊗ₘ p b) ≫ ε_ (S b) (T b)) ▷ Y =
        if a = b then (ρ_ Y).hom ≫ p' a ≫ q' a ≫ (λ_ Y).inv else 0 := by
      intro a b
      have h₁ : Y ◁ (η_ (S a) (T a) ≫ (q a ⊗ₘ q' a)) ≫ (α_ Y X Y).inv ≫
          ((p' b ⊗ₘ p b) ≫ ε_ (S b) (T b)) ▷ Y =
          Y ◁ η_ (S a) (T a) ≫ (α_ Y (S a) (T a)).inv ≫
            (((p' b ⊗ₘ (q a ≫ p b)) ≫ ε_ (S b) (T b)) ⊗ₘ q' a) := by
        rw [MonoidalCategory.whiskerLeft_comp, ← tensorHom_id ((p' b ⊗ₘ p b) ≫ _), Category.assoc,
          ← id_tensorHom Y (q a ⊗ₘ q' a), associator_inv_naturality_assoc,
          tensorHom_comp_tensorHom, ← Category.assoc (𝟙 Y ⊗ₘ q a), tensorHom_comp_tensorHom,
          Category.id_comp, Category.comp_id]
      rw [h₁]
      split_ifs with h
      · subst h
        rw [(hself a).1, tensorHom_id, tensorHom_def _ (q' a), comp_whiskerRight, Category.assoc,
          ← associator_inv_naturality_left_assoc, whisker_exchange_assoc]
        have := coevaluation_evaluation (S a) (T a)
        rw [reassoc_of% this, leftUnitor_inv_naturality, rightUnitor_naturality_assoc]
      · simp [(hne a b h).1]
    simp only [whiskerLeft_sum, sum_whiskerRight,
      Preadditive.sum_comp, Preadditive.comp_sum]
    calc _ = ∑ a, ∑ b, if a = b then (ρ_ Y).hom ≫ p' a ≫ q' a ≫ (λ_ Y).inv else 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => key a b
      _ = _ := by
          simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Preadditive.comp_sum,
            ← Category.assoc (p' _), ← Preadditive.sum_comp, hY, Category.id_comp]
  · have key : ∀ a b, (η_ (S a) (T a) ≫ (q a ⊗ₘ q' a)) ▷ X ≫ (α_ X Y X).hom ≫
        X ◁ ((p' b ⊗ₘ p b) ≫ ε_ (S b) (T b)) =
        if a = b then (λ_ X).hom ≫ p a ≫ q a ≫ (ρ_ X).inv else 0 := by
      intro a b
      have h₁ : (η_ (S a) (T a) ≫ (q a ⊗ₘ q' a)) ▷ X ≫ (α_ X Y X).hom ≫
          X ◁ ((p' b ⊗ₘ p b) ≫ ε_ (S b) (T b)) =
          η_ (S a) (T a) ▷ X ≫ (α_ (S a) (T a) X).hom ≫
            (q a ⊗ₘ (((q' a ≫ p' b) ⊗ₘ p b) ≫ ε_ (S b) (T b))) := by
        rw [comp_whiskerRight, ← id_tensorHom X ((p' b ⊗ₘ p b) ≫ _), Category.assoc,
          ← tensorHom_id (q a ⊗ₘ q' a) X, associator_naturality_assoc,
          tensorHom_comp_tensorHom, ← Category.assoc (q' a ⊗ₘ 𝟙 X), tensorHom_comp_tensorHom,
          Category.id_comp, Category.comp_id]
      rw [h₁]
      split_ifs with h
      · subst h
        rw [(hself a).2, id_tensorHom, tensorHom_def' (q a), MonoidalCategory.whiskerLeft_comp,
          Category.assoc, ← associator_naturality_right_assoc, ← whisker_exchange_assoc]
        have := evaluation_coevaluation (S a) (T a)
        rw [reassoc_of% this, rightUnitor_inv_naturality, leftUnitor_naturality_assoc]
      · simp [(hne a b h).2]
    simp only [whiskerLeft_sum, sum_whiskerRight,
      Preadditive.sum_comp, Preadditive.comp_sum]
    calc _ = ∑ a, ∑ b, if a = b then (λ_ X).hom ≫ p a ≫ q a ≫ (ρ_ X).inv else 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => key a b
      _ = _ := by
          simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Preadditive.comp_sum,
            ← Category.assoc (p _), ← Preadditive.sum_comp, hX, Category.id_comp]

section Split

variable {k : Type w} [Field k] [Linear k C] [HasFiniteBiproducts C] {L : Type} {s : L → C}

/-- A split category is right rigid when the members of the family have right duals. -/
theorem IsSplittingFamily.nonempty_rightRigidCategory (hs : IsSplittingFamily k s)
    (h : ∀ x, ∃ y, Nonempty (ExactPairing (s x) y)) : Nonempty (RightRigidCategory C) := by
  have key : ∀ X : C, ∃ Y, Nonempty (ExactPairing X Y) := fun X => by
    choose t ht using h
    have := fun x => (ht x).some
    obtain ⟨n, idx, p, q, htot, hdual⟩ := hs.exists_orthonormal_total X
    let T : Fin n → C := fun a => t (idx a)
    have : ∀ a, ExactPairing ((s ∘ idx) a) (T a) := fun a => (ht (idx a)).some
    exact ⟨⨁ T, nonempty_exactPairing_of_decomposition (S := s ∘ idx) (T := T) p q
      (biproduct.π T) (biproduct.ι T) htot biproduct.total
      (fun a b hab => ⟨(hdual a b).trans (dif_neg hab), biproduct.ι_π_ne T hab⟩)
      fun a => ⟨(hdual a a).trans (dif_pos rfl), biproduct.ι_π_self T a⟩⟩
  choose Y hY using key
  exact ⟨{ rightDual := fun X => @HasRightDual.mk _ _ _ X (Y X) (hY X).some }⟩

omit [HasFiniteBiproducts C] in
/-- A natural twist respecting the tensor product and the duals of the members of a splitting
family is a ribbon structure. -/
theorem IsSplittingFamily.exists_ribbonCategory [MonoidalLinear k C] [BraidedCategory C]
    [RightRigidCategory C] (hs : IsSplittingFamily k s) (T : ∀ X : C, X ≅ X)
    (hnat : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (T Y).hom = (T X).hom ≫ f)
    (htensor : ∀ X Y : C, (T (X ⊗ Y)).hom =
      (β_ X Y).hom ≫ (β_ Y X).hom ≫ ((T X).hom ⊗ₘ (T Y).hom))
    (hdual : ∀ x, (T ((s x)ᘁ : C)).hom = (T (s x)).homᘁ) :
    ∃ r : RibbonCategory C, ∀ X, r.twist X = T X := by
  refine ⟨{ twist := T, twist_naturality := hnat, twist_tensor := htensor,
            twist_rightDual := fun X => ?_ }, fun _ => rfl⟩
  obtain ⟨n, idx, u, v, huv⟩ := hs.exists_sum_eq_id X
  calc (T (Xᘁ : C)).hom = (𝟙 X)ᘁ ≫ (T (Xᘁ : C)).hom := by
        rw [rightAdjointMate_id, Category.id_comp]
    _ = ∑ a, rightAdjointMate (u a ≫ (T (s (idx a))).hom ≫ v a) := by
        rw [← huv, FusionBases.rightAdjointMate_sum, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [comp_rightAdjointMate, comp_rightAdjointMate, comp_rightAdjointMate, Category.assoc,
          hnat, ← hdual]
        simp
    _ = ((T X).hom)ᘁ := by
        rw [← FusionBases.rightAdjointMate_sum]
        congr 1
        conv_rhs => rw [← Category.id_comp ((T X).hom), ← huv, Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun a _ => by rw [Category.assoc, hnat]

omit [MonoidalCategory C] [MonoidalPreadditive C] [HasFiniteBiproducts C] in
/-- A linear equivalence carries a splitting family to a splitting family. -/
theorem IsSplittingFamily.map_of_isEquivalence (hs : IsSplittingFamily k s) {D : Type*}
    [Category* D] [Preadditive D] [Linear k D] (F : C ⥤ D) [F.Additive] [F.Linear k]
    [F.IsEquivalence] : IsSplittingFamily k fun x => F.obj (s x) where
  eq_zero i j hij f := by
    obtain ⟨g, rfl⟩ := F.map_surjective f
    simp [hs.eq_zero i j hij g]
  exists_smul i f := by
    obtain ⟨g, rfl⟩ := F.map_surjective f
    obtain ⟨c, rfl⟩ := hs.exists_smul i g
    exact ⟨c, by simp⟩
  id_ne_zero i h := hs.id_ne_zero i (F.map_injective (by simp [h]))
  id_mem_span Y := by
    refine id_mem_span_of_retract (F.objObjPreimageIso Y).inv (F.objObjPreimageIso Y).hom
      (Iso.inv_hom_id _) ?_
    exact id_mem_span_map F s (X := F.objPreimage Y) ⊥ (by simp)
      (by simpa using hs.id_mem_span (F.objPreimage Y))

/-- The twist of the dual is the mate of the twist as soon as this holds for one pairing. -/
theorem twist_rightDual_of_pairing {E : Type*} [Category* E] [MonoidalCategory E]
    (T : ∀ X : E, X ⟶ X) (hnat : ∀ {X Y : E} (f : X ⟶ Y), f ≫ T Y = T X ≫ f) {X Y : E}
    [HasRightDual X] (q : ExactPairing X Y)
    (h : T Y ▷ X ≫ @ExactPairing.evaluation E _ _ X Y q =
      Y ◁ T X ≫ @ExactPairing.evaluation E _ _ X Y q) :
    T (Xᘁ : E) = (T X)ᘁ := by
  refine hom_rightDual_ext (X := X) ?_
  have hev := rightDualIso_hom_comp_evaluation (inferInstance : ExactPairing X (Xᘁ : E)) q
  rw [rightAdjointMate_comp_evaluation, ← hev, ← comp_whiskerRight_assoc, ← hnat,
    comp_whiskerRight_assoc, h, whisker_exchange_assoc]

end Split

end Canon

end
