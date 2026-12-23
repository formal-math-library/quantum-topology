/-
The two tensor products of a braided category as monoidal functors of two variables.
-/
import Canon.DefectTQFT.RTDefect.RegionProduct
import Canon.Lemmas.BraidedDualizability.ReverseBraided
import Canon.Lemmas.RefinedNotions.RTDefect.FoldedTensor
import Canon.Published3.Category.PairFunctor
import Canon.TensorCat.Centralizer

/-!
# Factors that cross by the braiding or by its inverse

* `RefinedNotions.exists_pairFunctor_forget_iso`: through the Drinfeld centre the factors of a tensor
  product cross by the inverse of the braiding.
* `RefinedNotions.exists_foldedTensor_iso_swap`: the braiding turns this into the tensor product in the
  other order.
* `RefinedNotions.centralize_of_tensor_iso`: if they may cross either way, they centralise each other.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT.RTDefect
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

universe v u u₁ u₂

namespace RefinedNotions

section Center

variable {B : Type u} [Category.{v} B] [MonoidalCategory B]

/-- In the centre two factors cross by the half-braiding of the first. -/
theorem center_tensorμ_f (X Y X' Y' : Center B) : Center.Hom.f (tensorμ X Y X' Y') =
    (α_ X.1 Y.1 (X'.1 ⊗ Y'.1)).hom ≫ X.1 ◁ (α_ Y.1 X'.1 Y'.1).inv ≫
      X.1 ◁ (Y.2.β X'.1).hom ▷ Y'.1 ≫ X.1 ◁ (α_ X'.1 Y.1 Y'.1).hom ≫
        (α_ X.1 X'.1 (Y.1 ⊗ Y'.1)).inv := by
  simp only [tensorμ, Center.comp_f, Center.associator_hom_f, Center.associator_inv_f,
    Center.whiskerLeft_f, Center.whiskerRight_f]
  rfl

/-- A pair of morphisms from the unit of the centre. -/
theorem center_unit_f {X Y : Center B} (f : 𝟙_ (Center B) ⟶ X) (g : 𝟙_ (Center B) ⟶ Y) :
    Center.Hom.f ((λ_ (𝟙_ (Center B))).inv ≫ (f ⊗ₘ g)) = (λ_ (𝟙_ B)).inv ≫ (f.f ⊗ₘ g.f) := by
  rw [Center.comp_f, Center.leftUnitor_inv_f]
  rfl

variable (B) in
/-- Through the Drinfeld centre the factors cross by the inverse of the braiding. -/
theorem exists_pairFunctor_forget_iso [BraidedCategory B] :
    ∃ e : Published3.DrinfeldCenter.pairFunctor B ⋙ DrinfeldCenter.forget B ≅ foldedTensor B,
      NatTrans.IsMonoidal e.hom := by
  refine ⟨NatIso.ofComponents (fun p => Iso.refl _) fun f =>
    (Category.comp_id _).trans (Category.id_comp _).symm, ⟨?_, fun p q => ?_⟩⟩
  · exact (Category.comp_id _).trans <| (Category.id_comp _).trans <|
      (center_unit_f (ε (DrinfeldCenter.ofBraided B)) (ε (DrinfeldCenter.ofReverseBraided B))).trans
        ((congrArg (_ ≫ ·) (id_tensorHom_id (𝟙_ B) (𝟙_ B))).trans (Category.comp_id _))
  · refine (Category.comp_id _).trans (Eq.trans ?_ ((congrArg (· ≫ _)
      (id_tensorHom_id (p.1 ⊗ p.2) (q.1 ⊗ q.2))).trans (Category.id_comp _)).symm)
    exact (Category.id_comp _).trans <| (Center.comp_f (tensorμ _ _ _ _) (_ ⊗ₘ _)).trans <|
      (congrArg (_ ≫ ·) (id_tensorHom_id (p.1 ⊗ q.1) (p.2 ⊗ q.2))).trans <|
        (Category.comp_id _).trans (center_tensorμ_f ((DrinfeldCenter.ofBraided B).obj p.1)
          ((DrinfeldCenter.ofReverseBraided B).obj p.2) ((DrinfeldCenter.ofBraided B).obj q.1)
            ((DrinfeldCenter.ofReverseBraided B).obj q.2))

end Center

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C] {D : Type u₂} [Category.{v} D]
  [MonoidalCategory D] {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
  (F : C ⥤ B) (G : D ⥤ B) [F.Monoidal] [G.Monoidal]

/-- A braided functor carries tensor products whose factors cross by the inverse braiding to such
products. -/
theorem exists_foldedTensor_comp_iso {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
    (F : C ⥤ B) [F.Braided] :
    ∃ e : F.prod F ⋙ foldedTensor B ≅ foldedTensor C ⋙ F, NatTrans.IsMonoidal e.hom := by
  refine ⟨NatIso.ofComponents (fun p => Functor.Monoidal.μIso F p.1 p.2) fun f =>
    μ_natural F f.1 f.2, ?_, fun p q => ?_⟩
  · change ((λ_ (𝟙_ B)).inv ≫ (ε F ⊗ₘ ε F)) ≫ μ F _ _ = ε F ≫ F.map (λ_ (𝟙_ C)).inv
    rw [Category.assoc, ← Functor.LaxMonoidal.left_unitality_inv, tensorHom_def'_assoc,
      leftUnitor_inv_naturality_assoc]
  · exact (Category.assoc _ _ _).trans (@tensorμ_comp_μ_tensorHom_μ_comp_μ C _ _ (reverseBraiding C)
      B _ _ (reverseBraiding B) F (@Functor.Braided.toLaxBraided C _ _ (reverseBraiding C) B _ _
        (reverseBraiding B) F (BraidedDualizability.braidedOfReverse F)) p.1 p.2 q.1 q.2)

/-- The braiding turns the functor into the tensor product in the other order. -/
theorem exists_foldedTensor_iso_swap :
    letI := monoidalSwap B B
    ∃ e : F.prod G ⋙ foldedTensor B ≅ F.prod G ⋙ CategoryTheory.Prod.swap B B ⋙ tensor B,
      NatTrans.IsMonoidal e.hom := by
  let _ := monoidalSwap B B
  refine ⟨NatIso.ofComponents (fun p => β_ (F.obj p.1) (G.obj p.2)) fun f =>
    BraidedCategory.braiding_naturality _ _, ?_, fun p q => ?_⟩
  · change ((λ_ (𝟙_ B)).inv ≫ (ε F ⊗ₘ ε G)) ≫ (β_ (F.obj (𝟙_ C)) (G.obj (𝟙_ D))).hom =
      ((λ_ (𝟙_ B)).inv ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (ε G ⊗ₘ ε F)
    rw [Category.assoc, BraidedCategory.braiding_naturality, braiding_tensorUnit_left]
    simp [← unitors_inv_equal, ← unitors_equal]
  · change (@tensorμ B _ _ (reverseBraiding B) _ _ _ _ ≫ (μ F p.1 q.1 ⊗ₘ μ G p.2 q.2)) ≫
        (β_ _ _).hom =
      ((β_ (F.obj p.1) (G.obj p.2)).hom ⊗ₘ (β_ (F.obj q.1) (G.obj q.2)).hom) ≫
        (tensorμ _ _ _ _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (μ G p.2 q.2 ⊗ₘ μ F p.1 q.1)
    rw [Category.assoc, BraidedCategory.braiding_naturality, id_tensorHom_id, Category.comp_id,
      ← Category.assoc, tensorμ_reverse_comp_braiding, Category.assoc]

/-- The image of a pair with the unit in the first place. -/
abbrev closeFirst (Y : D) : F.obj (𝟙_ C) ⊗ G.obj Y ⟶ G.obj Y :=
  η F ▷ G.obj Y ≫ (λ_ _).hom

/-- The image of a pair with the unit in the second place. -/
abbrev closeSecond (X : C) : F.obj X ⊗ G.obj (𝟙_ D) ⟶ F.obj X :=
  F.obj X ◁ η G ≫ (ρ_ _).hom

/-- The factors of the tensor product cross by the braiding. -/
theorem μ_prod_crossed (X : C) (Y : D) :
    μ (F.prod G ⋙ tensor B) (𝟙_ C, Y) (X, 𝟙_ D) ≫
        (F.map (λ_ X).hom ⊗ₘ G.map (ρ_ Y).hom) =
      (closeFirst F G Y ⊗ₘ closeSecond F G X) ≫ (β_ (G.obj Y) (F.obj X)).hom := by
  have h₁ : μ F (𝟙_ C) X ≫ F.map (λ_ X).hom = η F ▷ F.obj X ≫ (λ_ _).hom := by
    rw [Functor.LaxMonoidal.left_unitality, Functor.Monoidal.whiskerRight_η_ε_assoc]
  have h₂ : μ G Y (𝟙_ D) ≫ G.map (ρ_ Y).hom = G.obj Y ◁ η G ≫ (ρ_ _).hom := by
    rw [Functor.LaxMonoidal.right_unitality, Functor.Monoidal.whiskerLeft_η_ε_assoc]
  change (tensorμ _ _ _ _ ≫ (μ F (𝟙_ C) X ⊗ₘ μ G Y (𝟙_ D))) ≫
    (F.map (λ_ X).hom ⊗ₘ G.map (ρ_ Y).hom) = _
  have h := tensorμ_natural (η F) (𝟙 (G.obj Y)) (𝟙 (F.obj X)) (η G)
  have h' : tensorμ (𝟙_ B) (G.obj Y) (F.obj X) (𝟙_ B) ≫ ((λ_ _).hom ⊗ₘ (ρ_ _).hom) =
      ((λ_ _).hom ⊗ₘ (ρ_ _).hom) ≫ (β_ (G.obj Y) (F.obj X)).hom := by
    simp only [tensorμ]
    monoidal
  rw [tensorHom_id, tensorHom_id, id_tensorHom, id_tensorHom] at h
  rw [Category.assoc, tensorHom_comp_tensorHom, h₁, h₂, ← tensorHom_comp_tensorHom,
    ← tensorHom_comp_tensorHom, Category.assoc, ← reassoc_of% h, h']

/-- They do not cross if they have this order. -/
theorem μ_prod_ordered (X : C) (Y : D) :
    μ (F.prod G ⋙ tensor B) (X, 𝟙_ D) (𝟙_ C, Y) ≫
        (F.map (ρ_ X).hom ⊗ₘ G.map (λ_ Y).hom) =
      (closeSecond F G X ⊗ₘ closeFirst F G Y) := by
  have h₁ : μ F X (𝟙_ C) ≫ F.map (ρ_ X).hom = F.obj X ◁ η F ≫ (ρ_ _).hom := by
    rw [Functor.LaxMonoidal.right_unitality, Functor.Monoidal.whiskerLeft_η_ε_assoc]
  have h₂ : μ G (𝟙_ D) Y ≫ G.map (λ_ Y).hom = η G ▷ G.obj Y ≫ (λ_ _).hom := by
    rw [Functor.LaxMonoidal.left_unitality, Functor.Monoidal.whiskerRight_η_ε_assoc]
  change (tensorμ _ _ _ _ ≫ (μ F X (𝟙_ C) ⊗ₘ μ G (𝟙_ D) Y)) ≫
    (F.map (ρ_ X).hom ⊗ₘ G.map (λ_ Y).hom) = _
  have h := tensorμ_natural (𝟙 (F.obj X)) (η G) (η F) (𝟙 (G.obj Y))
  have h' : tensorμ (F.obj X) (𝟙_ B) (𝟙_ B) (G.obj Y) ≫ ((ρ_ _).hom ⊗ₘ (λ_ _).hom) =
      ((ρ_ _).hom ⊗ₘ (λ_ _).hom) := by
    simp only [tensorμ, braiding_tensorUnit_left]
    monoidal
  rw [tensorHom_id, tensorHom_id, id_tensorHom, id_tensorHom] at h
  rw [Category.assoc, tensorHom_comp_tensorHom, h₁, h₂, ← tensorHom_comp_tensorHom,
    ← tensorHom_comp_tensorHom, ← reassoc_of% h, h']

/-- If factors may cross by the braiding and by its inverse, they centralise each other. -/
theorem centralize_of_tensor_iso (e : F.prod G ⋙ tensor B ≅ F.prod G ⋙ foldedTensor B)
    [NatTrans.IsMonoidal e.hom] (X : C) (Y : D) : Centralize (F.obj X) (G.obj Y) := by
  let t : F.obj X ⊗ G.obj Y ⟶ F.obj X ⊗ G.obj Y := e.hom.app (X, Y)
  let r : F.obj (𝟙_ C) ⊗ G.obj Y ≅ F.obj (𝟙_ C) ⊗ G.obj Y := e.app (𝟙_ C, Y)
  let s : F.obj X ⊗ G.obj (𝟙_ D) ≅ F.obj X ⊗ G.obj (𝟙_ D) := e.app (X, 𝟙_ D)
  have key {p q : C × D} (f : p ⊗ q ⟶ (X, Y)) :
      (μ (F.prod G ⋙ tensor B) p q ≫ (F.map f.1 ⊗ₘ G.map f.2)) ≫ t =
        (e.hom.app p ⊗ₘ e.hom.app q) ≫ μ (F.prod G ⋙ foldedTensor B) p q ≫
          (F.map f.1 ⊗ₘ G.map f.2) := by
    rw [← NatTrans.IsMonoidal.tensor_assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (e.hom.naturality f)
  have h₁ : ((closeFirst F G Y ⊗ₘ closeSecond F G X) ≫ (β_ (G.obj Y) (F.obj X)).hom) ≫ t =
      (r.hom ⊗ₘ s.hom) ≫ (closeFirst F G Y ⊗ₘ closeSecond F G X) ≫
        (β_ (F.obj X) (G.obj Y)).inv := by
    rw [← μ_prod_crossed]
    refine (key (p := (𝟙_ C, Y)) (q := (X, 𝟙_ D)) (Prod.mkHom (λ_ X).hom (ρ_ Y).hom)).trans ?_
    exact congrArg (_ ≫ ·) (@μ_prod_crossed C _ _ D _ _ B _ _ (reverseBraiding B) F G _ _ X Y)
  have h₂ : (closeSecond F G X ⊗ₘ closeFirst F G Y) ≫ t =
      (s.hom ⊗ₘ r.hom) ≫ (closeSecond F G X ⊗ₘ closeFirst F G Y) := by
    rw [← μ_prod_ordered]
    refine (key (p := (X, 𝟙_ D)) (q := (𝟙_ C, Y)) (Prod.mkHom (ρ_ X).hom (λ_ Y).hom)).trans ?_
    exact congrArg (_ ≫ ·) ((@μ_prod_ordered C _ _ D _ _ B _ _ (reverseBraiding B) F G _ _ X
      Y).trans (μ_prod_ordered F G X Y).symm)
  have h₃ : (r.hom ⊗ₘ s.hom) ≫ (closeFirst F G Y ⊗ₘ closeSecond F G X) ≫
      (β_ (G.obj Y) (F.obj X)).hom = (r.hom ⊗ₘ s.hom) ≫
        (closeFirst F G Y ⊗ₘ closeSecond F G X) ≫ (β_ (F.obj X) (G.obj Y)).inv := by
    rw [← h₁, BraidedCategory.braiding_naturality, Category.assoc, h₂,
      BraidedCategory.braiding_naturality_assoc]
  have h₄ := (cancel_epi _).1 ((cancel_epi _).1 h₃)
  rw [Centralize, h₄, Iso.hom_inv_id]

end RefinedNotions

end
