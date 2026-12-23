import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.MainEquivalence.TensorLinear.LinearFunctors
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Linear functors from monoidal actions

A braided category acts on a category through a monoidal functor to its endofunctors.  A functor to
a symmetric monoidal category that carries the action to tensor products, compatibly with morphisms
and products, is linear: it is also compatible with the units and hence with duals.

See more: Lurie, *Higher algebra*, Sections 4.2.1 and 4.6.1.

## Main results

* `SatakeTheory.MainEquivalence.adjunctionOfExactPairing`: dual objects act by adjoint functors.
* `SatakeTheory.MainEquivalence.isLinearOver_of_monoidal`: the functor is linear.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

attribute [local instance] endofunctorMonoidalCategory

namespace SatakeTheory.MainEquivalence

variable {ℛ 𝒞 𝒮 : Type*} [Category* ℛ] [MonoidalCategory ℛ] [Category* 𝒞] [Category* 𝒮]
  [MonoidalCategory 𝒮]

/-- Dual endofunctors are adjoint. -/
def adjunctionOfExactPairing (F G : 𝒞 ⥤ 𝒞) [ExactPairing F G] : F ⊣ G where
  unit := η_ F G
  counit := ε_ F G
  left_triangle_components X := (congrArg (_ ≫ ·) (Category.id_comp _).symm).trans
    ((congr_app (ExactPairing.evaluation_coevaluation F G) X).trans (Category.id_comp _))
  right_triangle_components X := (congrArg (_ ≫ ·) (Category.id_comp _).symm).trans
    ((congr_app (ExactPairing.coevaluation_evaluation F G) X).trans (Category.id_comp _))

variable [BraidedCategory ℛ] [SymmetricCategory 𝒮] {A : ℛ ⥤ 𝒞 ⥤ 𝒞} [A.Monoidal] {T : ℛ ⥤ 𝒮}
  [T.Braided] {S : 𝒞 ⥤ 𝒮} {w : ∀ V, A.obj V ⋙ S ≅ S ⋙ tensorLeft (T.obj V)}
  (hmap : ∀ {V V' : ℛ} (f : V ⟶ V') (F : 𝒞), S.map ((A.map f).app F) ≫ (w V').hom.app F =
    (w V).hom.app F ≫ T.map f ▷ S.obj F)
  (hμ : ∀ (V V' : ℛ) (F : 𝒞), S.map ((μ A V V').app F) ≫ (w (V ⊗ V')).hom.app F =
    (w V').hom.app _ ≫ T.obj V' ◁ (w V).hom.app F ≫ (α_ _ _ _).inv ≫
      ((β_ _ _).hom ≫ μ T V V') ▷ S.obj F)

include hmap hμ

/-- Functors that carry actions to tensor products are compatible with the units. -/
theorem map_ε_app_comp (F : 𝒞) : S.map ((ε A).app F) ≫ (w (𝟙_ ℛ)).hom.app F =
    (λ_ _).inv ≫ ε T ▷ S.obj F := by
  let u := S.map ((ε A).app F) ≫ (w (𝟙_ ℛ)).hom.app F
  let v := (λ_ (S.obj F)).inv ≫ ε T ▷ S.obj F
  let t := (α_ (T.obj (𝟙_ ℛ)) _ (S.obj F)).inv ≫
    ((β_ _ _).hom ≫ μ T (𝟙_ ℛ) (𝟙_ ℛ) ≫ T.map (λ_ (𝟙_ ℛ)).hom) ▷ S.obj F
  have hw {F F' : 𝒞} (f : F ⟶ F') : S.map ((A.obj (𝟙_ ℛ)).map f) ≫ (w (𝟙_ ℛ)).hom.app F' =
      (w (𝟙_ ℛ)).hom.app F ≫ T.obj (𝟙_ ℛ) ◁ S.map f := (w (𝟙_ ℛ)).hom.naturality f
  have hu : T.obj (𝟙_ ℛ) ◁ u ≫ t = 𝟙 _ := by
    have h : 𝟙 _ = (A.obj (𝟙_ ℛ)).map ((ε A).app F) ≫ (μ A (𝟙_ ℛ) (𝟙_ ℛ)).app F ≫
        (A.map (λ_ (𝟙_ ℛ)).hom).app F := congr_app (Functor.LaxMonoidal.left_unitality A (𝟙_ ℛ)) F
    have h' := congrArg (fun f => S.map f ≫ (w (𝟙_ ℛ)).hom.app F) h
    simp only [S.map_comp, Category.assoc, hmap, reassoc_of% hμ, reassoc_of% hw] at h'
    refine (cancel_epi ((w (𝟙_ ℛ)).hom.app F)).1 (Eq.trans ?_ (h'.symm.trans
      ((congrArg (· ≫ _) (S.map_id _)).trans ((Category.id_comp _).trans
        (Category.comp_id _).symm))))
    simp only [u, t, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rfl
  have hv : T.obj (𝟙_ ℛ) ◁ v ≫ t = 𝟙 _ := by
    have h : T.obj (𝟙_ ℛ) ◁ ε T ≫ (β_ _ _).hom ≫ μ T (𝟙_ ℛ) (𝟙_ ℛ) ≫ T.map (λ_ (𝟙_ ℛ)).hom =
        (ρ_ _).hom := by
      rw [BraidedCategory.braiding_naturality_right_assoc, ← Functor.LaxMonoidal.left_unitality,
        braiding_leftUnitor]
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight, h, triangle_assoc_comp_right, ← MonoidalCategory.whiskerLeft_comp,
      Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id]
  have : IsIso t := inferInstance
  have h : T.obj (𝟙_ ℛ) ◁ u = T.obj (𝟙_ ℛ) ◁ v := (cancel_mono t).1 (hu.trans hv.symm)
  refine (whiskerLeft_iff _ _).1 ((cancel_mono (ε T ▷ _)).1 ?_)
  rw [whisker_exchange, whisker_exchange, h]

/-- **Functors that carry actions to tensor products are linear.** -/
theorem isLinearOver_of_monoidal : IsLinearOver T S w where
  exists_map f := ⟨A.map f, hmap f⟩
  exists_product V V' := by
    refine ⟨μ A V' V ≫ A.map (β_ V' V).hom, fun F => ?_⟩
    have h : (β_ (T.obj V) (T.obj V')).hom ≫ μ T V' V ≫ T.map (β_ V' V).hom = μ T V V' := by
      rw [Functor.LaxBraided.braided, SymmetricCategory.symmetry_assoc]
    change S.map (_ ≫ (A.map _).app F) ≫ _ = _
    rw [S.map_comp, Category.assoc, hmap, reassoc_of% hμ, ← comp_whiskerRight, Category.assoc, h]
  exists_adjunction V V' _ := by
    let _ : ExactPairing V V' := BraidedCategory.exactPairing_swap V' V
    let _ : ExactPairing (A.obj V) (A.obj V') := Functor.Monoidal.mapExactPairing A V V'
    refine ⟨adjunctionOfExactPairing _ _, fun F => ?_⟩
    have h₁ : (w V').hom.app ((A.obj V).obj F) ≫ T.obj V' ◁ (w V).hom.app F =
        S.map ((μ A V V').app F) ≫ (w (V ⊗ V')).hom.app F ≫ (δ T V V' ≫ (β_ _ _).inv) ▷ _ ≫
          (α_ _ _ _).hom := by
      rw [reassoc_of% hμ]
      simp
    have h₂ : (η_ (A.obj V) (A.obj V')).app F ≫ (μ A V V').app F =
        (ε A).app F ≫ (A.map (η_ V' V ≫ (β_ V V').inv)).app F := by
      have h : (ε A ≫ A.map (η_ V' V ≫ (β_ V V').inv) ≫ δ A V V') ≫ μ A V V' =
        ε A ≫ A.map (η_ V' V ≫ (β_ V V').inv) := by simp
      exact congr_app h F
    have h₃ : T.map (β_ V V').inv ≫ δ T V V' ≫ (β_ (T.obj V') (T.obj V)).inv = δ T V' V := by
      rw [← SymmetricCategory.braiding_swap_eq_inv_braiding, ← cancel_epi (T.map (β_ V V').hom),
        Iso.map_hom_inv_id_assoc, T.map_braiding]
      simp
    change S.map ((η_ (A.obj V) (A.obj V')).app F) ≫ _ = _
    rw [h₁, ← S.map_comp_assoc, h₂, S.map_comp_assoc, reassoc_of% hmap,
      reassoc_of% map_ε_app_comp hmap hμ, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
      Category.assoc, T.map_comp_assoc, h₃]

end SatakeTheory.MainEquivalence
