import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Triangle.Transport
import Canon.Published3.ModuleCategory.BimoduleFunctorAlong

/-!
# Bimodule functors along monoidal functors

The comparisons of the proofs that make a functor linear for two commuting actions, along monoidal
functors, are the structure isomorphisms of an official bimodule functor when the two categories are
bimodule categories. They carry no laws for the units: these follow from the associativity laws.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal TensorCat.BimoduleCategory

namespace Published3.Links.BimoduleMapAlong

universe v u₁ u₂ u₃ u₄ u₅ u₆

section Unit

variable {W₁ : Type u₁} [Category.{v} W₁] [MonoidalCategory W₁]
  {T₁ : Type u₂} [Category.{v} T₁] [MonoidalCategory T₁]
  {W₂ : Type u₃} [Category.{v} W₂] [MonoidalCategory W₂]
  {T₂ : Type u₄} [Category.{v} T₂] [MonoidalCategory T₂]
  {Ψ : W₁ ⥤ T₁} [Ψ.Monoidal] {Φ : W₂ ⥤ T₂} [Φ.Monoidal]
  {X : Type u₅} [Category.{v} X] [MonoidalLeftAction W₁ X] [MonoidalRightAction W₂ X]
  {M : Type u₆} [Category.{v} M] [MonoidalLeftAction T₁ M] [MonoidalRightAction T₂ M] {J : X ⥤ M}
  {χ : ∀ (x : W₁) (c : X) (w : W₂), (x ⊙ₗ c) ⊙ᵣ w ≅ x ⊙ₗ (c ⊙ᵣ w)}
  {χ' : ∀ (x : T₁) (m : M) (t : T₂), (x ⊙ₗ m) ⊙ᵣ t ≅ x ⊙ₗ (m ⊙ᵣ t)}
  (I : Canon.BimoduleMapAlong Ψ Φ J χ χ')

include I

/-- The comparison of the left actions respects the unitors. -/
theorem left_unit (c : X) : (I.left (𝟙_ W₁) c).hom ≫ J.map (λₗ c).hom =
    η Ψ ⊵ₗ J.obj c ≫ (λₗ (J.obj c)).hom := by
  have h : Ψ.obj (𝟙_ W₁) ⊴ₗ ((I.left (𝟙_ W₁) c).hom ≫ J.map (λₗ c).hom) =
      Ψ.obj (𝟙_ W₁) ⊴ₗ (η Ψ ⊵ₗ J.obj c ≫ (λₗ (J.obj c)).hom) := by
    rw [← cancel_mono (I.left (𝟙_ W₁) c).hom, ← cancel_epi (αₗ _ _ _).hom,
      ← cancel_epi (δ Ψ _ _ ⊵ₗ _), MonoidalLeftAction.actionHomRight_comp, Category.assoc,
      I.left_natural_right, ← reassoc_of% (I.left_assoc (𝟙_ W₁) (𝟙_ W₁) c), ← J.map_comp,
      ← MonoidalLeftAction.rightUnitor_actionHom, ← I.left_natural_left,
      ← Functor.OplaxMonoidal.right_unitality_hom]
    simp only [MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.whiskerLeft_actionHomLeft,
      MonoidalLeftAction.rightUnitor_actionHom, MonoidalLeftAction.actionHomRight_comp,
      Category.assoc, Iso.inv_hom_id_assoc]
  have h' := congrArg (fun f => ε Ψ ⊵ₗ _ ≫ f) h
  simp only [← MonoidalLeftAction.action_exchange, cancel_mono] at h'
  rw [← Iso.comp_inv_eq]
  simpa using h'

/-- The comparison of the right actions respects the unitors. -/
theorem right_unit (c : X) : (I.right c (𝟙_ W₂)).hom ≫ J.map (ρᵣ c).hom =
    J.obj c ⊴ᵣ η Φ ≫ (ρᵣ (J.obj c)).hom := by
  have h : ((I.right c (𝟙_ W₂)).hom ≫ J.map (ρᵣ c).hom) ⊵ᵣ Φ.obj (𝟙_ W₂) =
      (J.obj c ⊴ᵣ η Φ ≫ (ρᵣ (J.obj c)).hom) ⊵ᵣ Φ.obj (𝟙_ W₂) := by
    rw [← cancel_mono (I.right c (𝟙_ W₂)).hom, ← cancel_epi (αᵣ _ _ _).hom,
      ← cancel_epi (_ ⊴ᵣ δ Φ _ _), MonoidalRightAction.comp_actionHomLeft, Category.assoc,
      I.right_natural_left, ← reassoc_of% (I.right_assoc c (𝟙_ W₂) (𝟙_ W₂)), ← J.map_comp,
      ← MonoidalRightAction.actionHom_leftUnitor, ← I.right_natural_right,
      ← Functor.OplaxMonoidal.left_unitality_hom]
    simp only [MonoidalRightAction.comp_actionHomLeft, MonoidalRightAction.actionHomRight_comp,
      MonoidalRightAction.actionHomRight_whiskerRight, MonoidalRightAction.actionHom_leftUnitor,
      Category.assoc, Iso.inv_hom_id_assoc]
  have h' := congrArg (fun f => _ ⊴ᵣ ε Φ ≫ f) h
  simp only [MonoidalRightAction.action_exchange, cancel_mono] at h'
  rw [← Iso.comp_inv_eq]
  simpa using h'

end Unit

variable {C D M : Type u₁} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [TensorCat.BimoduleCategory C D M] {C' D' N : Type u₂} [Category.{v} C'] [MonoidalCategory C']
  [Category.{v} D'] [MonoidalCategory D'] [Category.{v} N] [MonoidalLeftAction C' N]
  [MonoidalRightAction D' N] [TensorCat.BimoduleCategory C' D' N]
  {Φ : C ⥤ C'} [Φ.Monoidal] {Ψ : D ⥤ D'} [Ψ.Monoidal]

/-- The comparisons of the proofs make a functor between bimodule categories an official bimodule
functor. -/
@[simps]
def toOfficial {F : M ⥤ N} (I : Canon.BimoduleMapAlong Φ Ψ F middleAssocIso middleAssocIso) :
    BimoduleFunctorAlong Φ Ψ M N where
  functor := F
  leftIso c m := (I.left c m).symm
  rightIso m d := (I.right m d).symm
  left_naturality {c c' m m'} f g := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp,
      MonoidalLeftAction.actionHom_def, MonoidalLeftAction.actionHom_def, F.map_comp,
      Category.assoc, I.left_natural_right, reassoc_of% (I.left_natural_left f m)]
  right_naturality {m m' d d'} g h := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp,
      MonoidalRightAction.actionHom_def, MonoidalRightAction.actionHom_def, F.map_comp,
      Category.assoc, I.right_natural_right, reassoc_of% (I.right_natural_left g d)]
  left_assoc c c' m := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp,
      reassoc_of% (I.left_assoc c c' m)]
    simp
  right_assoc m d d' := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp,
      reassoc_of% (I.right_assoc m d d')]
    simp
  left_unit m := by
    rw [Iso.symm_hom, Iso.inv_comp_eq, left_unit I]
  right_unit m := by
    rw [Iso.symm_hom, Iso.inv_comp_eq, right_unit I]
  middle c m d := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp,
      ← cancel_epi ((I.left c m).hom ⊵ᵣ Ψ.obj d), reassoc_of% (I.left_right c m d)]
    simp

/-- The structure isomorphisms of an official bimodule functor are comparisons as in the proofs. -/
@[simps]
def ofOfficial (F : BimoduleFunctorAlong Φ Ψ M N) :
    Canon.BimoduleMapAlong Φ Ψ F.functor middleAssocIso middleAssocIso where
  left c m := (F.leftIso c m).symm
  right m d := (F.rightIso m d).symm
  left_natural_left f m := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← F.leftIso_naturality_left_assoc,
      Iso.hom_inv_id, Category.comp_id]
  left_natural_right c _ _ g := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← F.leftIso_naturality_right_assoc,
      Iso.hom_inv_id, Category.comp_id]
  right_natural_right m _ _ h := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← F.rightIso_naturality_right_assoc,
      Iso.hom_inv_id, Category.comp_id]
  right_natural_left g d := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← F.rightIso_naturality_left_assoc,
      Iso.hom_inv_id, Category.comp_id]
  left_assoc c c' m := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, ← reassoc_of% F.left_assoc]
    simp
  right_assoc m d d' := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, ← reassoc_of% F.right_assoc]
    simp
  left_right c m d := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.symm_hom, Iso.symm_hom,
      ← cancel_epi ((F.leftIso c m).hom ⊵ᵣ Ψ.obj d), ← cancel_epi (F.rightIso (c ⊙ₗ m) d).hom,
      ← reassoc_of% F.middle]
    simp

/-- **Bimodule functors along monoidal functors.** The functors between two bimodule categories with
the comparisons of the proofs are the official bimodule functors. -/
def equiv : (Σ F : M ⥤ N, Canon.BimoduleMapAlong Φ Ψ F middleAssocIso middleAssocIso) ≃
    BimoduleFunctorAlong Φ Ψ M N where
  toFun I := toOfficial I.2
  invFun F := ⟨F.functor, ofOfficial F⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Published3.Links.BimoduleMapAlong
