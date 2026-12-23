/-
The full centre of a module category is the value at the identity of the right adjoint of the
central action.
-/
import Canon.Lemmas.TensorCat.FullCentre.CentralAction
import Canon.Lemmas.TensorCat.FullCentre.UniversalProperty

/-!
# The full centre and the right adjoint of the central action

The centre of a linear monoidal category `C` acts on a module category `M`; the action is a
monoidal functor `F` to the dual category. Let `R` be a right adjoint of `F`. It is lax monoidal,
so its value at the identity module endofunctor is an algebra of the centre.

* `TensorCat.IsFullCentre.of_iso`: an algebra isomorphic to a full centre is one.
* `TensorCat.FullCentre.isFullCentre_rightAdjoint`: the algebra `R 𝟙` is a full centre of `M`.
* `TensorCat.FullCentre.isFullCentre_iff_iso_rightAdjoint`: the full centres of `M` are the
  algebras isomorphic to `R 𝟙`.
-/

universe w v u v₃ u₃

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonObj
open MonoidalOpposite

noncomputable section

namespace TensorCat

open DrinfeldCenter (forget)

/-- An algebra isomorphic to a full centre is a full centre. -/
theorem IsFullCentre.of_iso {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type u₃}
    [Category.{v₃} M] [MonoidalLeftAction C M] {L L' : DrinfeldCenter C} [MonObj L] [MonObj L']
    (h : IsFullCentre C M L) (f : L' ≅ L) [IsMonHom f.hom] : IsFullCentre C M L' := by
  obtain ⟨ev, htr, huniv, hmul, hone⟩ := h
  refine ⟨fun m => (forget C).map f.hom ⊵ₗ m ≫ ev m, htr.comp f.hom, fun Z φ hφ => ?_,
    fun m => ?_, fun m => ?_⟩
  · obtain ⟨g, hg, hu⟩ := huniv Z φ hφ
    refine ⟨g ≫ f.inv, fun m => ?_, fun g' hg' => ?_⟩
    · rw [← comp_actionHomLeft_assoc, ← Functor.map_comp, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, hg]
    · rw [← hu (g' ≫ f.hom) fun m => ?_, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [Functor.map_comp, comp_actionHomLeft_assoc]
      exact hg' m
  · rw [← comp_actionHomLeft_assoc, Category.assoc, ← Functor.map_comp, IsMonHom.mul_hom,
      Functor.map_comp, ← Functor.LaxMonoidal.μ_natural_assoc, comp_actionHomLeft_assoc, hmul,
      MonoidalCategory.tensorHom_def, actionHomRight_comp, Category.assoc,
      action_exchange_assoc]
    simp only [comp_actionHomLeft, whiskerRight_actionHomLeft, whiskerLeft_actionHomLeft,
      Category.assoc, Iso.inv_hom_id_assoc]
    rw [action_exchange_assoc]
  · rw [← comp_actionHomLeft_assoc, Category.assoc, ← Functor.map_comp, IsMonHom.one_hom, hone]

namespace FullCentre

open KongZheng (centreAct)

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₃} [Category.{v₃} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M]
  [∀ X : C, PreservesFiniteColimits (actionLeft M X)]
  {R : (ModuleEnd k C M)ᴹᵒᵖ ⥤ DrinfeldCenter C} (adj : centreAct k C M ⊣ R)
  [R.LaxMonoidal] [adj.IsMonoidal]

open scoped CategoryTheory.Obj

/-- The value at the identity of the right adjoint of the central action, with the algebra
structure of a lax monoidal functor, has a universal action on the module category. -/
theorem isCounit_rightAdjoint :
    IsCounit (R.obj (𝟙_ (ModuleEnd k C M)ᴹᵒᵖ))
      (adj.counit.app (𝟙_ (ModuleEnd k C M)ᴹᵒᵖ)).unmop := by
  refine isCounit_unmop k _ (fun Z => ?_) ?_ ?_
  · exact (funext fun g => adj.homEquiv_counit Z _ g) ▸ (adj.homEquiv Z (𝟙_ _)).symm.bijective
  · change (centreAct k C M).map (Functor.LaxMonoidal.μ R _ _ ≫ R.map (λ_ _).hom) ≫
      adj.counit.app _ = _
    rw [Functor.map_comp, Category.assoc]
    refine (congrArg (_ ≫ ·) (adj.counit_naturality _)).trans ?_
    rw [adj.map_μ_comp_counit_app_tensor_assoc]
  · change (centreAct k C M).map (Functor.LaxMonoidal.ε R ≫ R.map (𝟙 _)) ≫ adj.counit.app _ = _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact adj.map_ε_comp_counit_app_unit

include adj in
/-- **The value at the identity of the right adjoint of the central action is a full centre**, with
the algebra structure that the adjoint has as a lax monoidal functor. -/
theorem isFullCentre_rightAdjoint :
    IsFullCentre C M (R.obj (𝟙_ (ModuleEnd k C M)ᴹᵒᵖ)) :=
  (isFullCentre_iff_exists_isCounit k _).2 ⟨_, isCounit_rightAdjoint k adj⟩

include adj in
/-- **The full centres of a module category are the algebras isomorphic to the value at the
identity of the right adjoint of the central action.** -/
theorem isFullCentre_iff_iso_rightAdjoint (L : DrinfeldCenter C) [MonObj L] :
    IsFullCentre C M L ↔ ∃ f : L ≅ R.obj (𝟙_ (ModuleEnd k C M)ᴹᵒᵖ), IsMonHom f.hom := by
  refine ⟨fun h => ?_, fun ⟨f, _⟩ => (isFullCentre_rightAdjoint k adj).of_iso f⟩
  obtain ⟨e, he⟩ := (isFullCentre_iff_exists_isCounit k L).1 h
  obtain ⟨f, hf, -⟩ := he.exists_iso (isCounit_rightAdjoint k adj)
  exact ⟨f, hf⟩

end FullCentre

end TensorCat
