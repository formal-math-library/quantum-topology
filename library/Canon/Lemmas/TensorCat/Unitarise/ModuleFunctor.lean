/-
Every linear module functor between C*-module categories is isomorphic to a unitary one.
-/
import Canon.Lemmas.TensorCat.Unitarise.ActionEquivalence
import Canon.Lemmas.TensorCat.Unitarise.PositiveAverage

/-!
# Unitarising a module functor

Let `C` be a C*-fusion category, `M` and `N` C*-module categories and `F : M ⥤ N` a linear module
functor, which need not be full or faithful.  Conjugate `F` to a dagger functor `G`.  The average
`u m` over positive averaging data of the endomorphisms `μₗ ≫ μₗ†` of `U ⊙ G m` is then a natural
family of positive automorphisms with `c ⊴ u m = μₗ ≫ u (c ⊙ m) ≫ μₗ†`, by the sliding lemma, so
conjugating `G` by square roots of the `u m` makes its lineators unitary.

* `TensorCat.exists_iso_unitary_leftLinear_of_linear`: the statement.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped ComplexOrder

namespace TensorCat

open DaggerCategory Functor.LaxLeftLinear Functor.OplaxLeftLinear

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]
  [DaggerCategory M] [IsCStarModuleCategory C M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear ℂ N] [MonoidalLeftAction C N]
  [DaggerCategory N] [IsCStarModuleCategory C N]

/-- A module dagger functor between C*-module categories becomes a unitary module functor after
conjugation by a family of automorphisms of its values. -/
theorem exists_unitary_conjFunctor_of_isDaggerFunctor (G : M ⥤ N) [G.LeftLinear C]
    (hG : IsDaggerFunctor G) :
    ∃ w : ∀ m, G.obj m ≅ G.obj m, IsDaggerFunctor (conjFunctor G w) ∧
      ∀ (c : C) (m : M), dagger (μₗ (conjFunctor G w) c m) = δₗ (conjFunctor G w) c m := by
  have : IsLocallyFinite ℂ N := IsModuleCategory.toIsLocallyFinite (C := C)
  have : IsSemisimple N := (IsUnitaryModuleCategory.finite_semisimple (C := C)).2
  have : IsCStarCat N :=
    ⟨IsUnitaryModuleCategory.eq_zero_of_dagger_comp_self (C := C),
      IsCStarModuleCategory.cstarPositive (C := C)⟩
  have : ActionLinear ℂ C N := IsModuleCategory.toActionLinear
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB (k := ℂ)
  have : MonoidalLinear ℂ C := IsMultitensor.monoidalLinear
  have hμiso : ∀ (c : C) (m : M), IsIso (μₗ G c m) := fun c m =>
    (Functor.LeftLinear.μₗIso G c m).isIso_hom
  obtain ⟨d, hd⟩ := exists_positive_averagingData C
  let u : ∀ m : M, G.obj m ⟶ G.obj m := fun m =>
    d.actionAvg (fun U => μₗ G U m ≫ dagger (μₗ G U m))
  -- `u` is natural
  have hnat : ∀ {m m' : M} (g : m ⟶ m'), G.map g ≫ u m' = u m ≫ G.map g := by
    intro m m' g
    rw [← d.actionAvg_comp_left, ← d.actionAvg_comp_right]
    congr 1
    funext U
    have h := map_actionHom_comp_dagger_μₗ G hG (𝟙 U) g
    rw [id_actionHom, id_actionHom] at h
    rw [μₗ_naturality_right_assoc, h, Category.assoc]
  -- `u` is carried to itself by the lineators
  have hfix : ∀ (c : C) (m : M),
      c ⊴ₗ u m = μₗ G c m ≫ u (c ⊙ₗ m) ≫ dagger (μₗ G c m) := by
    intro c m
    rw [← d.actionAvg_slide c (fun U => μₗ G U m ≫ dagger (μₗ G U m)) (fun {U U'} f => by
        have h := map_actionHom_comp_dagger_μₗ G hG f (𝟙 m)
        rw [actionHom_id, G.map_id, actionHom_id] at h
        rw [μₗ_naturality_left_assoc, h, Category.assoc]),
      ← d.actionAvg_comp_right, ← d.actionAvg_comp_left]
    congr 1
    funext U
    have hα : G.map (αₗ U c m).hom ≫ dagger (G.map (αₗ U c m).hom) = 𝟙 _ := by
      rw [← hG, IsUnitaryModuleCategory.dagger_actionAssocIso, ← G.map_comp, Iso.hom_inv_id,
        G.map_id]
    have h1 : μₗ G (U ⊗ c) m = (αₗ U c (G.obj m)).hom ≫ U ⊴ₗ μₗ G c m ≫ μₗ G U (c ⊙ₗ m) ≫
        dagger (G.map (αₗ U c m).hom) := by
      rw [← reassoc_of% (μₗ_associativity G U c m), hα, Category.comp_id]
    have h2 : dagger (G.map (αₗ U c m).hom) ≫ G.map (αₗ U c m).hom = 𝟙 _ := by
      rw [← hG, IsUnitaryModuleCategory.dagger_actionAssocIso, ← G.map_comp, Iso.inv_hom_id,
        G.map_id]
    rw [h1]
    simp only [dagger_comp, dagger_dagger, IsUnitaryModuleCategory.dagger_actionAssocIso,
      IsUnitaryModuleCategory.dagger_actionHomRight, Category.assoc, Iso.inv_hom_id_assoc,
      reassoc_of% h2, Iso.inv_hom_id, Category.comp_id]
  -- square roots
  have hsa : ∀ m, dagger (u m) = u m := fun m => dagger_actionAvg_comp_dagger hd _
  have hiso : ∀ m, IsIso (u m) := fun m =>
    have := fun U => hμiso U m
    isIso_of_forall_simple_pos (u m) (hsa m) fun S _ w hw =>
      actionAvg_comp_dagger_pos hd (fun U => μₗ G U m) S w hw
  have hs : ∀ m : M, ∃ s : G.obj m ⟶ G.obj m, IsIso s ∧ u m = s ≫ dagger s := fun m => by
    have := hiso m
    have := fun U => hμiso U m
    refine exists_isIso_eq_comp_dagger_of_forall_simple (u m) (hsa m) fun S _ w => ?_
    rcases eq_or_ne w 0 with rfl | hw
    · exact ⟨0, le_rfl, by simp⟩
    · obtain ⟨r, hr, hr'⟩ := actionAvg_comp_dagger_pos hd (fun U => μₗ G U m) S w hw
      exact ⟨r, hr.le, hr'⟩
  choose s hs₁ hs₂ using hs
  let w : ∀ m, G.obj m ≅ G.obj m := fun m => @asIso _ _ _ _ (s m) (hs₁ m)
  have hw : ∀ m, (w m).hom ≫ dagger (w m).hom = u m := fun m => (hs₂ m).symm
  refine ⟨w, isDaggerFunctor_conjFunctor G w fun {X Y} f => ?_, fun c m => ?_⟩
  · rw [hw, ← Category.assoc (w Y).hom, hw, ← hG, hnat]
  have key : μₗ (conjFunctor G w) c m ≫ dagger (μₗ (conjFunctor G w) c m) = 𝟙 _ := by
    change (c ⊴ₗ (w m).inv ≫ μₗ G c m ≫ (w (c ⊙ₗ m)).hom) ≫
      dagger (c ⊴ₗ (w m).inv ≫ μₗ G c m ≫ (w (c ⊙ₗ m)).hom) = 𝟙 (c ⊙ₗ G.obj m)
    rw [dagger_comp, dagger_comp, IsUnitaryModuleCategory.dagger_actionHomRight]
    simp only [Category.assoc]
    rw [reassoc_of% (hw (c ⊙ₗ m)), ← reassoc_of% (hfix c m), ← actionHomRight_comp,
      ← actionHomRight_comp, ← hw, Category.assoc,
      dagger_hom_comp_dagger_inv, Category.comp_id, Iso.inv_hom_id, actionHomRight_id]
  calc dagger (μₗ (conjFunctor G w) c m)
      = δₗ (conjFunctor G w) c m ≫ μₗ (conjFunctor G w) c m ≫
          dagger (μₗ (conjFunctor G w) c m) := by
        rw [Functor.LeftLinear.δₗ_comp_μₗ_assoc]
    _ = δₗ (conjFunctor G w) c m := by rw [key, Category.comp_id]

/-- **A linear module functor between C*-module categories is isomorphic, as a module functor, to
a unitary one.** -/
theorem exists_iso_unitary_leftLinear_of_linear (F : M ⥤ N) [F.LeftLinear C] [F.Additive]
    [F.Linear ℂ] :
    ∃ (G : M ⥤ N) (_ : G.LeftLinear C) (i : F ≅ G), G.Additive ∧ G.Linear ℂ ∧
      IsDaggerFunctor G ∧
      (∀ (c : C) (m : M), dagger (μₗ G c m) = δₗ G c m) ∧
      ∀ (c : C) (m : M), μₗ F c m ≫ i.hom.app (c ⊙ₗ m) = c ⊴ₗ i.hom.app m ≫ μₗ G c m := by
  have : IsLocallyFinite ℂ M := IsModuleCategory.toIsLocallyFinite (C := C)
  have : IsSemisimple M := (IsUnitaryModuleCategory.finite_semisimple (C := C)).2
  have : IsLocallyFinite ℂ N := IsModuleCategory.toIsLocallyFinite (C := C)
  have : IsSemisimple N := (IsUnitaryModuleCategory.finite_semisimple (C := C)).2
  have : IsCStarCat M :=
    ⟨IsUnitaryModuleCategory.eq_zero_of_dagger_comp_self (C := C),
      IsCStarModuleCategory.cstarPositive (C := C)⟩
  have : IsCStarCat N :=
    ⟨IsUnitaryModuleCategory.eq_zero_of_dagger_comp_self (C := C),
      IsCStarModuleCategory.cstarPositive (C := C)⟩
  obtain ⟨w₁, h₁⟩ := exists_isDaggerFunctor_conjFunctor F
  have : (conjFunctor F w₁).Additive := Functor.additive_of_iso (conjFunctorIso F w₁)
  have : (conjFunctor F w₁).Linear ℂ := Functor.linear_of_iso ℂ (conjFunctorIso F w₁)
  obtain ⟨w₂, h₂, h₃⟩ := exists_unitary_conjFunctor_of_isDaggerFunctor (C := C)
    (conjFunctor F w₁) h₁
  refine ⟨conjFunctor (conjFunctor F w₁) w₂, inferInstance,
    conjFunctorIso F w₁ ≪≫ conjFunctorIso (conjFunctor F w₁) w₂,
    Functor.additive_of_iso (conjFunctorIso (conjFunctor F w₁) w₂),
    Functor.linear_of_iso ℂ (conjFunctorIso (conjFunctor F w₁) w₂), h₂, h₃, fun c m => ?_⟩
  rw [Iso.trans_hom, NatTrans.comp_app, NatTrans.comp_app, actionHomRight_comp, Category.assoc,
    reassoc_of% (μₗ_comp_conjFunctorIso C F w₁ c m), ← μₗ_comp_conjFunctorIso]

end TensorCat
