/-
A full and faithful module functor between C*-module categories is isomorphic to a unitary one.
-/
import Canon.Lemmas.TensorCat.Unitarise.ActionCocycle
import Canon.Lemmas.TensorCat.Unitarise.Daggerise
import Canon.Lemmas.TensorCat.UnitaryModuleDagger
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Unitarising a module functor between C*-module categories

Let `C` be a unitary fusion category and `F : M ⥤ N` a full and faithful `ℂ`-linear module
functor between unitary `C`-module categories whose daggers are C*-positive. Then `F` is
isomorphic, as a module functor, to one that commutes with the daggers and has unitary lineators.
As for monoidal functors, `F` is first conjugated to a dagger functor `G`; the endomorphisms
`t c m` of `c ⊙ m` with `G (t c m) = μₗ† ≫ μₗ` are then a positive cocycle of the action, hence
the coboundary of positive automorphisms, along whose square roots `G` is conjugated again.

## Main definitions

* `TensorCat.conjFunctorLeftLinear`: the module structure of a conjugated functor.
* `TensorCat.actionGram`: the endomorphism `t c m`.

## Main results

* `TensorCat.exists_unitary_leftLinear_conjFunctor`: a module dagger functor is conjugate to a
  unitary one.
* `TensorCat.exists_iso_unitary_leftLinear`: the statement for module functors.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped ComplexOrder

namespace TensorCat

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

section Conj

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction C N]

/-- The module structure of `F` carried over to the functor conjugated by `w`. -/
instance conjFunctorLeftLinear (F : M ⥤ N) [F.LeftLinear C] (w : ∀ m, F.obj m ≅ F.obj m) :
    (conjFunctor F w).LeftLinear C where
  μₗ c m := c ⊴ₗ (w m).inv ≫ μₗ F c m ≫ (w (c ⊙ₗ m)).hom
  δₗ c m := (w (c ⊙ₗ m)).inv ≫ δₗ F c m ≫ c ⊴ₗ (w m).hom
  μₗ_naturality_left {c c'} f m := by
    change f ⊵ₗ F.obj m ≫ c' ⊴ₗ (w m).inv ≫ μₗ F c' m ≫ (w (c' ⊙ₗ m)).hom =
      (c ⊴ₗ (w m).inv ≫ μₗ F c m ≫ (w (c ⊙ₗ m)).hom) ≫
        (w (c ⊙ₗ m)).inv ≫ F.map (f ⊵ₗ m) ≫ (w (c' ⊙ₗ m)).hom
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (f ⊵ₗ F.obj m), ← action_exchange, Category.assoc,
      μₗ_naturality_left_assoc]
  μₗ_naturality_right c m m' g := by
    change c ⊴ₗ ((w m).inv ≫ F.map g ≫ (w m').hom) ≫ c ⊴ₗ (w m').inv ≫ μₗ F c m' ≫
        (w (c ⊙ₗ m')).hom =
      (c ⊴ₗ (w m).inv ≫ μₗ F c m ≫ (w (c ⊙ₗ m)).hom) ≫
        (w (c ⊙ₗ m)).inv ≫ F.map (c ⊴ₗ g) ≫ (w (c ⊙ₗ m')).hom
    simp only [actionHomRight_comp, Category.assoc, Iso.hom_inv_id_assoc,
      actionHomRight_hom_inv_assoc, μₗ_naturality_right_assoc]
  μₗ_associativity c d m := by
    change ((c ⊗ d) ⊴ₗ (w m).inv ≫ μₗ F (c ⊗ d) m ≫ (w ((c ⊗ d) ⊙ₗ m)).hom) ≫
        (w ((c ⊗ d) ⊙ₗ m)).inv ≫ F.map (αₗ c d m).hom ≫ (w (c ⊙ₗ d ⊙ₗ m)).hom =
      (αₗ c d (F.obj m)).hom ≫ c ⊴ₗ (d ⊴ₗ (w m).inv ≫ μₗ F d m ≫ (w (d ⊙ₗ m)).hom) ≫
        c ⊴ₗ (w (d ⊙ₗ m)).inv ≫ μₗ F c (d ⊙ₗ m) ≫ (w (c ⊙ₗ d ⊙ₗ m)).hom
    simp only [Category.assoc, Iso.hom_inv_id_assoc, μₗ_associativity_assoc, actionHomRight_comp,
      actionHomRight_hom_inv_assoc, tensor_actionHomRight, Iso.inv_hom_id_assoc]
  μₗ_unitality m := by
    change (λₗ (F.obj m)).hom = ((𝟙_ C) ⊴ₗ (w m).inv ≫ μₗ F (𝟙_ C) m ≫
      (w (𝟙_ C ⊙ₗ m)).hom) ≫ (w (𝟙_ C ⊙ₗ m)).inv ≫ F.map (λₗ m).hom ≫ (w m).hom
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (μₗ F (𝟙_ C) m), ← μₗ_unitality, unit_actionHomRight]
    simp
  δₗ_naturality_left {c c'} f m := by
    change ((w (c ⊙ₗ m)).inv ≫ F.map (f ⊵ₗ m) ≫ (w (c' ⊙ₗ m)).hom) ≫
        (w (c' ⊙ₗ m)).inv ≫ δₗ F c' m ≫ c' ⊴ₗ (w m).hom =
      ((w (c ⊙ₗ m)).inv ≫ δₗ F c m ≫ c ⊴ₗ (w m).hom) ≫ f ⊵ₗ F.obj m
    simp only [Category.assoc, Iso.hom_inv_id_assoc, δₗ_naturality_left_assoc, action_exchange]
  δₗ_naturality_right c m m' g := by
    change ((w (c ⊙ₗ m)).inv ≫ F.map (c ⊴ₗ g) ≫ (w (c ⊙ₗ m')).hom) ≫
        (w (c ⊙ₗ m')).inv ≫ δₗ F c m' ≫ c ⊴ₗ (w m').hom =
      ((w (c ⊙ₗ m)).inv ≫ δₗ F c m ≫ c ⊴ₗ (w m).hom) ≫
        c ⊴ₗ ((w m).inv ≫ F.map g ≫ (w m').hom)
    simp only [actionHomRight_comp, Category.assoc, Iso.hom_inv_id_assoc,
      actionHomRight_hom_inv_assoc, δₗ_naturality_right_assoc]
  δₗ_associativity c d m := by
    change ((w ((c ⊗ d) ⊙ₗ m)).inv ≫ δₗ F (c ⊗ d) m ≫ (c ⊗ d) ⊴ₗ (w m).hom) ≫
        (αₗ c d (F.obj m)).hom =
      ((w ((c ⊗ d) ⊙ₗ m)).inv ≫ F.map (αₗ c d m).hom ≫ (w (c ⊙ₗ d ⊙ₗ m)).hom) ≫
        ((w (c ⊙ₗ d ⊙ₗ m)).inv ≫ δₗ F c (d ⊙ₗ m) ≫ c ⊴ₗ (w (d ⊙ₗ m)).hom) ≫
          c ⊴ₗ ((w (d ⊙ₗ m)).inv ≫ δₗ F d m ≫ d ⊴ₗ (w m).hom)
    simp only [Category.assoc, Iso.hom_inv_id_assoc, actionHomRight_comp,
      actionHomRight_hom_inv_assoc, tensor_actionHomRight, Iso.inv_hom_id, Category.comp_id,
      δₗ_associativity_assoc]
  δₗ_unitality_inv m := by
    change (λₗ (F.obj m)).inv = ((w m).inv ≫ F.map (λₗ m).inv ≫ (w (𝟙_ C ⊙ₗ m)).hom) ≫
      (w (𝟙_ C ⊙ₗ m)).inv ≫ δₗ F (𝟙_ C) m ≫ (𝟙_ C) ⊴ₗ (w m).hom
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (F.map _), ← δₗ_unitality_inv, unit_actionHomRight]
    simp
  μₗ_comp_δₗ c m := by
    change (c ⊴ₗ (w m).inv ≫ μₗ F c m ≫ (w (c ⊙ₗ m)).hom) ≫
      (w (c ⊙ₗ m)).inv ≫ δₗ F c m ≫ c ⊴ₗ (w m).hom = 𝟙 (c ⊙ₗ F.obj m)
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Functor.LeftLinear.μₗ_comp_δₗ_assoc,
      actionHomRight_inv_hom]
  δₗ_comp_μₗ c m := by
    change ((w (c ⊙ₗ m)).inv ≫ δₗ F c m ≫ c ⊴ₗ (w m).hom) ≫
      c ⊴ₗ (w m).inv ≫ μₗ F c m ≫ (w (c ⊙ₗ m)).hom = 𝟙 (F.obj (c ⊙ₗ m))
    simp only [Category.assoc, actionHomRight_hom_inv_assoc,
      Functor.LeftLinear.δₗ_comp_μₗ_assoc, Iso.inv_hom_id]

/-- The family `w` intertwines the lineators of `F` and of the conjugated functor. -/
theorem μₗ_comp_conjFunctorIso (F : M ⥤ N) [F.LeftLinear C] (w : ∀ m, F.obj m ≅ F.obj m)
    (c : C) (m : M) :
    μₗ F c m ≫ (conjFunctorIso F w).hom.app (c ⊙ₗ m) =
      c ⊴ₗ (conjFunctorIso F w).hom.app m ≫ μₗ (conjFunctor F w) c m := by
  change μₗ F c m ≫ (w (c ⊙ₗ m)).hom = c ⊴ₗ (w m).hom ≫ c ⊴ₗ (w m).inv ≫ _
  exact (actionHomRight_hom_inv_assoc c (w m) _).symm

end Conj

open DaggerCategory

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]
  [DaggerCategory M] [IsUnitaryModuleCategory C M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear ℂ N] [MonoidalLeftAction C N]
  [DaggerCategory N] [IsUnitaryModuleCategory C N]
  (G : M ⥤ N) [G.LeftLinear C]

/-- The adjoints of the lineators of a module dagger functor are natural. -/
theorem map_actionHom_comp_dagger_μₗ (hG : IsDaggerFunctor G) {c c' : C} {m m' : M} (f : c ⟶ c')
    (g : m ⟶ m') :
    G.map (f ⊙ₗₘ g) ≫ dagger (μₗ G c' m') = dagger (μₗ G c m) ≫ (f ⊙ₗₘ G.map g) := by
  have h : (dagger f ⊙ₗₘ G.map (dagger g)) ≫ μₗ G c m =
      μₗ G c' m' ≫ G.map (dagger f ⊙ₗₘ dagger g) := by
    simp [actionHom_def]
  have h' := congrArg dagger h
  rw [dagger_comp, dagger_comp, IsUnitaryModuleCategory.dagger_actionHom, ← hG, ← hG,
    IsUnitaryModuleCategory.dagger_actionHom, dagger_dagger, dagger_dagger] at h'
  exact h'.symm

variable (C) [G.Full]

/-- The endomorphism `t` of `c ⊙ m` with `G t = μₗ† ≫ μₗ`, for a full module functor `G`. -/
noncomputable def actionGram (c : C) (m : M) : c ⊙ₗ m ⟶ c ⊙ₗ m :=
  G.preimage (dagger (μₗ G c m) ≫ μₗ G c m)

omit [Preadditive C] [Linear ℂ C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C]
  [Preadditive M] [Linear ℂ M] [DaggerCategory M] [IsUnitaryModuleCategory C M]
  [IsUnitaryModuleCategory C N] in
/-- The image of `actionGram` is `μₗ† ≫ μₗ`. -/
theorem map_actionGram (c : C) (m : M) :
    G.map (actionGram C G c m) = dagger (μₗ G c m) ≫ μₗ G c m :=
  G.map_preimage _

variable {C} [G.Faithful] [IsCStarCat M] [IsCStarCat N]

/-- A full and faithful module dagger functor between C*-module categories becomes a unitary
module functor after conjugation by a family of automorphisms of its values. -/
theorem exists_unitary_leftLinear_conjFunctor (hG : IsDaggerFunctor G) :
    ∃ w : ∀ m, G.obj m ≅ G.obj m, IsDaggerFunctor (conjFunctor G w) ∧
      ∀ (c : C) (m : M), dagger (μₗ (conjFunctor G w) c m) = δₗ (conjFunctor G w) c m := by
  have : IsLocallyFinite ℂ M := IsModuleCategory.toIsLocallyFinite (C := C)
  have : IsSemisimple M := (IsUnitaryModuleCategory.finite_semisimple (C := C)).2
  have hsa : ∀ (c : C) (m : M), dagger (actionGram C G c m) = actionGram C G c m := fun c m =>
    G.map_injective (by rw [hG, map_actionGram, dagger_comp, dagger_dagger])
  have hiso : ∀ (c : C) (m : M), IsIso (actionGram C G c m) := by
    intro c m
    have h1 : IsIso (dagger (μₗ G c m)) :=
      (daggerIso (Functor.LeftLinear.μₗIso G c m)).isIso_hom
    have : IsIso (G.map (actionGram C G c m)) := by
      rw [map_actionGram]
      infer_instance
    exact isIso_of_fully_faithful G _
  have hnat : ∀ {c c' : C} {m m' : M} (f : c ⟶ c') (g : m ⟶ m'),
      (f ⊙ₗₘ g) ≫ actionGram C G c' m' = actionGram C G c m ≫ (f ⊙ₗₘ g) := by
    intro c c' m m' f g
    apply G.map_injective
    rw [G.map_comp, G.map_comp, map_actionGram, map_actionGram,
      reassoc_of% (map_actionHom_comp_dagger_μₗ G hG f g), Category.assoc]
    simp [actionHom_def]
  have hpos : ∀ (c : C) (m S : M) [Simple S] (g : S ⟶ c ⊙ₗ m),
      ∃ r : ℝ, 0 ≤ r ∧ g ≫ actionGram C G c m ≫ dagger g = (r : ℂ) • 𝟙 S := by
    intro c m S _ g
    obtain ⟨k, hk⟩ := IsCStarCat.cstarPositive (D := N) (G.map g ≫ dagger (μₗ G c m))
    obtain ⟨k₀, rfl⟩ := G.map_surjective k
    obtain ⟨y, rfl⟩ := exists_smul_id_eq (bijective_algebraMap_end_of_simple' S) k₀
    refine ⟨Complex.normSq y, Complex.normSq_nonneg y, G.map_injective ?_⟩
    rw [← Complex.mul_conj]
    have h1 : G.map ((y * starRingEnd ℂ y) • 𝟙 S) =
        G.map (y • 𝟙 S) ≫ dagger (G.map (y • 𝟙 S)) := by
      rw [← hG, ← G.map_comp, dagger_smul, dagger_id, Linear.smul_comp, Linear.comp_smul,
        Category.id_comp, smul_smul]
    rw [h1, ← hk, G.map_comp, G.map_comp, map_actionGram, hG, dagger_comp, dagger_dagger]
    simp only [Category.assoc]
  have hcoc : ∀ (c d : C) (m : M), actionGram C G (c ⊗ d) m ≫ (αₗ c d m).hom =
      (αₗ c d m).hom ≫ c ⊴ₗ actionGram C G d m ≫ actionGram C G c (d ⊙ₗ m) := by
    intro c d m
    have h1 : G.map (c ⊴ₗ actionGram C G d m) ≫ dagger (μₗ G c (d ⊙ₗ m)) =
        dagger (μₗ G c (d ⊙ₗ m)) ≫ c ⊴ₗ (dagger (μₗ G d m) ≫ μₗ G d m) := by
      have h := map_actionHom_comp_dagger_μₗ G hG (𝟙 c) (actionGram C G d m)
      rwa [id_actionHom, id_actionHom, map_actionGram] at h
    have h2 : dagger (μₗ G (c ⊗ d) m) ≫ (αₗ c d (G.obj m)).hom =
        G.map (αₗ c d m).hom ≫ dagger (μₗ G c (d ⊙ₗ m)) ≫ c ⊴ₗ dagger (μₗ G d m) := by
      have h := congrArg dagger (μₗ_associativity G c d m)
      simp only [dagger_comp, IsUnitaryModuleCategory.dagger_actionHomRight,
        IsUnitaryModuleCategory.dagger_actionAssocIso, Category.assoc] at h
      rw [← hG, IsUnitaryModuleCategory.dagger_actionAssocIso] at h
      rw [← cancel_epi (G.map (αₗ c d m).inv), reassoc_of% h, Iso.inv_hom_id, Category.comp_id,
        ← G.map_comp_assoc, Iso.inv_hom_id, G.map_id, Category.id_comp]
    apply G.map_injective
    calc G.map (actionGram C G (c ⊗ d) m ≫ (αₗ c d m).hom)
        = dagger (μₗ G (c ⊗ d) m) ≫ μₗ G (c ⊗ d) m ≫ G.map (αₗ c d m).hom := by
          rw [G.map_comp, map_actionGram, Category.assoc]
      _ = (dagger (μₗ G (c ⊗ d) m) ≫ (αₗ c d (G.obj m)).hom) ≫ c ⊴ₗ μₗ G d m ≫
            μₗ G c (d ⊙ₗ m) := by
          rw [μₗ_associativity, Category.assoc]
      _ = G.map (αₗ c d m).hom ≫ (dagger (μₗ G c (d ⊙ₗ m)) ≫
            c ⊴ₗ (dagger (μₗ G d m) ≫ μₗ G d m)) ≫ μₗ G c (d ⊙ₗ m) := by
          rw [h2, actionHomRight_comp]
          simp only [Category.assoc]
      _ = G.map ((αₗ c d m).hom ≫ c ⊴ₗ actionGram C G d m ≫ actionGram C G c (d ⊙ₗ m)) := by
          rw [← h1, G.map_comp, G.map_comp, map_actionGram]
          simp only [Category.assoc]
  have : ActionLinear ℂ C M := IsModuleCategory.toActionLinear
  obtain ⟨u, hun, huiso, husa, hupos, hmul⟩ := exists_positive_primitive_of_actionCocycle
    (fun c _ _ g => IsUnitaryModuleCategory.dagger_actionHomRight c g) (actionGram C G) hnat
    hsa hiso hpos hcoc
  -- square roots of the `u m`
  have hs : ∀ m : M, ∃ s : m ⟶ m, IsIso s ∧ u m = s ≫ dagger s := fun m =>
    have := huiso m
    exists_isIso_eq_comp_dagger_of_forall_simple (u m) (husa m) fun S _ g => hupos m S g
  choose s hs₁ hs₂ using hs
  let w : ∀ m, G.obj m ≅ G.obj m := fun m => G.mapIso (@asIso _ _ _ _ (s m) (hs₁ m))
  have hw : ∀ m, (w m).hom ≫ dagger (w m).hom = G.map (u m) := fun m => by
    change G.map (s m) ≫ dagger (G.map (s m)) = G.map (u m)
    rw [← hG, ← G.map_comp, ← hs₂]
  refine ⟨w, isDaggerFunctor_conjFunctor G w fun {X Y} f => ?_, fun c m => ?_⟩
  · rw [hw, ← Category.assoc (w Y).hom, hw, ← hG, ← G.map_comp, ← G.map_comp, hun (dagger f)]
  have h3 : u (c ⊙ₗ m) ≫ actionGram C G c m = c ⊴ₗ u m := by
    have h := congrArg dagger (hmul c m)
    rwa [dagger_comp, husa, hsa, IsUnitaryModuleCategory.dagger_actionHomRight, husa] at h
  have h4 : G.map (u (c ⊙ₗ m)) ≫ dagger (μₗ G c m) = δₗ G c m ≫ c ⊴ₗ G.map (u m) := by
    rw [← δₗ_naturality_right, ← h3, G.map_comp, map_actionGram, Category.assoc,
      Category.assoc, Functor.LeftLinear.μₗ_comp_δₗ, Category.comp_id]
  have h5 : c ⊴ₗ dagger (w m).inv = dagger (c ⊴ₗ (w m).inv) :=
    (IsUnitaryModuleCategory.dagger_actionHomRight c _).symm
  have key : μₗ (conjFunctor G w) c m ≫ dagger (μₗ (conjFunctor G w) c m) = 𝟙 _ := by
    change (c ⊴ₗ (w m).inv ≫ μₗ G c m ≫ (w (c ⊙ₗ m)).hom) ≫
      dagger (c ⊴ₗ (w m).inv ≫ μₗ G c m ≫ (w (c ⊙ₗ m)).hom) = 𝟙 (c ⊙ₗ G.obj m)
    rw [dagger_comp, dagger_comp, ← h5]
    simp only [Category.assoc]
    rw [reassoc_of% (hw (c ⊙ₗ m)), reassoc_of% h4, Functor.LeftLinear.μₗ_comp_δₗ_assoc,
      ← actionHomRight_comp, ← actionHomRight_comp, ← hw, Category.assoc,
      dagger_hom_comp_dagger_inv, Category.comp_id, Iso.inv_hom_id, actionHomRight_id]
  calc dagger (μₗ (conjFunctor G w) c m)
      = δₗ (conjFunctor G w) c m ≫ μₗ (conjFunctor G w) c m ≫
          dagger (μₗ (conjFunctor G w) c m) := by
        rw [Functor.LeftLinear.δₗ_comp_μₗ_assoc]
    _ = δₗ (conjFunctor G w) c m := by rw [key, Category.comp_id]

/-- **A full and faithful linear module functor between C*-module categories is isomorphic, as
a module functor, to a unitary one.** -/
theorem exists_iso_unitary_leftLinear (F : M ⥤ N) [F.LeftLinear C] [F.Additive] [F.Linear ℂ]
    [F.Full] [F.Faithful] :
    ∃ (G : M ⥤ N) (_ : G.LeftLinear C) (i : F ≅ G), G.Additive ∧ G.Linear ℂ ∧
      IsDaggerFunctor G ∧
      (∀ (c : C) (m : M), dagger (μₗ G c m) = δₗ G c m) ∧
      ∀ (c : C) (m : M), μₗ F c m ≫ i.hom.app (c ⊙ₗ m) = c ⊴ₗ i.hom.app m ≫ μₗ G c m := by
  have : IsLocallyFinite ℂ M := IsModuleCategory.toIsLocallyFinite (C := C)
  have : IsSemisimple M := (IsUnitaryModuleCategory.finite_semisimple (C := C)).2
  have : IsLocallyFinite ℂ N := IsModuleCategory.toIsLocallyFinite (C := C)
  have : IsSemisimple N := (IsUnitaryModuleCategory.finite_semisimple (C := C)).2
  obtain ⟨w₁, h₁⟩ := exists_isDaggerFunctor_conjFunctor F
  have : (conjFunctor F w₁).Full := Functor.Full.of_iso (conjFunctorIso F w₁)
  have : (conjFunctor F w₁).Faithful := Functor.Faithful.of_iso (conjFunctorIso F w₁)
  have : (conjFunctor F w₁).Additive := Functor.additive_of_iso (conjFunctorIso F w₁)
  have : (conjFunctor F w₁).Linear ℂ := Functor.linear_of_iso ℂ (conjFunctorIso F w₁)
  obtain ⟨w₂, h₂, h₃⟩ := exists_unitary_leftLinear_conjFunctor (C := C) (conjFunctor F w₁) h₁
  refine ⟨conjFunctor (conjFunctor F w₁) w₂, inferInstance,
    conjFunctorIso F w₁ ≪≫ conjFunctorIso (conjFunctor F w₁) w₂,
    Functor.additive_of_iso (conjFunctorIso (conjFunctor F w₁) w₂),
    Functor.linear_of_iso ℂ (conjFunctorIso (conjFunctor F w₁) w₂), h₂, h₃, fun c m => ?_⟩
  rw [Iso.trans_hom, NatTrans.comp_app, NatTrans.comp_app, actionHomRight_comp, Category.assoc,
    reassoc_of% (μₗ_comp_conjFunctorIso C F w₁ c m), ← μₗ_comp_conjFunctorIso]

end TensorCat
