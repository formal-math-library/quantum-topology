import Canon.Comodule.Forgetful
import Canon.Lemmas.Comodule.ActComm
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.RingTheory.Flat.Basic

/-!
# Subfunctors of monoidal functors

## Main results

* `CategoryTheory.Functor.exists_braided_of_mono`: a subfunctor of a braided monoidal functor is one
  if it contains the unit and the products of its values.
* `FDComod.exists_subfunctor`, `FDComod.exists_braided_of_range_eq`: functors to comodules.
-/

universe v₁ v₂ u₁ u₂ u

namespace CategoryTheory.Functor

open MonoidalCategory LaxMonoidal

variable {𝒞 : Type u₁} [Category.{v₁} 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞]
  {𝒟 : Type u₂} [Category.{v₂} 𝒟] [MonoidalCategory 𝒟] [BraidedCategory 𝒟]

/-- **Subfunctors of braided monoidal functors** that contain the unit and the products of their
values. -/
theorem exists_braided_of_mono {F T : 𝒞 ⥤ 𝒟} [T.Monoidal] (i : F ⟶ T) [∀ V, Mono (i.app V)]
    (hT : ∀ V W, μ T V W ≫ T.map (β_ V W).hom = (β_ (T.obj V) (T.obj W)).hom ≫ μ T W V)
    (e : 𝟙_ 𝒟 ≅ F.obj (𝟙_ 𝒞)) (he : e.hom ≫ i.app _ = ε T)
    (m : ∀ V W, F.obj V ⊗ F.obj W ≅ F.obj (V ⊗ W))
    (hm : ∀ V W, (m V W).hom ≫ i.app (V ⊗ W) = (i.app V ⊗ₘ i.app W) ≫ μ T V W) :
    ∃ _ : F.Braided, NatTrans.IsMonoidal i := by
  let M : F.Monoidal := CoreMonoidal.toMonoidal
    { εIso := e
      μIso := m
      μIso_hom_natural_left := fun {V W} f U => (cancel_mono (i.app _)).1 <| by
        rw [Category.assoc, Category.assoc, hm, i.naturality, reassoc_of% hm, ← μ_natural_left,
          ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
          tensorHom_comp_tensorHom_assoc, i.naturality, Category.id_comp, Category.comp_id]
      μIso_hom_natural_right := fun {V W} U f => (cancel_mono (i.app _)).1 <| by
        rw [Category.assoc, Category.assoc, hm, i.naturality, reassoc_of% hm, ← μ_natural_right,
          ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
          tensorHom_comp_tensorHom_assoc, i.naturality, Category.id_comp, Category.comp_id]
      associativity := fun V W U => (cancel_mono (i.app _)).1 <| by
        have h₁ : (m V W).hom ▷ F.obj U ≫ (i.app (V ⊗ W) ⊗ₘ i.app U) =
            ((i.app V ⊗ₘ i.app W) ⊗ₘ i.app U) ≫ μ T V W ▷ T.obj U := by
          rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
            hm, Category.id_comp, Category.comp_id]
        have h₂ : F.obj V ◁ (m W U).hom ≫ (i.app V ⊗ₘ i.app (W ⊗ U)) =
            (i.app V ⊗ₘ (i.app W ⊗ₘ i.app U)) ≫ T.obj V ◁ μ T W U := by
          rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
            hm, Category.id_comp, Category.comp_id]
        simp only [Category.assoc, i.naturality]
        rw [reassoc_of% hm, hm, reassoc_of% h₁, reassoc_of% h₂, associativity,
          associator_naturality_assoc]
      left_unitality := fun V => (cancel_mono (i.app _)).1 <| by
        simp only [Category.assoc, i.naturality]
        rw [reassoc_of% hm, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, he, Category.id_comp,
          tensorHom_def', Category.assoc, ← left_unitality, leftUnitor_naturality]
      right_unitality := fun V => (cancel_mono (i.app _)).1 <| by
        simp only [Category.assoc, i.naturality]
        rw [reassoc_of% hm, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, he, Category.id_comp,
          tensorHom_def, Category.assoc, ← right_unitality, rightUnitor_naturality] }
  refine ⟨{ M with braided := fun V W => (cancel_mono (i.app _)).1 ?_ }, ⟨he, hm⟩⟩
  change ((m V W).hom ≫ F.map _) ≫ _ = ((β_ _ _).hom ≫ (m W V).hom) ≫ _
  rw [Category.assoc, Category.assoc, i.naturality, reassoc_of% hm, hm, hT,
    BraidedCategory.braiding_naturality_assoc]

end CategoryTheory.Functor

namespace FDComod

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

section

variable {k L : Type u} [Field k] [AddCommGroup L] [Module k L] [Coalgebra k L]

/-- Maps of comodules factor through a subcomodule that contains their values. -/
theorem exists_comp_eq {X N M : FDComod k L} {i : N ⟶ M}
    (hi : Function.Injective (Hom.toLinearMap i)) {g : X ⟶ M}
    (h : LinearMap.range (Hom.toLinearMap g) ≤ LinearMap.range (Hom.toLinearMap i)) :
    ∃ f : X ⟶ N, f ≫ i = g := by
  choose f hf using fun x => h ⟨x, rfl⟩
  let f' : X →ₗ[k] N :=
    { toFun := f
      map_add' := fun x y => hi (by simp only [map_add, hf])
      map_smul' := fun c x => hi (by simp only [map_smul, hf, RingHom.id_apply]) }
  refine ⟨ofHom f' (mem_homSubmodule_of_forall_act_comm f' fun φ => LinearMap.ext fun x => hi ?_),
    hom_ext (LinearMap.ext hf)⟩
  have h₁ := LinearMap.congr_fun (act_comm φ i) (f x)
  have h₂ := LinearMap.congr_fun (act_comm φ g) x
  exact (hf _).trans (h₂.trans ((congrArg (act φ M) (hf x)).symm.trans h₁.symm))

/-- Subcomodules with the same vectors are isomorphic. -/
theorem exists_iso_hom_comp_eq {X N M : FDComod k L} {i : N ⟶ M}
    (hi : Function.Injective (Hom.toLinearMap i)) {g : X ⟶ M}
    (hg : Function.Injective (Hom.toLinearMap g))
    (h : LinearMap.range (Hom.toLinearMap g) = LinearMap.range (Hom.toLinearMap i)) :
    ∃ e : X ≅ N, e.hom ≫ i = g := by
  obtain ⟨f, rfl⟩ := exists_comp_eq hi h.le
  refine ⟨isoOfBijective f ⟨Function.Injective.of_comp hg, fun y => ?_⟩, rfl⟩
  obtain ⟨x, hx⟩ := h.ge ⟨y, rfl⟩
  exact ⟨x, hi hx⟩

/-- **Subfunctors** of a functor to comodules. -/
theorem exists_subfunctor {𝒞 : Type u₁} [Category.{v₁} 𝒞] (T : 𝒞 ⥤ FDComod k L)
    (W : ∀ V, Submodule k (T.obj V)) (hW : ∀ V (ξ : L →ₗ[k] k), ∀ w ∈ W V, act ξ (T.obj V) w ∈ W V)
    (hT : ∀ {V V'} (g : V ⟶ V'), ∀ w ∈ W V, Hom.toLinearMap (T.map g) w ∈ W V') :
    ∃ (F : 𝒞 ⥤ FDComod k L) (i : F ⟶ T), (∀ V, Function.Injective (Hom.toLinearMap (i.app V))) ∧
      ∀ V, LinearMap.range (Hom.toLinearMap (i.app V)) = W V := by
  let i (V) : ofStable (T.obj V) (W V) (hW V) ⟶ T.obj V := ofStableι _ _ _
  have hi (V) : Function.Injective (Hom.toLinearMap (i V)) := Subtype.val_injective
  have hr (V) : LinearMap.range (Hom.toLinearMap (i V)) = W V := Submodule.range_subtype _
  have hm (V) : Mono (i V) := mono_of_injective (hi V)
  choose f hf using fun {V V'} (g : V ⟶ V') => exists_comp_eq (hi V') (g := i V ≫ T.map g) (by
    rw [hr]
    rintro _ ⟨v, rfl⟩
    exact hT g _ v.2)
  exact ⟨{ obj := _
           map := f
           map_id := fun V => (cancel_mono (i V)).1 (by
             rw [hf, T.map_id, Category.comp_id, Category.id_comp])
           map_comp := fun {U V W} g g' => (cancel_mono (i W)).1 (by
             rw [hf, T.map_comp, Category.assoc, hf, reassoc_of% hf]) },
    { app := i, naturality := fun _ _ g => hf g }, hi, hr⟩

end

variable {k L : Type u} [Field k] [CommRing L] [Bialgebra k L] {𝒞 : Type u₁} [Category.{v₁} 𝒞]
  [MonoidalCategory 𝒞] [BraidedCategory 𝒞]

/-- **Monoidal subfunctors** of a functor to comodules. -/
theorem exists_braided_of_range_eq {F T : 𝒞 ⥤ FDComod k L} [T.Monoidal] (i : F ⟶ T)
    (hi : ∀ V, Function.Injective (Hom.toLinearMap (i.app V)))
    (hT : ∀ V W, μ T V W ≫ T.map (β_ V W).hom = (β_ (T.obj V) (T.obj W)).hom ≫ μ T W V)
    (h₁ : LinearMap.range (Hom.toLinearMap (i.app (𝟙_ 𝒞))) = ⊤)
    (h₂ : ∀ V W, LinearMap.range (Hom.toLinearMap ((i.app V ⊗ₘ i.app W) ≫ μ T V W)) =
      LinearMap.range (Hom.toLinearMap (i.app (V ⊗ W)))) :
    ∃ _ : F.Braided, NatTrans.IsMonoidal i := by
  have hi' (V) : Mono (i.app V) := mono_of_injective (hi V)
  have hε := (isIso_iff_bijective_toLinearMap (ε T)).1 inferInstance
  obtain ⟨e, he⟩ := exists_iso_hom_comp_eq (hi _) (g := ε T) hε.1
    ((LinearMap.range_eq_top.2 hε.2).trans h₁.symm)
  choose m hm using fun V W => exists_iso_hom_comp_eq (hi (V ⊗ W))
    (g := (i.app V ⊗ₘ i.app W) ≫ μ T V W) (by
      rw [toLinearMap_comp]
      exact ((isIso_iff_bijective_toLinearMap (μ T V W)).1 inferInstance).1.comp
        (TensorProduct.map_injective_of_flat_flat _ _ (hi V) (hi W))) (h₂ V W)
  exact Functor.exists_braided_of_mono i hT e he m hm

end FDComod
