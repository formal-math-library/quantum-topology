/-
The centered structure of a centered bimodule category at the unit pair.
-/
import Canon.PrTensor.Centered

/-!
# The centered structure at the unit

Let `M` be a centered bimodule category between `A`–`B`-central algebras `C` and `D`, with
centered structure `η_{p,m} : F_C (p) ⊙ₗ m ≅ m ⊙ᵣ F_D (p)`. The definition has no axiom for
the unit `𝟙` of `A × Bᵇᵒᵖ`. Such an axiom would be redundant: axiom (3) at `p = q = 𝟙`,
naturality along the unitor `𝟙 ⊗ 𝟙 ≅ 𝟙` and the invertibility of `η_{𝟙,m}` force `η_{𝟙,m}`
to be the composite of the unit isomorphisms

`F_C (𝟙) ⊙ₗ m ≅ 𝟙 ⊙ₗ m ≅ m ≅ m ⊙ᵣ 𝟙 ≅ m ⊙ᵣ F_D (𝟙)`

of the central functors and of the two actions.

## Main results

* `PrTensorLemmas.unit_composite_eq`: the computation in a bimodule category.
* `PrTensor.CentralAlg.map_leftUnitor_f`: left unitality of the central functor on
  underlying morphisms.
* `PrTensor.CenteredBimod.centering_unit`: the centered structure at the unit pair.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe v₁ u₁

variable {C D M : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Category.{v₁} D]
  [MonoidalCategory D] [Category.{v₁} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [TensorCat.BimoduleCategory C D M]

/-- The inverse of the middle associator of a bimodule category is natural in the object
acting on the right. -/
theorem middleAssocIso_inv_actionHomRight (c : C) (m : M) {d d' : D} (f : d ⟶ d') :
    (TensorCat.BimoduleCategory.middleAssocIso c m d).inv ≫ ((c ⊙ₗ m) ⊴ᵣ f) =
      (c ⊴ₗ (m ⊴ᵣ f)) ≫ (TensorCat.BimoduleCategory.middleAssocIso c m d').inv := by
  have h := TensorCat.BimoduleCategory.middleAssocIso_hom_naturality (𝟙 c) (𝟙 m) f
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  simpa using h

/-- In a bimodule category, let `e : x ⊙ₗ m ⟶ m ⊙ᵣ y` be an isomorphism, `u : x ⟶ 𝟙` a
morphism and `w : 𝟙 ⟶ y` an isomorphism with inverse `w'`. Suppose that a morphism `e₂` is
given by `e` as in axiom (3) of a centered structure, through an isomorphism
`d : x₂ ⟶ x ⊗ x` and a morphism `mD : y ⊗ y ⟶ y₂`, and that `e₂` and `e` are intertwined by
morphisms `f : x₂ ⟶ x` and `g : y₂ ⟶ y` that are the left unitors up to `d`, `u`, `mD` and
`w'`. Then `e` is the composite of `u`, the unit isomorphisms of the two actions and `w`. -/
theorem unit_composite_eq {x x₂ : C} {y y₂ : D} {m : M} (u : x ⟶ 𝟙_ C) (w' : y ⟶ 𝟙_ D)
    (w : 𝟙_ D ⟶ y) (hw : w' ≫ w = 𝟙 y) (hw' : w ≫ w' = 𝟙 (𝟙_ D))
    (e : x ⊙ₗ m ⟶ m ⊙ᵣ y) [IsIso e] (d : x₂ ⟶ x ⊗ x) (dm : x ⊗ x ⟶ x₂) (hd : d ≫ dm = 𝟙 x₂)
    (hd' : dm ≫ d = 𝟙 (x ⊗ x)) (f : x₂ ⟶ x)
    (hf : f = d ≫ (u ▷ x) ≫ (λ_ x).hom) (mD : y ⊗ y ⟶ y₂) (g : y₂ ⟶ y)
    (hg : mD ≫ g = (w' ▷ y) ≫ (λ_ y).hom) (e₂ : x₂ ⊙ₗ m ⟶ m ⊙ᵣ y₂)
    (h₃ : e₂ = (d ⊵ₗ m) ≫ (αₗ x x m).hom ≫ (x ⊴ₗ e) ≫
      (TensorCat.BimoduleCategory.middleAssocIso x m y).inv ≫ (e ⊵ᵣ y) ≫ (αᵣ m y y).inv ≫
        (m ⊴ᵣ mD))
    (hn : (f ⊵ₗ m) ≫ e = e₂ ≫ (m ⊴ᵣ g)) :
    e = (u ⊵ₗ m) ≫ (λₗ m).hom ≫ (ρᵣ m).inv ≫ (m ⊴ᵣ w) := by
  have hw'iso : IsIso w' := ⟨w, hw, hw'⟩
  have hdiso : IsIso d := ⟨dm, hd, hd'⟩
  -- the composite `s`
  obtain ⟨s, hs⟩ : ∃ s : x ⊙ₗ m ⟶ m, s = e ≫ (m ⊴ᵣ w') ≫ (ρᵣ m).hom := ⟨_, rfl⟩
  have hsiso : IsIso s := by
    rw [hs]
    infer_instance
  -- the hypothesis, with `d` cancelled and the unitors moved to the actions
  have H : (u ⊵ₗ (x ⊙ₗ m)) ≫ (λₗ (x ⊙ₗ m)).hom ≫ e =
      (x ⊴ₗ e) ≫ (TensorCat.BimoduleCategory.middleAssocIso x m y).inv ≫ (s ⊵ᵣ y) := by
    subst hf h₃
    simp only [Category.assoc] at hn
    rw [← MonoidalRightAction.actionHomRight_comp, hg] at hn
    simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc] at hn
    have hn' := (cancel_epi (d ⊵ₗ m)).1 hn
    rw [MonoidalLeftAction.whiskerRight_actionHomLeft, MonoidalLeftAction.leftUnitor_actionHom,
      MonoidalRightAction.actionHomRight_comp, MonoidalRightAction.actionHomRight_whiskerRight,
      MonoidalRightAction.actionHom_leftUnitor] at hn'
    simp only [Category.assoc, Iso.inv_hom_id_assoc] at hn'
    have hn'' := (cancel_epi (αₗ x x m).hom).1 hn'
    rw [hn'', hs]
    simp only [MonoidalRightAction.comp_actionHomLeft]
  -- both sides followed by `m ⊴ᵣ w' ≫ ρᵣ`
  have H2 : (x ⊴ₗ s) ≫ (u ⊵ₗ m) ≫ (λₗ m).hom = (x ⊴ₗ s) ≫ s := by
    calc (x ⊴ₗ s) ≫ (u ⊵ₗ m) ≫ (λₗ m).hom
        = (u ⊵ₗ (x ⊙ₗ m)) ≫ (𝟙_ C ⊴ₗ s) ≫ (λₗ m).hom := by
          rw [MonoidalLeftAction.action_exchange_assoc]
      _ = (u ⊵ₗ (x ⊙ₗ m)) ≫ (λₗ (x ⊙ₗ m)).hom ≫ s := by
          rw [MonoidalLeftAction.actionUnitIso_hom_naturality]
      _ = (u ⊵ₗ (x ⊙ₗ m)) ≫ (λₗ (x ⊙ₗ m)).hom ≫ e ≫ (m ⊴ᵣ w') ≫ (ρᵣ m).hom := by rw [hs]
      _ = (x ⊴ₗ e) ≫ (TensorCat.BimoduleCategory.middleAssocIso x m y).inv ≫ (s ⊵ᵣ y) ≫
            (m ⊴ᵣ w') ≫ (ρᵣ m).hom := by
          rw [reassoc_of% H]
      _ = (x ⊴ₗ e) ≫ (TensorCat.BimoduleCategory.middleAssocIso x m y).inv ≫
            ((x ⊙ₗ m) ⊴ᵣ w') ≫ (ρᵣ (x ⊙ₗ m)).hom ≫ s := by
          rw [← MonoidalRightAction.action_exchange_assoc,
            MonoidalRightAction.actionUnitIso_hom_naturality]
      _ = (x ⊴ₗ e) ≫ (x ⊴ₗ (m ⊴ᵣ w')) ≫ (x ⊴ₗ (ρᵣ m).hom) ≫ s := by
          rw [reassoc_of% (middleAssocIso_inv_actionHomRight x m w'),
            ← TensorCat.BimoduleCategory.triangle_right x m]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
      _ = (x ⊴ₗ s) ≫ s := by
          rw [hs]
          simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  have H3 : e ≫ (m ⊴ᵣ w') ≫ (ρᵣ m).hom = (u ⊵ₗ m) ≫ (λₗ m).hom := by
    rw [← hs]
    exact ((cancel_epi (x ⊴ₗ s)).1 H2).symm
  calc e = e ≫ (m ⊴ᵣ (w' ≫ w)) := by
        rw [hw, MonoidalRightAction.actionHomRight_id, Category.comp_id]
    _ = (e ≫ (m ⊴ᵣ w') ≫ (ρᵣ m).hom) ≫ (ρᵣ m).inv ≫ (m ⊴ᵣ w) := by
        simp only [MonoidalRightAction.actionHomRight_comp, Category.assoc,
          Iso.hom_inv_id_assoc]
    _ = (u ⊵ₗ m) ≫ (λₗ m).hom ≫ (ρᵣ m).inv ≫ (m ⊴ᵣ w) := by
        rw [H3, Category.assoc]

end PrTensorLemmas

namespace PrTensor

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D : CentralAlg A B}

namespace CentralAlg

/-- Left unitality of the central functor of a central algebra at the unit pair, on
underlying morphisms: `F (λ_𝟙) = δ_{𝟙,𝟙} ≫ (η ▷ F 𝟙) ≫ λ_{F 𝟙}`. -/
theorem map_leftUnitor_f (C : CentralAlg A B) :
    (C.functor.map (λ_ (𝟙_ (A.carrier × B.bop.carrier))).hom).f =
      (δ C.functor (𝟙_ (A.carrier × B.bop.carrier)) (𝟙_ (A.carrier × B.bop.carrier))).f ≫
        ((η C.functor).f ▷ (C.functor.obj (𝟙_ (A.carrier × B.bop.carrier))).1) ≫
          (λ_ (C.functor.obj (𝟙_ (A.carrier × B.bop.carrier))).1).hom :=
  congrArg Center.Hom.f (Functor.Monoidal.map_leftUnitor C.functor (𝟙_ (A.carrier × B.bop.carrier)))

end CentralAlg

namespace CenteredBimod

/-- The centered structure of a centered bimodule category at the unit pair is the composite
of the unit isomorphisms: `η_{𝟙,m}` is the counit `F_C (𝟙) ⟶ 𝟙` of the central functor of
`C` acting on `m`, the unit isomorphisms `𝟙 ⊙ₗ m ≅ m ≅ m ⊙ᵣ 𝟙` of the two actions, and `m`
acted on by the unit `𝟙 ⟶ F_D (𝟙)` of the central functor of `D`. -/
theorem centering_unit (M : CenteredBimod C D) (m : M.carrier) :
    (M.centering (𝟙_ (A.carrier × B.bop.carrier)) m).hom =
      ((η C.functor).f ⊵ₗ m) ≫ (λₗ m).hom ≫ (ρᵣ m).inv ≫ (m ⊴ᵣ (ε D.functor).f) := by
  have hw : (η D.functor).f ≫ (ε D.functor).f = 𝟙 _ := by
    rw [← Center.comp_f, Functor.Monoidal.η_ε]
    rfl
  have hw' : (ε D.functor).f ≫ (η D.functor).f = 𝟙 _ := by
    rw [← Center.comp_f, Functor.Monoidal.ε_η]
    rfl
  have hd : (δ C.functor (𝟙_ (A.carrier × B.bop.carrier)) (𝟙_ (A.carrier × B.bop.carrier))).f ≫
      (μ C.functor (𝟙_ (A.carrier × B.bop.carrier)) (𝟙_ (A.carrier × B.bop.carrier))).f =
        𝟙 _ := by
    rw [← Center.comp_f, Functor.Monoidal.δ_μ]
    rfl
  have hd' : (μ C.functor (𝟙_ (A.carrier × B.bop.carrier)) (𝟙_ (A.carrier × B.bop.carrier))).f ≫
      (δ C.functor (𝟙_ (A.carrier × B.bop.carrier)) (𝟙_ (A.carrier × B.bop.carrier))).f =
        𝟙 _ := by
    rw [← Center.comp_f, Functor.Monoidal.μ_δ]
    rfl
  have hμδ : (μ D.functor (𝟙_ (A.carrier × B.bop.carrier)) (𝟙_ (A.carrier × B.bop.carrier))).f ≫
      (δ D.functor (𝟙_ (A.carrier × B.bop.carrier)) (𝟙_ (A.carrier × B.bop.carrier))).f =
        𝟙 _ := by
    rw [← Center.comp_f, Functor.Monoidal.μ_δ]
    rfl
  have hg : (μ D.functor (𝟙_ (A.carrier × B.bop.carrier)) (𝟙_ (A.carrier × B.bop.carrier))).f ≫
      (D.functor.map (λ_ (𝟙_ (A.carrier × B.bop.carrier))).hom).f =
      ((η D.functor).f ▷ (D.functor.obj (𝟙_ (A.carrier × B.bop.carrier))).1) ≫
        (λ_ (D.functor.obj (𝟙_ (A.carrier × B.bop.carrier))).1).hom :=
    (congrArg ((μ D.functor (𝟙_ (A.carrier × B.bop.carrier))
        (𝟙_ (A.carrier × B.bop.carrier))).f ≫ ·) D.map_leftUnitor_f).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ ((η D.functor).f ▷ (D.functor.obj (𝟙_ (A.carrier × B.bop.carrier))).1) ≫
          (λ_ (D.functor.obj (𝟙_ (A.carrier × B.bop.carrier))).1).hom) hμδ).trans
            (Category.id_comp _)))
  have hn : ((C.functor.map (λ_ (𝟙_ (A.carrier × B.bop.carrier))).hom).f ⊵ₗ m) ≫
      (M.centering (𝟙_ (A.carrier × B.bop.carrier)) m).hom =
      (M.centering (𝟙_ (A.carrier × B.bop.carrier) ⊗ 𝟙_ (A.carrier × B.bop.carrier)) m).hom ≫
        (m ⊴ᵣ (D.functor.map (λ_ (𝟙_ (A.carrier × B.bop.carrier))).hom).f) := by
    simpa using M.centering_naturality (λ_ (𝟙_ (A.carrier × B.bop.carrier))).hom (𝟙 m)
  exact PrTensorLemmas.unit_composite_eq (η C.functor).f (η D.functor).f (ε D.functor).f hw hw'
    (M.centering (𝟙_ (A.carrier × B.bop.carrier)) m).hom
    (δ C.functor (𝟙_ (A.carrier × B.bop.carrier)) (𝟙_ (A.carrier × B.bop.carrier))).f
    (μ C.functor (𝟙_ (A.carrier × B.bop.carrier)) (𝟙_ (A.carrier × B.bop.carrier))).f hd hd'
    (C.functor.map (λ_ (𝟙_ (A.carrier × B.bop.carrier))).hom).f C.map_leftUnitor_f
    (μ D.functor (𝟙_ (A.carrier × B.bop.carrier)) (𝟙_ (A.carrier × B.bop.carrier))).f
    (D.functor.map (λ_ (𝟙_ (A.carrier × B.bop.carrier))).hom).f hg _
    (M.centering_tensor (𝟙_ (A.carrier × B.bop.carrier)) (𝟙_ (A.carrier × B.bop.carrier)) m) hn

end CenteredBimod

end PrTensor
