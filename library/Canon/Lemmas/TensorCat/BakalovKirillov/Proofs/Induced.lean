/-
What a modular functor determines of the ribbon structure which it induces.
-/
import Canon.Lemmas.FurtherTheory.SMoveTorus.HalfTurn.Holes
import Canon.Lemmas.TensorCat.BakalovKirillov.Category
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.FusionMoves

/-!
# The ribbon structure induced by a modular functor

The twist of a category of labels is fixed by the modular functor which induces it: a full turn
about a hole acts as the twist of its label.  A modular functor which induces the ribbon structure
of a fusion category is non-degenerate: every object which is not zero is the label of a hole of
some sphere whose space is not zero, as the other hole can get the dual label.

## Main results

* `TensorCat.BakalovKirillov.RibbonData.twist_eq`: the twist is determined by the modular functor.
* `TensorCat.BakalovKirillov.RibbonFunctor.exists_nontrivial`: non-degeneracy.
-/

universe v u

open CategoryTheory MonoidalCategory
open BordismB BordismB.ParametrizedSurface
open FurtherTheory.SMoveTorus

noncomputable section

namespace TensorCat.BakalovKirillov

/-- The full turn about the second hole of the sphere with three holes. -/
def turnMorphism : Morphism threeHoled threeHoled where
  perm := Equiv.refl _
  isotopyClass := Quot.mk _ ⟨holeTurn, isDiscHomeo_holeTurn⟩
  weight := 0

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism of the middle one of three labels acts on the middle letter. -/
theorem tensorWordMap_update (l : threeHoled.index → C) (g : l (1 : Fin 3) ⟶ l (1 : Fin 3)) :
    (tensorWordMap fun k => (Function.update (𝟙 l) (1 : Fin 3) g : l ⟶ l)
      (threeHoledStandard.order k)) = l (0 : Fin 3) ◁ (g ▷ (l (2 : Fin 3) ⊗ 𝟙_ C)) := by
  have h := BordismPresentation.ModularFunctor.tensorWordMap_three
    (fun k => (Function.update (𝟙 l) (1 : Fin 3) g : l ⟶ l) (threeHoledStandard.order k))
    (𝟙 (l (0 : Fin 3))) g (𝟙 (l (2 : Fin 3)))
    (congrArg Arrow.mk (Function.update_of_ne (by decide) _ _))
    (congrArg Arrow.mk (Function.update_self _ _ _))
    (congrArg Arrow.mk (Function.update_of_ne (by decide) _ _)) rfl rfl
  refine ((Category.id_comp _).symm.trans (h.trans (Category.comp_id _))).trans ?_
  rw [id_tensorHom_id, tensorHom_id, id_tensorHom]

variable [Preadditive C] [Linear ℂ C] [BraidedCategory C] {θ θ' : 𝟭 C ≅ 𝟭 C}

/-- The full turn about the second hole acts as the twist of its label. -/
theorem RibbonData.map_turnMorphism {F : ModularFunctor C} (D : RibbonData F θ)
    (l : threeHoled.index → C) (x : (F.space threeHoled).obj l) :
    F.map turnMorphism l x = (F.space threeHoled).map
      (Function.update (𝟙 l) (1 : Fin 3) (θ.hom.app (l (1 : Fin 3)))) x := by
  refine (D.sphereIso threeHoledStandard l).injective ?_
  rw [D.sphereIso_natural, tensorWordMap_update]
  exact (D.twist threeHoledStandard [l (0 : Fin 3)] (l (1 : Fin 3)) [l (2 : Fin 3)] turnMorphism
    holeTurn ⟨isDiscHomeo_holeTurn, rfl⟩ rfl isTurnAt_holeTurn l rfl rfl x).trans
    (congrArg (D.sphereIso threeHoledStandard l x ≫ ·)
      ((Category.id_comp _).trans (Category.comp_id _)))

variable [RightRigidCategory C]

/-- **The twist is determined by the modular functor** which induces it. -/
theorem RibbonData.twist_eq {F : ModularFunctor C} (D : RibbonData F θ) (D' : RibbonData F θ') :
    θ = θ' := by
  refine Iso.ext (NatTrans.ext (funext fun V => ?_))
  let l : threeHoled.index → C := (![𝟙_ C, V, Vᘁ] : Fin 3 → C)
  obtain ⟨x, hx⟩ := (D.sphereIso threeHoledStandard l).surjective
    (η_ V Vᘁ ≫ V ◁ (ρ_ Vᘁ).inv ≫ (λ_ _).inv)
  have h := congrArg (D.sphereIso threeHoledStandard l)
    ((D.map_turnMorphism l x).symm.trans (D'.map_turnMorphism l x))
  rw [D.sphereIso_natural, D.sphereIso_natural, tensorWordMap_update, tensorWordMap_update, hx] at h
  have h1 : ∀ g : V ⟶ V, ((η_ V Vᘁ ≫ V ◁ (ρ_ Vᘁ).inv ≫ (λ_ _).inv) ≫
      𝟙_ C ◁ (g ▷ (Vᘁ ⊗ 𝟙_ C))) ≫ (λ_ _).hom ≫ V ◁ (ρ_ Vᘁ).hom = η_ V Vᘁ ≫ g ▷ Vᘁ := fun g => by
    rw [id_whiskerLeft]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← whisker_exchange, whiskerLeft_inv_hom_assoc]
  have h2 : η_ V Vᘁ ≫ θ.hom.app V ▷ Vᘁ = η_ V Vᘁ ≫ θ'.hom.app V ▷ Vᘁ :=
    (h1 _).symm.trans ((congrArg (· ≫ (λ_ _).hom ≫ V ◁ (ρ_ Vᘁ).hom) h).trans (h1 _))
  have h3 := congrArg (tensorRightHomEquiv _ V _ _).symm h2
  rwa [tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight,
    tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight, Iso.cancel_iso_hom_left] at h3

/-- **Non-degeneracy**: an object which is not zero is the label of a hole of a sphere with two
holes whose space is not zero. -/
theorem RibbonFunctor.exists_nontrivial [IsFusion ℂ C] (F : RibbonFunctor θ)
    {S : ParametrizedSurface} (P : StandardSphere S 2) {V : C} (hV : 𝟙 V ≠ 0) :
    ∃ l : S.index → C, l (P.order 0) = V ∧ Nontrivial ((F.functor.space S).obj l) := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  refine ⟨fun i => if P.order.symm i = 0 then V else Vᘁ, by simp, ?_⟩
  have hw : (List.ofFn fun k => if P.order.symm (P.order k) = 0 then V else Vᘁ) = [V, Vᘁ] := by
    simp [List.ofFn_succ]
  have h0 : η_ V Vᘁ ≠ 0 := fun h => hV <| by
    have hz := ExactPairing.evaluation_coevaluation (X := V) (Y := Vᘁ)
    rw [h, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp] at hz
    have h2 := congrArg (fun f => (λ_ V).inv ≫ f ≫ (ρ_ V).hom) hz
    simpa using h2.symm
  have h1 : Nontrivial (𝟙_ C ⟶ tensorWord [V, Vᘁ]) :=
    ⟨⟨η_ V Vᘁ ≫ V ◁ (ρ_ Vᘁ).inv, 0, fun h => h0 ?_⟩⟩
  · rw [← hw] at h1
    exact (F.data.sphereIso P _).toEquiv.nontrivial
  · have h3 : (η_ V Vᘁ ≫ V ◁ (ρ_ Vᘁ).inv) ≫ V ◁ (ρ_ Vᘁ).hom = η_ V Vᘁ := by
      rw [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
    rw [← h3]
    exact (congrArg (fun f => f ≫ V ◁ (ρ_ Vᘁ).hom) h).trans Limits.zero_comp

end TensorCat.BakalovKirillov
