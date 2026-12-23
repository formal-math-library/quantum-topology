import Canon.Models.FurtherTheory.SetCentres.FinalSections
import Canon.Models.FurtherTheory.SetCentres.PairMaps

/-!
# Centres in sets act by all maps

## Main results

* `FurtherTheory.SetCentres.isCentre_of_actsByAll`: an action on an algebra over the little
  `0`-cubes in sets is a centre when the algebra part acts on the set of the algebra by all maps.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  ChainFactorization FactorizationHomology

noncomputable section

namespace FurtherTheory.SetCentres

variable {B B' : (FunTensor (cubeFamilies.proj.{1} 0) TypeProd.proj : SSet.{1}) _⦋0⦌}

/-- An action in sets as a map of two variables, families of colours and families of points. -/
def pairing (F : (algebraActions (cubeFamilies.proj.{1} 0) TypeProd.proj B : SSet.{1}) _⦋0⦌) :
    nerve ModuleFamily.{1} ⊗ nerve (RectFam.{1} 0) ⟶ nerve TypeProd :=
  nerve ModuleFamily.{1} ◁ rectNerve 0 ≫ (homVertexEquiv _ (nerve TypeProd)).symm F.1

variable (F : (algebraActions (cubeFamilies.proj.{1} 0) TypeProd.proj B : SSet.{1}) _⦋0⦌)

/-- An action lies over the smash product. -/
theorem action_comp_proj : (homVertexEquiv _ (nerve TypeProd)).symm F.1 ≫ TypeProd.proj =
    smashProj moduleEnvelope (cubeFamilies.proj.{1} 0) := by
  rw [← homVertexEquiv_symm_map_app, (vertex_mem_fibre_iff _ _ _).1 F.2.1.1, Equiv.symm_apply_apply]

/-- An action is the algebra at the module colour. -/
theorem moduleInclusion_action : moduleInclusion (cubeFamilies.{1} 0 : SSet.{1}) ≫
    (homVertexEquiv _ (nerve TypeProd)).symm F.1 =
      (homVertexEquiv _ (nerve TypeProd)).symm B.1 := by
  rw [← homVertexEquiv_symm_pre_app, (vertex_mem_fibre_iff _ _ _).1 F.2.2]

/-- An action is symmetric monoidal in each variable. -/
theorem isPairing_pairing : IsPairing (pairing F) where
  over := by
    rw [pairing, Category.assoc, action_comp_proj, ← rectNerve_comp_proj 0]
    rfl
  coCartesian f _ _ g hf hg := (vertex_mem_fullSubcomplex_iff _).1 F.2.1.2 _ _ hf hg

/-- The restriction of an action to the module colour. -/
theorem moduleInclusion_pairing : moduleInclusion (nerve (RectFam.{1} 0)) ≫ pairing F =
    rectNerve 0 ≫ (homVertexEquiv _ (nerve TypeProd)).symm B.1 := by
  rw [← moduleInclusion_action F]
  rfl

/-- An action on an algebra over the little `0`-cubes in sets whose algebra part acts by all maps
of the set of the algebra is a centre. -/
theorem isCentre_of_actsByAll (h : ActsByAll (colours (pairing F) onePoint ⋙ total)) :
    IsCentre (cubeFamilies.proj.{1} 0) TypeProd.proj B F := by
  have := isIso_rectNerve_zero.{1}
  let r : nerve ModuleFamily.{1} ⊗ nerve (RectFam.{1} 0) ≅
      nerve ModuleFamily.{1} ⊗ (cubeFamilies.{1} 0 : SSet.{1}) :=
    whiskerLeftIso (nerve ModuleFamily.{1}) (asIso (rectNerve.{1} 0))
  have hr : moduleInclusion (nerve (RectFam.{1} 0)) ≫ r.hom =
      rectNerve 0 ≫ moduleInclusion (cubeFamilies.{1} 0 : SSet.{1}) := rfl
  have hr' : inv (rectNerve.{1} 0) ≫ moduleInclusion (nerve (RectFam.{1} 0)) =
      moduleInclusion (cubeFamilies.{1} 0 : SSet.{1}) ≫ r.inv := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, ← hr, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine isCentre_of_existsUnique F fun F' => ?_
  have hF := isPairing_pairing F
  have hF' := isPairing_pairing F'
  obtain ⟨H, h₀, h₁, hH, hm⟩ := exists_pairing_map hF' hF
    ((moduleInclusion_pairing F').trans (moduleInclusion_pairing F).symm) h
  have key : ∀ F : (algebraActions (cubeFamilies.proj.{1} 0) TypeProd.proj B : SSet.{1}) _⦋0⦌,
      r.inv ≫ pairing F = (homVertexEquiv _ (nerve TypeProd)).symm F.1 := fun F =>
    (Iso.inv_comp_eq r).2 rfl
  refine ⟨r.inv ▷ Δ[1] ≫ H, ⟨⟨?_, ?_⟩, ?_, ?_⟩, fun H' hH' => ?_⟩
  · rw [ι₀_comp_assoc, h₀, key]
  · rw [ι₁_comp_assoc, h₁, key]
  · rw [Category.assoc, hH, whiskerRight_fst_assoc, ← Category.assoc r.inv, key, action_comp_proj]
  · rw [← comp_whiskerRight_assoc, ← hr', comp_whiskerRight_assoc, hm, whiskerRight_fst_assoc,
      moduleInclusion_pairing, IsIso.inv_hom_id_assoc]
  · obtain ⟨⟨e₀, e₁⟩, eq, em⟩ := hH'
    have : H = r.hom ▷ Δ[1] ≫ H' := by
      refine pairing_map_unique hF' hF h h₀ h₁ ?_ ?_ hH ?_ hm ?_
      · rw [ι₀_comp_assoc, e₀]
        rfl
      · rw [ι₁_comp_assoc, e₁]
        rfl
      · rw [Category.assoc, eq, whiskerRight_fst_assoc, pairing, Category.assoc, action_comp_proj]
        rfl
      · rw [← comp_whiskerRight_assoc, hr, comp_whiskerRight_assoc, em, whiskerRight_fst_assoc,
          moduleInclusion_pairing]
    rw [this, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

end FurtherTheory.SetCentres

end
