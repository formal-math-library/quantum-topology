/-
A side between unit loops under the operator of a loop.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.DartPairs
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.LoopOff

/-!
# A side between unit loops

Where both ends of a side have unit loops and its morphism is the one off the loop, the map of
the side is read through the strand itself.

## Main results

* `ShortProofs.TuraevViroExtended.legMap_offLoop`: a side whose loops are units is kept.
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet TensorNetwork

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  (o : StringNet.Orientation M) (a : V → C) {X X' : E → C}

open Classical in
/-- A side with unit loops at both ends, read through the strand itself, is unchanged. -/
theorem legMap_offLoop (β : ∀ e, loopColour o a X e ⟶ X' e)
    (γ : ∀ e, X' e ⟶ loopColour o a X e) {d : D} (hX : X (M.edge d) = X' (M.edge d))
    (hβ : β (M.edge d) = offLoopHom o a X X' (M.edge d))
    (hγ : γ (M.edge d) = offLoopInv o a X X' (M.edge d))
    (hH : a (M.vert d) = 𝟙_ C) (hT : a (M.vert ((M.rot⁻¹ * M.flip) d)) = 𝟙_ C)
    (e : leg M o X d = leg M o X' d) :
    legMap o a β γ d = (endLoopIso hH hT _ ≪≫ ρ_ _).hom ≫ eqToHom e := by
  have hend : ∀ {H T : C} (h₁ : H = 𝟙_ C) (h₂ : T = 𝟙_ C) (Z : C),
      (endLoopIso h₁ h₂ Z ≪≫ ρ_ Z).hom =
        eqToHom (by subst h₁ h₂; rfl) ≫ (unitLegIso C Z).inv := by
    rintro H T rfl rfl Z
    simp [endLoopIso, unitColourIso, unitLegIso]
  rw [hend hH hT, Category.assoc]
  cases hd : o.1 d with
  | true =>
    have hoff : IsOffLoop o a X X' (M.edge d) := by
      refine ⟨?_, ?_, hX⟩ <;> rw [posDart_edge_of_pos M o hd] <;> assumption
    have hleg : ∀ Z : E → C, leg M o Z d = Z (M.edge d) := fun Z => by simp [leg, hd, signed]
    rw [legMap_of_true o a β γ hd (by rw [loopColour, posDart_edge_of_pos M o hd, hleg])
      (hleg X').symm, hβ, offLoopHom, dif_pos hoff]
    exact chain_true (hleg X).symm _ _ _ _ _ _
  | false =>
    have hoff : IsOffLoop o a X X' (M.edge d) := by
      refine ⟨?_, ?_, hX⟩ <;> rw [posDart_edge_of_neg M o hd]
      exacts [(congrArg a (vert_flip_eq_vert_next M d)).trans hT,
        (congrArg a (vert_next_flip M d)).trans hH]
    have hleg : ∀ Z : E → C, leg M o Z d = ((Z (M.edge d))ᘁ : C) := fun Z => by
      simp [leg, hd, signed]
    rw [legMap_of_false o a β γ hd (by rw [hleg])
      (by rw [loopColour, posDart_edge_of_neg M o hd, vert_next_flip, vert_flip_eq_vert_next])
      (hleg X').symm, hγ, offLoopInv, dif_pos hoff]
    exact chain_false hH hT (hleg X).symm _ _ _ _ _ _ _
where
  chain_true {P Q Z Z' W B : C} (hz : Z = Z') (e₁ : P = Q) (p : Q = (unitDual C ⊗ Z) ⊗ 𝟙_ C)
      (h : Z = B) (e₂ : B = W) (p' : P = (unitDual C ⊗ Z') ⊗ 𝟙_ C) (e' : Z' = W) :
      eqToHom e₁ ≫ (eqToHom p ≫ (unitLegIso C Z).inv ≫ eqToHom h) ≫ eqToHom e₂ =
        eqToHom p' ≫ (unitLegIso C Z').inv ≫ eqToHom e' := by
    subst hz e₁ p h e₂
    simp
  chain_false {T H P Z Z₁ Y W L : C} (hT : T = 𝟙_ C) (hH : H = 𝟙_ C) (hz : (Zᘁ : C) = Z₁)
      (e₁ : P = ((Tᘁ : C) ⊗ (Zᘁ : C)) ⊗ H) (h : Y = Z) (p : (unitDual C ⊗ Z) ⊗ 𝟙_ C = L)
      (e₂ : L = ((Hᘁ : C) ⊗ Z) ⊗ T) (e₃ : (Yᘁ : C) = W)
      (p' : P = (unitDual C ⊗ Z₁) ⊗ 𝟙_ C) (e' : Z₁ = W) :
      eqToHom e₁ ≫ negConv T Z H ≫
          ((eqToHom h ≫ (unitLegIso C Z).hom ≫ eqToHom p) ≫ eqToHom e₂)ᘁ ≫ eqToHom e₃ =
        eqToHom p' ≫ (unitLegIso C Z₁).inv ≫ eqToHom e' := by
    subst hT hH hz e₁ h p e₃
    have hn : negConv (𝟙_ C) Y (𝟙_ C) ≫ ((unitLegIso C Y).hom)ᘁ = (unitLegIso C (Yᘁ : C)).inv := by
      rw [← Iso.inv_hom_id_assoc (unitLegIso C (Yᘁ : C)) (negConv (𝟙_ C) Y (𝟙_ C)),
        unitLegIso_hom_comp_negConv, Category.assoc, ← comp_rightAdjointMate, Iso.hom_inv_id,
        rightAdjointMate_id]
      exact Category.comp_id _
    simpa using hn

end ShortProofs.TuraevViroExtended
