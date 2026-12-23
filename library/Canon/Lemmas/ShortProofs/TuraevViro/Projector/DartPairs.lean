/-
Dual pairs on an edge at which one loop ends.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.StrandPairs
import Canon.Lemmas.StringNet.CylinderCells

/-!
# Dual pairs on an edge at one loop

On an edge of a cell decomposition with the loop `κ` at one end and the unit loop at the other,
a dual pair between the leg of the dart towards the loop, tensored with `κ`, and the new leg
gives a dual pair on the edge.  At the dart towards the loop it acts as the given member, at the
opposite dart as the mate of its partner.

## Main definitions

* `ShortProofs.TuraevViroExtended.legMap`: the action on the leg of a dart with loops.

## Main results

* `ShortProofs.TuraevViroExtended.exists_dartPair_end`, `exists_dartPair_start`: the pairs.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet TensorNetwork StateSum

section LegMap

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M) (a : V → C)
  {X X' : E → C}

/-- The action of morphisms on the strands at a leg with loops. -/
def legMap (β : ∀ e, loopColour o a X e ⟶ X' e) (γ : ∀ e, X' e ⟶ loopColour o a X e) (d : D) :
    (((a (M.vert d))ᘁ : C) ⊗ leg M o X d) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⟶ leg M o X' d :=
  loopConv o a X d ≫ signedMap (o.1 d) (β (M.edge d)) (γ (M.edge d))

variable (β : ∀ e, loopColour o a X e ⟶ X' e) (γ : ∀ e, X' e ⟶ loopColour o a X e)

/-- The action at a dart along the direction of its edge. -/
theorem legMap_of_true {d : D} (h : o.1 d = true)
    (e₁ : ((((a (M.vert d))ᘁ : C) ⊗ leg M o X d) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)) : C) =
      loopColour o a X (M.edge d))
    (e₂ : X' (M.edge d) = leg M o X' d) :
    legMap o a β γ d = eqToHom e₁ ≫ β (M.edge d) ≫ eqToHom e₂ := by
  have key : ∀ (s : Bool) (hs : o.1 d = s), s = true → ∀ e₁ e₂,
      loopConvAux o a X d s hs ≫ signedMap s (β (M.edge d)) (γ (M.edge d)) =
        eqToHom e₁ ≫ β (M.edge d) ≫ eqToHom e₂ := by
    rintro s hs rfl e₁ e₂
    show eqToHom e₁ ≫ β _ = eqToHom e₁ ≫ β _ ≫ 𝟙 _
    rw [Category.comp_id]
  exact key _ rfl h _ _

/-- The action at a dart against the direction of its edge. -/
theorem legMap_of_false {d : D} (h : o.1 d = false)
    (e₁ : ((((a (M.vert d))ᘁ : C) ⊗ leg M o X d) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)) : C) =
      (((a (M.vert d))ᘁ : C) ⊗ ((X (M.edge d))ᘁ : C)) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)))
    (e₂ : ((((a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ : C) ⊗ X (M.edge d)) ⊗ a (M.vert d) : C) =
      loopColour o a X (M.edge d))
    (e₃ : ((X' (M.edge d))ᘁ : C) = leg M o X' d) :
    legMap o a β γ d = eqToHom e₁ ≫ negConv (a (M.vert d)) (X (M.edge d))
        (a (M.vert ((M.rot⁻¹ * M.flip) d))) ≫
      (γ (M.edge d) ≫ eqToHom e₂.symm)ᘁ ≫ eqToHom e₃ := by
  have key : ∀ (s : Bool) (hs : o.1 d = s), s = false → ∀ e₁ e₃,
      loopConvAux o a X d s hs ≫ signedMap s (β (M.edge d)) (γ (M.edge d)) =
        eqToHom e₁ ≫ negConv (a (M.vert d)) (X (M.edge d))
            (a (M.vert ((M.rot⁻¹ * M.flip) d))) ≫
          (γ (M.edge d) ≫ eqToHom e₂.symm)ᘁ ≫ eqToHom e₃ := by
    rintro s hs rfl e₁ e₃
    show (negConv _ _ _ ≫ eqToHom _) ≫ rightAdjointMate (γ (M.edge d)) =
      𝟙 _ ≫ negConv _ _ _ ≫ rightAdjointMate (γ (M.edge d) ≫ eqToHom e₂.symm) ≫ 𝟙 _
    have hcast : ∀ {A B : C} (hAB : A = B) (h' : (Aᘁ : C) = (Bᘁ : C)),
        eqToHom h' = (eqToHom hAB.symm)ᘁ := by
      rintro A B rfl h'
      simp
    simp only [Category.id_comp, Category.assoc, Category.comp_id, comp_rightAdjointMate]
    exact congrArg (fun t => _ ≫ t ≫ rightAdjointMate (γ (M.edge d))) (hcast e₂ _)
  exact key _ rfl h _ _

end LegMap

section Pairs

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M) (a : V → C)
  {X X' : E → C} {κ Xs Xd Xs' Xd' : C} {d : D} {ι : Type*} [Fintype ι]

omit [IsAlgClosed k] in
/-- A dual pair along an equality of the sources. -/
theorem isDualPair_eqToHom {L L' Y : C} (e : L = L') {b : ι → (L ⟶ Y)} {b' : ι → (Y ⟶ L)}
    (h : IsDualPair (tracePairing (scalarTraceForm k) L Y) b b') :
    IsDualPair (tracePairing (scalarTraceForm k) L' Y) (fun i => eqToHom e.symm ≫ b i)
      (fun i => b' i ≫ eqToHom e) := by
  subst e
  simpa using h

omit [IsAlgClosed k] in
/-- The loop at the end of the direction of the edge. -/
theorem exists_dartPair_end (hd : o.1 d = true) (hH : a (M.vert d) = 𝟙_ C)
    (hT : a (M.vert ((M.rot⁻¹ * M.flip) d)) = κ)
    (h₁ : X (M.edge d) = Xs) (h₂ : ((X (M.edge d))ᘁ : C) = Xd)
    (h₁' : X' (M.edge d) = Xs') (h₂' : ((X' (M.edge d))ᘁ : C) = Xd')
    (g₁ : leg M o X d = Xs) (g₂ : leg M o X (M.flip d) = Xd)
    (g₁' : Xs' = leg M o X' d) (g₂' : Xd' = leg M o X' (M.flip d))
    (hH' : a (M.vert (M.flip d)) = κ)
    (hT' : a (M.vert ((M.rot⁻¹ * M.flip) (M.flip d))) = 𝟙_ C)
    (inj : ι → (Xs ⊗ κ ⟶ Xs')) (proj : ι → (Xs' ⟶ Xs ⊗ κ))
    (h : IsDualPair (tracePairing (scalarTraceForm k) (Xs ⊗ κ) Xs') inj proj) :
    ∃ (b : ι → (loopColour o a X (M.edge d) ⟶ X' (M.edge d)))
      (b' : ι → (X' (M.edge d) ⟶ loopColour o a X (M.edge d))),
      IsDualPair (tracePairing (scalarTraceForm k) (loopColour o a X (M.edge d)) (X' (M.edge d)))
        b b' ∧ ∀ i, ∀ β γ, β (M.edge d) = b i → γ (M.edge d) = b' i →
          legMap o a β γ d = (endLoopIso hH hT (leg M o X d)).hom ≫ eqToHom g₁ ▷ κ ≫ inj i ≫
            eqToHom g₁' ∧
          ∃ m : (κᘁ : C) ⊗ Xd ⟶ Xd',
            legMap o a β γ (M.flip d) = (startLoopIso hH' hT' (leg M o X (M.flip d))).hom ≫
              (κᘁ : C) ◁ eqToHom g₂ ≫ m ≫ eqToHom g₂' ∧
            nestCorner (η_ (X (M.edge d)) ((X (M.edge d))ᘁ : C) ≫
                (eqToHom h₁ ⊗ₘ eqToHom h₂)) (η_ κ (κᘁ : C)) ≫ (Xs ⊗ κ) ◁ m =
              (η_ (X' (M.edge d)) ((X' (M.edge d))ᘁ : C) ≫ (eqToHom h₁' ⊗ₘ eqToHom h₂')) ≫
                proj i ▷ Xd' := by
  subst h₁ h₂ h₁' h₂'
  obtain ⟨b, b', hb, hbi⟩ := exists_endPair k hH hT inj proj h
  have eLC : ((((a (M.vert d))ᘁ : C) ⊗ X (M.edge d)) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)) : C) =
      loopColour o a X (M.edge d) := by
    rw [loopColour, posDart_edge_of_pos M o hd]
  refine ⟨fun i => eqToHom eLC.symm ≫ b i, fun i => b' i ≫ eqToHom eLC, ?_, ?_⟩
  · exact isDualPair_eqToHom k eLC hb
  intro i β γ hβ hγ
  obtain ⟨hbi, m, hm, hnest⟩ := hbi i
  refine ⟨?_, m, ?_, ?_⟩
  · rw [legMap_of_true o a β γ hd (by simp only [leg, hd, signed]; exact eLC) g₁', hβ]
    simp only [hbi]
    simp only [Category.assoc, eqToHom_trans_assoc]
    clear hm
    have hnat : ∀ {Z Z' : C} (e : Z' = Z) (e' : (((a (M.vert d))ᘁ : C) ⊗ Z') ⊗
        a (M.vert ((M.rot⁻¹ * M.flip) d)) =
        ((((a (M.vert d))ᘁ : C) ⊗ Z) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)) : C)),
        eqToHom e' ≫ (endLoopIso hH hT Z).hom =
          (endLoopIso hH hT Z').hom ≫ eqToHom e ▷ κ := by
      rintro Z Z' rfl e'
      rw [eqToHom_refl _ e']; simp
    rw [← Category.assoc (eqToHom _) (endLoopIso hH hT _).hom, hnat g₁, Category.assoc]
  · have hfd : o.1 (M.flip d) = false := by rw [o.2, hd]; rfl
    have hcore : ∀ (e : E) (he : e = M.edge d) {T' H' : C}
        (eT : T' = a (M.vert ((M.rot⁻¹ * M.flip) d))) (eH : H' = a (M.vert d))
        (h₁ : T' = κ) (h₂ : H' = 𝟙_ C) (eL : loopColour o a X e = ((H'ᘁ : C) ⊗ X e) ⊗ T')
        {L L' : C} (l₁ : L = ((X e)ᘁ : C)) (l₂ : L = ((X (M.edge d))ᘁ : C))
        (l₃ : ((X' e)ᘁ : C) = L') (l₄ : ((X' (M.edge d))ᘁ : C) = L')
        (l₅ : (((T'ᘁ : C) ⊗ L) ⊗ H' : C) = ((T'ᘁ : C) ⊗ ((X e)ᘁ : C)) ⊗ H'),
        eqToHom l₅ ≫ negConv T' (X e) H' ≫ (γ e ≫ eqToHom eL)ᘁ ≫ eqToHom l₃ =
          (startLoopIso h₁ h₂ L).hom ≫ (κᘁ : C) ◁ eqToHom l₂ ≫ m ≫ eqToHom l₄ := by
      intro e he T' H' eT eH h₁ h₂ eL L L' l₁ l₂ l₃ l₄ l₅
      subst he eT eH l₁ l₃
      rw [hγ, Category.assoc, eqToHom_trans, eqToHom_refl]
      simp only [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.id_comp,
        Category.comp_id]
      exact hm
    have hedge : M.edge (M.flip d) = M.edge d := M.edge_flip_eq d
    have eLC' : loopColour o a X (M.edge (M.flip d)) =
        (((a (M.vert ((M.rot⁻¹ * M.flip) (M.flip d))))ᘁ : C) ⊗ X (M.edge (M.flip d))) ⊗
          a (M.vert (M.flip d)) := by
      rw [hedge, ← eLC, vert_next_flip, vert_flip_eq_vert_next]
    rw [legMap_of_false o a β γ hfd (by simp [leg, hfd, signed]) eLC'.symm
      (by simp [leg, hfd, signed])]
    exact hcore _ hedge (congrArg a (vert_flip_eq_vert_next M d))
      (congrArg a (vert_next_flip M d)) hH' hT' _ (by simp [leg, hfd, signed]) g₂ _ g₂' _
  · simpa using hnest

omit [IsAlgClosed k] in
/-- The loop at the start of the direction of the edge. -/
theorem exists_dartPair_start [IsSpherical C] [IsFusion k C] (hd : o.1 d = true)
    (hH : a (M.vert d) = κ) (hT : a (M.vert ((M.rot⁻¹ * M.flip) d)) = 𝟙_ C)
    (h₁ : ((X (M.edge d))ᘁ : C) = Xs) (h₂ : X (M.edge d) = Xd)
    (h₁' : ((X' (M.edge d))ᘁ : C) = Xs') (h₂' : X' (M.edge d) = Xd')
    (g₁ : leg M o X (M.flip d) = Xs) (g₂ : leg M o X d = Xd)
    (g₁' : Xs' = leg M o X' (M.flip d)) (g₂' : Xd' = leg M o X' d)
    (hH' : a (M.vert (M.flip d)) = 𝟙_ C)
    (hT' : a (M.vert ((M.rot⁻¹ * M.flip) (M.flip d))) = κ)
    (inj : ι → (Xs ⊗ κ ⟶ Xs')) (proj : ι → (Xs' ⟶ Xs ⊗ κ))
    (h : IsDualPair (tracePairing (scalarTraceForm k) (Xs ⊗ κ) Xs') inj proj) :
    ∃ (b : ι → (loopColour o a X (M.edge d) ⟶ X' (M.edge d)))
      (b' : ι → (X' (M.edge d) ⟶ loopColour o a X (M.edge d))),
      IsDualPair (tracePairing (scalarTraceForm k) (loopColour o a X (M.edge d)) (X' (M.edge d)))
        b b' ∧ ∀ i, ∀ β γ, β (M.edge d) = b i → γ (M.edge d) = b' i →
          legMap o a β γ (M.flip d) = (endLoopIso hH' hT' (leg M o X (M.flip d))).hom ≫
            eqToHom g₁ ▷ κ ≫ inj i ≫ eqToHom g₁' ∧
          ∃ m : (κᘁ : C) ⊗ Xd ⟶ Xd',
            legMap o a β γ d = (startLoopIso hH hT (leg M o X d)).hom ≫
              (κᘁ : C) ◁ eqToHom g₂ ≫ m ≫ eqToHom g₂' ∧
            nestCorner (pivotalCoevaluation (X (M.edge d)) ≫
                (eqToHom h₁ ⊗ₘ eqToHom h₂)) (η_ κ (κᘁ : C)) ≫ (Xs ⊗ κ) ◁ m =
              (pivotalCoevaluation (X' (M.edge d)) ≫ (eqToHom h₁' ⊗ₘ eqToHom h₂')) ≫
                proj i ▷ Xd' := by
  subst h₁ h₂ h₁' h₂'
  obtain ⟨b, b', hb, hbi⟩ := exists_startPair k hH hT inj proj h
  have eLC : ((((a (M.vert d))ᘁ : C) ⊗ X (M.edge d)) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)) : C) =
      loopColour o a X (M.edge d) := by
    rw [loopColour, posDart_edge_of_pos M o hd]
  refine ⟨fun i => eqToHom eLC.symm ≫ b i, fun i => b' i ≫ eqToHom eLC, ?_, ?_⟩
  · exact isDualPair_eqToHom k eLC hb
  intro i β γ hβ hγ
  obtain ⟨hinj, m, hbi, hnest⟩ := hbi i
  refine ⟨?_, m, ?_, ?_⟩
  · have hfd : o.1 (M.flip d) = false := by rw [o.2, hd]; rfl
    have hcore : ∀ (e : E) (he : e = M.edge d) {T' H' : C}
        (eT : T' = a (M.vert ((M.rot⁻¹ * M.flip) d))) (eH : H' = a (M.vert d))
        (h₁ : T' = 𝟙_ C) (h₂ : H' = κ) (eL : loopColour o a X e = ((H'ᘁ : C) ⊗ X e) ⊗ T')
        {L L' : C} (l₁ : L = ((X e)ᘁ : C)) (l₂ : L = ((X (M.edge d))ᘁ : C))
        (l₃ : ((X' e)ᘁ : C) = L') (l₄ : ((X' (M.edge d))ᘁ : C) = L')
        (l₅ : (((T'ᘁ : C) ⊗ L) ⊗ H' : C) = ((T'ᘁ : C) ⊗ ((X e)ᘁ : C)) ⊗ H'),
        eqToHom l₅ ≫ negConv T' (X e) H' ≫ (γ e ≫ eqToHom eL)ᘁ ≫ eqToHom l₃ =
          (endLoopIso h₁ h₂ L).hom ≫ eqToHom l₂ ▷ κ ≫ inj i ≫ eqToHom l₄ := by
      intro e he T' H' eT eH h₁ h₂ eL L L' l₁ l₂ l₃ l₄ l₅
      subst he eT eH l₁ l₃
      rw [hγ, Category.assoc, eqToHom_trans, eqToHom_refl]
      simp only [eqToHom_refl, id_whiskerRight, Category.id_comp, Category.comp_id]
      exact hinj
    have hedge : M.edge (M.flip d) = M.edge d := M.edge_flip_eq d
    have eLC' : loopColour o a X (M.edge (M.flip d)) =
        (((a (M.vert ((M.rot⁻¹ * M.flip) (M.flip d))))ᘁ : C) ⊗ X (M.edge (M.flip d))) ⊗
          a (M.vert (M.flip d)) := by
      rw [hedge, ← eLC, vert_next_flip, vert_flip_eq_vert_next]
    rw [legMap_of_false o a β γ hfd (by simp [leg, hfd, signed]) eLC'.symm
      (by simp [leg, hfd, signed])]
    exact hcore _ hedge (congrArg a (vert_flip_eq_vert_next M d))
      (congrArg a (vert_next_flip M d)) hH' hT' _ (by simp [leg, hfd, signed]) g₁ _ g₁' _
  · rw [legMap_of_true o a β γ hd (by simp only [leg, hd, signed]; exact eLC) g₂', hβ]
    simp only [hbi]
    simp only [Category.assoc, eqToHom_trans_assoc]
    have hnat : ∀ {Z Z' : C} (e : Z' = Z) (e' : (((a (M.vert d))ᘁ : C) ⊗ Z') ⊗
        a (M.vert ((M.rot⁻¹ * M.flip) d)) =
        ((((a (M.vert d))ᘁ : C) ⊗ Z) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)) : C)),
        eqToHom e' ≫ (startLoopIso hH hT Z).hom =
          (startLoopIso hH hT Z').hom ≫ (κᘁ : C) ◁ eqToHom e := by
      rintro Z Z' rfl e'
      rw [eqToHom_refl _ e']; simp
    rw [← Category.assoc (eqToHom _) (startLoopIso hH hT _).hom, hnat g₂, Category.assoc]
  · simpa using hnest

end Pairs

end ShortProofs.TuraevViroExtended
