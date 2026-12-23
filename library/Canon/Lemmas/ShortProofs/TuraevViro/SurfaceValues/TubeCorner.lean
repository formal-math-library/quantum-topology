/-
The dressed vertex of the tube between two embedded discs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TubeInsertion
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TubeLoops
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TubeThread
import Canon.Lemmas.StringNet.EdgeLoops

/-!
# The loops through the sides of a tube

The loops around the vertices, threaded through the sides of the tube, are the loops threaded
through the sides of the two discs joined across the new edge.

## Main results

* `vert_step_inl`: the end of an old side in the decomposition with the tube.
* `cornerDress_tubeMap`: the dressed vertex of the tube.
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous StringNet CombinatorialMapB Function

/-- The morphisms on the two legs after the loops are those of `mergedClose`. -/
theorem close_tube_comp_eq_mergedClose {C : Type*} [Category C] [MonoidalCategory C] {P Q S P₂ : C}
    [ExactPairing Q P] [ExactPairing S P₂] {A A' B B' K K' J J' : C} (cl₁ : 𝟙_ C ⟶ P ⊗ Q)
    (tA : P ⊗ A ⟶ A' ⊗ P) (tB : P₂ ⊗ B ⟶ B' ⊗ P₂) (θ : (P ⊗ K) ⊗ S ⟶ J)
    (θ' : (P₂ ⊗ K') ⊗ Q ⟶ J') (F : 𝟙_ C ⟶ A ⊗ (K ⊗ (B ⊗ K'))) :
    close cl₁ (ε_ Q P) ((ρ_ P).inv ≫ P ◁ F ≫
          joinThread tA (𝟙 _) (P ◁ K ◁ B ◁ (ρ_ K').inv ≫
            threadStep (η_ S P₂) (joinThread tB (𝟙 _)
              (threadStep (η_ Q P) ((ρ_ P).hom ≫ (λ_ P).inv))) ≫
            (((P ⊗ K) ⊗ S) ◁ B' ◁ (ρ_ ((P₂ ⊗ K') ⊗ Q)).hom) ▷ P)) ≫
        A' ◁ (θ ⊗ₘ B' ◁ θ') =
      mergedClose cl₁ tA tB θ θ' F := by
  have h : (P ◁ K ◁ B ◁ (ρ_ K').inv ≫
            threadStep (η_ S P₂) (joinThread tB (𝟙 _)
              (threadStep (η_ Q P) ((ρ_ P).hom ≫ (λ_ P).inv))) ≫
            (((P ⊗ K) ⊗ S) ◁ B' ◁ (ρ_ ((P₂ ⊗ K') ⊗ Q)).hom) ▷ P) ≫
          ((θ ⊗ₘ B' ◁ θ') ⊗ₘ 𝟙 P) = tubeTail tB θ θ' := by
    dsimp only [tubeTail]
    rw [tensorHom_id, Category.assoc, Category.assoc, ← comp_whiskerRight,
      whiskerLeft_comp_tensorHom', ← MonoidalCategory.whiskerLeft_comp]
  dsimp only [mergedClose]
  rw [← h, joinThread_comp, tensorHom_id, ← close_comp_whiskerRight]
  simp only [Category.assoc]

section Words

variable {C : Type*} [Category C] [MonoidalCategory C] {ι : Type*}

/-- The morphisms on two words and two legs, for equal objects. -/
theorem eqToHom_comp_tensorHom_four {X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ U₁ U₂ U₃ U₄ W₁ W₂ W₃ W₄ : C}
    (e₁ : X₁ = U₁) (e₂ : X₂ = U₂) (e₃ : X₃ = U₃) (e₄ : X₄ = U₄) (d₁ : W₁ = Y₁) (d₂ : W₂ = Y₂)
    (d₃ : W₃ = Y₃) (d₄ : W₄ = Y₄) (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) (f₄ : X₄ ⟶ Y₄)
    (g₁ : U₁ ⟶ W₁) (g₂ : U₂ ⟶ W₂) (g₃ : U₃ ⟶ W₃) (g₄ : U₄ ⟶ W₄)
    (h₁ : f₁ = eqToHom e₁ ≫ g₁ ≫ eqToHom d₁) (h₂ : f₂ = eqToHom e₂ ≫ g₂ ≫ eqToHom d₂)
    (h₃ : f₃ = eqToHom e₃ ≫ g₃ ≫ eqToHom d₃) (h₄ : f₄ = eqToHom e₄ ≫ g₄ ≫ eqToHom d₄)
    (he : U₁ ⊗ (U₂ ⊗ (U₃ ⊗ U₄)) = X₁ ⊗ (X₂ ⊗ (X₃ ⊗ X₄))) :
    eqToHom he ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ (f₃ ⊗ₘ f₄))) =
      (U₁ ◁ (g₂ ⊗ₘ U₃ ◁ g₄) ≫ (g₁ ⊗ₘ W₂ ◁ (g₃ ▷ W₄))) ≫
        eqToHom (by rw [d₁, d₂, d₃, d₄]) := by
  subst e₁ e₂ e₃ e₄ d₁ d₂ d₃ d₄ h₁ h₂ h₃ h₄
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [whiskerLeft_comp_tensorHom', tensorHom_comp_whiskerLeft', ← tensorHom_def']

/-- The words of two equal pairs of lists. -/
theorem tubeListIso_hom_of_eq (B : ι → C) {L L₁ L₂ L₁' L₂' : List ι} {i₁ i₂ : ι}
    (h₁ : L₁ = L₁') (h₂ : L₂ = L₂') (hl : L = L₁ ++ i₁ :: (L₂ ++ [i₂]))
    (hl' : L = L₁' ++ i₁ :: (L₂' ++ [i₂])) {X Y : C} (hX : X = listObj B L₁)
    (hY : Y = listObj B L₂) (e : X ⊗ (B i₁ ⊗ (Y ⊗ B i₂)) =
      listObj B L₁' ⊗ (B i₁ ⊗ (listObj B L₂' ⊗ B i₂))) :
    (eqToHom hX ⊗ₘ B i₁ ◁ (eqToHom hY ▷ B i₂)) ≫ (tubeListIso B hl).hom =
      eqToHom e ≫ (tubeListIso B hl').hom := by
  subst h₁ h₂ hX hY
  simp

end Words

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {f g : F} (o : Orientation M) (h : f ≠ g)

include h in
/-- An old side ends in the decomposition with the tube where it ended. -/
theorem vert_step_inl (d : D) :
    (tubeMap M base h).vert
        (((tubeMap M base h).rot⁻¹ * (tubeMap M base h).flip) (Sum.inl d)) =
      M.vert ((M.rot⁻¹ * M.flip) d) := by
  classical
  rw [tubeMap_step, tubeStep_inl M base h]
  split_ifs with h₁ h₂
  · rw [h₁]
    rfl
  · rw [h₂]
    rfl
  · rfl

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The new side from the first disc ends at the marked point of the second one. -/
theorem vert_step_inr_false :
    (tubeMap M base h).vert
        (((tubeMap M base h).rot⁻¹ * (tubeMap M base h).flip) (Sum.inr false)) =
      M.vert (base.1 g) := by
  rw [tubeMap_step, tubeStep_inr_false]
  rfl

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The new side from the second disc ends at the marked point of the first one. -/
theorem vert_step_inr_true :
    (tubeMap M base h).vert
        (((tubeMap M base h).rot⁻¹ * (tubeMap M base h).flip) (Sum.inr true)) =
      M.vert (base.1 f) := by
  rw [tubeMap_step, tubeStep_inr_true M base h]
  rfl

variable (base) in
/-- The threading along the sides of a disc, from its marked point back to it. -/
def discThread (a : V → C) (X : E → C) (c : F) :
    ((a (M.vert (base.1 c)))ᘁ : C) ⊗ listObj (leg M o X) (walk M (base.1 c)) ⟶
      listObj (fun d => (((a (M.vert d))ᘁ : C) ⊗ leg M o X d) ⊗
          a (M.vert ((M.rot⁻¹ * M.flip) d))) (walk M (base.1 c)) ⊗
        ((a (M.vert (base.1 c)))ᘁ : C) :=
  thread (A := leg M o X) (P := fun d => ((a (M.vert d))ᘁ : C))
      (S := fun d => a (M.vert ((M.rot⁻¹ * M.flip) d))) (⇑(M.rot⁻¹ * M.flip))
      (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _)
      (minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 c)) (base.1 c) ≫
    _ ◁ eqToHom (congrArg (fun d => ((a (M.vert d))ᘁ : C)) iterate_minimalPeriod)

include h in
/-- The sides of one of the two discs among those of the tube. -/
theorem iterate_tubeMap_list {c : F} (hc : c = f ∨ c = g) :
    List.iterate (⇑((tubeMap M base h).rot⁻¹ * (tubeMap M base h).flip)) (Sum.inl (base.1 c))
        (minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 c)) =
      (walk M (base.1 c)).map Sum.inl := by
  refine List.ext_getElem (by simp [walk]) fun i hi _ => ?_
  simp only [walk, List.getElem_iterate, List.getElem_map]
  exact iterate_tubeStep_base M base h hc (by simpa using hi)

include h in
/-- The vertices along one of the two discs, up to the marked point. -/
theorem vert_iterate_tubeMap {c : F} (hc : c = f ∨ c = g) {i : ℕ}
    (hi : i ≤ minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 c)) :
    (tubeMap M base h).vert ((⇑((tubeMap M base h).rot⁻¹ * (tubeMap M base h).flip))^[i]
        (Sum.inl (base.1 c))) =
      M.vert ((⇑(M.rot⁻¹ * M.flip))^[i] (base.1 c)) := by
  rcases lt_or_eq_of_le hi with hi | rfl
  · rw [tubeMap_step, iterate_tubeStep_base M base h hc hi]
    rfl
  · rw [iterate_minimalPeriod, tubeMap_step]
    rcases hc with rfl | rfl
    · rw [iterate_tubeStep_period M base h]
      rfl
    · rw [iterate_tubeStep_period' M base h]
      rfl

/-- **The dressed vertex of the tube.** -/
theorem cornerDress_tubeMap (a : V → C) (X : E ⊕ PUnit.{t + 1} → C) {B : D ⊕ Bool → C}
    (G : ∀ z, (((a ((tubeMap M base h).vert z))ᘁ : C) ⊗
        leg (tubeMap M base h) (tubeOrientation base o h) X z) ⊗
        a ((tubeMap M base h).vert (((tubeMap M base h).rot⁻¹ * (tubeMap M base h).flip) z)) ⟶ B z)
    (G₀ : ∀ d, (((a (M.vert d))ᘁ : C) ⊗ leg M o (fun e => X (Sum.inl e)) d) ⊗
        a (M.vert ((M.rot⁻¹ * M.flip) d)) ⟶ B (Sum.inl d))
    (θ : (((a (M.vert (base.1 f)))ᘁ : C) ⊗ X (Sum.inr PUnit.unit)) ⊗ a (M.vert (base.1 g)) ⟶
      B (Sum.inr false))
    (θ' : (((a (M.vert (base.1 g)))ᘁ : C) ⊗ ((X (Sum.inr PUnit.unit))ᘁ : C)) ⊗
      a (M.vert (base.1 f)) ⟶ B (Sum.inr true))
    (hG : ∀ d, G (Sum.inl d) = eqToHom (by rw [vert_step_inl h d]; rfl) ≫ G₀ d)
    (hθ : G (Sum.inr false) = eqToHom (by rw [vert_step_inr_false h]; rfl) ≫ θ)
    (hθ' : G (Sum.inr true) = eqToHom (by rw [vert_step_inr_true h]; rfl) ≫ θ')
    (ψ : 𝟙_ C ⟶ boundaryWord M o base.1 (fun e => X (Sum.inl e)) f ⊗
      (X (Sum.inr PUnit.unit) ⊗ (boundaryWord M o base.1 (fun e => X (Sum.inl e)) g ⊗
        ((X (Sum.inr PUnit.unit))ᘁ : C)))) :
    cornerDress (tubeOrientation base o h) (tubeBase M base h).1 a
          (fun z => η_ (a ((tubeMap M base h).vert
            (((tubeMap M base h).rot⁻¹ * (tubeMap M base h).flip) z))) _) X ⟨f, h⟩
          (ψ ≫ (tubeWordIso o h X).hom) ≫
        listMap G (walk (tubeMap M base h) (Sum.inl (base.1 f))) =
      (mergedClose (pivotalCoevaluation (a (M.vert (base.1 f))))
            (discThread base o a (fun e => X (Sum.inl e)) f) (discThread base o a (fun e => X (Sum.inl e)) g)
            θ θ' ψ ≫
          (listMap G₀ (walk M (base.1 f)) ⊗ₘ (B (Sum.inr false) ◁
            (listMap G₀ (walk M (base.1 g)) ▷ B (Sum.inr true))))) ≫
        (tubeMapWordIso h B).hom := by
  let s' : D ⊕ Bool → D ⊕ Bool := ⇑((tubeMap M base h).rot⁻¹ * (tubeMap M base h).flip)
  let n := minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 f)
  let m := minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 g)
  let N := minimalPeriod s' (Sum.inl (base.1 f))
  have hLf := iterate_tubeMap_list (M := M) (base := base) h (c := f) (Or.inl rfl)
  have hLg := iterate_tubeMap_list (M := M) (base := base) h (c := g) (Or.inr rfl)
  have hl : List.iterate s' (Sum.inl (base.1 f)) N = List.iterate s' (Sum.inl (base.1 f)) n ++
      Sum.inr false :: (List.iterate s' (Sum.inl (base.1 g)) m ++ [Sum.inr true]) := by
    simp only [s', n, m, hLf, hLg]
    exact walk_tubeMap M base h
  have hi₁ : s'^[n] (Sum.inl (base.1 f)) = Sum.inr false := iterate_tubeStep_period M base h
  have hj : s' (Sum.inr false) = Sum.inl (base.1 g) := tubeStep_inr_false M base
  have hi₂ : s'^[m] (Sum.inl (base.1 g)) = Sum.inr true := iterate_tubeStep_period' M base h
  -- the legs
  let A' := leg (tubeMap M base h) (tubeOrientation base o h) X
  let T' : D ⊕ Bool → C := fun z =>
    (((a ((tubeMap M base h).vert z))ᘁ : C) ⊗ A' z) ⊗ a ((tubeMap M base h).vert (s' z))
  have hT : ∀ d, (((a (M.vert d))ᘁ : C) ⊗ leg M o (fun e => X (Sum.inl e)) d) ⊗
      a (M.vert ((M.rot⁻¹ * M.flip) d)) = T' (Sum.inl d) := fun d => by
    simp only [T', s', vert_step_inl h d]
    rfl
  have hA : ∀ c, c = f ∨ c = g → listObj A' (List.iterate s' (Sum.inl (base.1 c))
      (minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 c))) =
        boundaryWord M o base.1 (fun e => X (Sum.inl e)) c := fun c hc =>
    (congrArg (listObj A') (iterate_tubeMap_list h hc)).trans
      (listObj_eq_of_map (ι := Sum.inl) (leg_tubeMap_inl o h X) rfl).symm
  have hA' : ∀ c, c = f ∨ c = g → listObj T' (List.iterate s' (Sum.inl (base.1 c))
      (minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 c))) =
        listObj (fun d => (((a (M.vert d))ᘁ : C) ⊗ leg M o (fun e => X (Sum.inl e)) d) ⊗
          a (M.vert ((M.rot⁻¹ * M.flip) d))) (walk M (base.1 c)) := fun c hc =>
    (congrArg (listObj T') (iterate_tubeMap_list h hc)).trans
      (listObj_eq_of_map (ι := Sum.inl) hT rfl).symm
  -- the threadings along the two discs
  have ht : ∀ c (hc : c = f ∨ c = g)
      (e₁ : _ = _) (e₂ : _ = _),
      thread (A := A') (P := fun z => ((a ((tubeMap M base h).vert z))ᘁ : C))
          (S := fun z => a ((tubeMap M base h).vert (s' z))) s'
          (fun z => η_ (a ((tubeMap M base h).vert (s' z))) _)
          (minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 c)) (Sum.inl (base.1 c)) =
        eqToHom e₁ ≫ discThread base o a (fun e => X (Sum.inl e)) c ≫ eqToHom e₂ := by
    intro c hc e₁ e₂
    have hP := fun i (hi : i ≤ minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 c)) =>
      congrArg (fun x => ((a x)ᘁ : C)) (vert_iterate_tubeMap h hc hi)
    have hS : ∀ i < minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 c),
        (tubeMap M base h).vert (s' (s'^[i] (Sum.inl (base.1 c)))) =
          M.vert ((M.rot⁻¹ * M.flip) ((⇑(M.rot⁻¹ * M.flip))^[i] (base.1 c))) := by
      intro i hi
      rw [← iterate_succ_apply' s', ← iterate_succ_apply' (⇑(M.rot⁻¹ * M.flip))]
      exact vert_iterate_tubeMap h hc hi
    have hA₁ : ∀ i < minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 c),
        A' (s'^[i] (Sum.inl (base.1 c))) = leg M o (fun e => X (Sum.inl e))
          ((⇑(M.rot⁻¹ * M.flip))^[i] (base.1 c)) := fun i hi =>
      congrArg A' (iterate_tubeStep_base M base h hc hi)
    rw [discThread, whiskerLeft_eqToHom, thread_eq_of_orbit (A₂ := leg M o (fun e => X (Sum.inl e)))
      (P₂ := fun d => ((a (M.vert d))ᘁ : C)) (S₂ := fun d => a (M.vert ((M.rot⁻¹ * M.flip) d)))
      s' (⇑(M.rot⁻¹ * M.flip)) _
      (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _)
      _ (Sum.inl (base.1 c)) (base.1 c) hA₁ hP (fun i hi => congrArg a (hS i hi))
      (fun i hi e => coevaluation_comp_eqToHom_vert a (hS i hi) e)
      (by rw [hA c hc]; rfl)
      (by rw [hA' c hc, hP _ le_rfl])]
    simp only [Category.assoc, eqToHom_trans]
  -- the vertex, and the morphisms on the legs
  have hB : ∀ c, c = f ∨ c = g → listObj (fun d => B (Sum.inl d)) (walk M (base.1 c)) =
      listObj B (List.iterate s' (Sum.inl (base.1 c))
        (minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 c))) := fun c hc =>
    (listObj_eq_of_map (ι := Sum.inl) (fun _ => rfl) rfl).trans
      (congrArg (listObj B) (iterate_tubeMap_list h hc)).symm
  have hw : ∀ (B : D ⊕ Bool → C) (e : _ = _), (tubeMapWordIso h B).hom =
      eqToHom e ≫ (tubeListIso B hl).hom := fun B e => by
    simp only [tubeMapWordIso, Iso.trans_hom, tensorIso_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, eqToIso.hom]
    exact tubeListIso_hom_of_eq B hLf.symm hLg.symm _ hl _ _ _
  have hg : ∀ c (hc : c = f ∨ c = g) (e : _ = _) (d : _ = _),
      listMap G (List.iterate s' (Sum.inl (base.1 c))
          (minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 c))) =
        eqToHom e ≫ listMap G₀ (walk M (base.1 c)) ≫ eqToHom d := by
    intro c hc e d
    have h₁ := listMap_comp_eqToHom (ι := Sum.inl) hT (fun _ => rfl) G₀ G (fun x => by
      rw [hG, eqToHom_trans_assoc, eqToHom_refl, eqToHom_refl, Category.comp_id,
        Category.id_comp]) (W' := walk M (base.1 c)) rfl
    have h₂ := castIso_hom_listMap G (iterate_tubeMap_list (M := M) (base := base) h hc)
    simp only [castIso, eqToIso.hom] at h₂
    rw [← cancel_mono (eqToHom (congrArg (listObj B) (iterate_tubeMap_list h hc))), ← h₂,
      ← cancel_epi (eqToHom (e.symm))]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    exact h₁.symm
  change (dressWord s' _ N (Sum.inl (base.1 f)) _ _ (ψ ≫ _) ≫ listMap G _) = _
  rw [show (tubeWordIso o h X).hom = eqToHom _ ≫ (tubeListIso A' hl).hom from hw A' (by
    rw [hA f (Or.inl rfl), hA g (Or.inr rfl)]; rfl)]
  refine (congrArg (· ≫ listMap G _) (dressWord_tube s' _ hi₁ hj hi₂ hl rfl rfl rfl rfl
    (P₀ := ((a (M.vert (base.1 f)))ᘁ : C)) (P₁ := ((a (M.vert (base.1 f)))ᘁ : C))
    (P₂ := ((a (M.vert (base.1 g)))ᘁ : C)) (P₃ := ((a (M.vert (base.1 g)))ᘁ : C))
    (P₄ := ((a (M.vert (base.1 f)))ᘁ : C)) (S₁ := a (M.vert (base.1 g)))
    (S₂ := a (M.vert (base.1 f))) (K := X (Sum.inr PUnit.unit))
    (K' := ((X (Sum.inr PUnit.unit))ᘁ : C))
    (by rw [show s' (Sum.inr true) = Sum.inl (base.1 f) from tubeStep_inr_true M base h]; rfl)
    (congrArg a (vert_step_inr_false h)) (congrArg a (vert_step_inr_true h)) rfl rfl
    (hA f (Or.inl rfl)) (hA' f (Or.inl rfl)) (hA g (Or.inr rfl)) (hA' g (Or.inr rfl))
    (congrArg (fun z => ((a ((tubeMap M base h).vert z))ᘁ : C))
      (iterate_minimalPeriod (f := s') (x := Sum.inl (base.1 f))))
    _ (ht f (Or.inl rfl) _ _) _ (ht g (Or.inr rfl) _ _)
    (η_ (a (M.vert (base.1 g))) _) (coevaluation_comp_eqToHom_vert a (vert_step_inr_false h) _)
    (η_ (a (M.vert (base.1 f))) _) (coevaluation_comp_eqToHom_vert a (vert_step_inr_true h) _)
    _ (pivotalCoevaluation (a (M.vert (base.1 f)))) (Category.comp_id _)
    _ (ε_ (a (M.vert (base.1 f))) _) rfl ψ)).trans ?_
  rw [Category.assoc, Category.assoc, tubeListIso_hom_listMap, reassoc_of%
    eqToHom_comp_tensorHom_four _ (by rw [vert_step_inr_false h]; rfl) _
      (by rw [vert_step_inr_true h]; rfl) _ rfl _ rfl _ _ _ _ _ θ _ θ'
      (hg f (Or.inl rfl) (hA' f (Or.inl rfl)) (hB f (Or.inl rfl))) (hθ.trans (by simp))
      (hg g (Or.inr rfl) (hA' g (Or.inr rfl)) (hB g (Or.inr rfl))) (hθ'.trans (by simp)),
    ← close_tube_comp_eq_mergedClose,
    hw B (by rw [← hB f (Or.inl rfl), ← hB g (Or.inr rfl)])]
  simp only [Category.assoc]

end ShortProofs.TuraevViroExtended
