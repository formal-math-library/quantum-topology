import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.Fusion
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.MovedLaws

/-!
# Renumbering and forgetting beside the joined disc

The shifted operations obey the laws of a cocone which involve no motions.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.DiscJoining

universe w v u vE uE uS uU

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  {S : Type uS} [TopologicalSpace S] {o : SurfaceOrientation S}
  {U : Type uU} [TopologicalSpace U] {o' : SurfaceOrientation U}
  (I : DiscJoining o' o) (σ : DiscCocone k A E o) (α : A) {r : ℕ}

theorem fixFirst_mul (τ τ' : Equiv.Perm (Fin r)) :
    fixFirst τ * fixFirst τ' = fixFirst (τ * τ') :=
  Equiv.ext (Fin.cases rfl fun i => by simp)

/-- A shifted cast is a cast. -/
theorem shiftValue_cast {e e' : DiscEmbeddings o' r} {X X' : Fin r → A} (he : e = e')
    (hX : X = X') : (shiftValue I σ α).cast he hX =
      σ.value.cast (congrArg (I.join r) he) (congrArg (Fin.cons α) hX) :=
  rfl

theorem shift_relabel_one (e : DiscEmbeddings o' r) (X : Fin r → A) :
    DiscValue.relabelAt (shiftRelabel I σ α 1) e X =
      (shiftValue I σ α).cast (DiscConfiguration.relabel_one_precomp e) rfl := by
  rw [shiftValue_cast, σ.cast_eq_move]
  exact σ.move_congr fixFirst_one _ _

theorem shift_relabel_mul (τ τ' : Equiv.Perm (Fin r)) (e : DiscEmbeddings o' r) (X : Fin r → A) :
    DiscValue.relabelAt (shiftRelabel I σ α (τ * τ')) e X =
      (shiftValue I σ α).cast (DiscConfiguration.relabel_mul_precomp τ τ' e) rfl ≪≫
        DiscValue.relabelAt (shiftRelabel I σ α τ') _ (X ∘ τ) ≪≫
        DiscValue.relabelAt (shiftRelabel I σ α τ) e X := by
  rw [shiftValue_cast]
  show σ.move (fixFirst (τ * τ')) _ _ =
    σ.value.cast _ _ ≪≫ σ.move (fixFirst τ') _ _ ≪≫ σ.move (fixFirst τ) _ _
  rw [σ.move_trans]
  exact (σ.move_congr (fixFirst_mul τ τ').symm _ _).trans (σ.cast_move _ _ _ _).symm

theorem shift_fuse_relabel (τ : Equiv.Perm (Fin r)) (e : DiscEmbeddings o' (r + 1))
    (X : Fin (r + 2) → A) :
    DiscValue.relabelAt (shiftRelabel I σ α (fixFirst (fixFirst τ))) _ X ≪≫
        DiscValue.fuseAt (shiftFuse I σ α) e X =
      (shiftValue I σ α).cast (DiscConfiguration.pair_relabel τ e) rfl ≪≫
        DiscValue.fuseAt (shiftFuse I σ α) _ _ ≪≫
        (shiftValue I σ α).cast rfl (DiscTuple.merge_fixFirst τ X) ≪≫
        DiscValue.relabelAt (shiftRelabel I σ α (fixFirst τ)) e _ := by
  refine Eq.trans ?_ (congrArg (fun f => _ ≪≫ _ ≪≫ f)
    (shiftValue_move I σ α (fixFirst τ) _ _)).symm
  rw [shiftValue_cast, σ.cast_eq_move]
  show σ.move _ _ _ ≪≫ σ.move _ _ _ ≪≫ DiscValue.fuseAt σ.fuse _ _ ≪≫ σ.move _ _ _ =
    σ.move _ _ _ ≪≫ (σ.move _ _ _ ≪≫ DiscValue.fuseAt σ.fuse _ _ ≪≫ σ.move _ _ _) ≪≫ σ.move _ _ _
  simp only [Iso.trans_assoc]
  rw [σ.move_trans_assoc, σ.move_trans_assoc, σ.move_trans]
  refine ((σ.fuseOperation (r + 1)).eq_one _ _ _ _ _ _).trans (Eq.trans ?_
    ((σ.fuseOperation (r + 1)).eq_one _ _ _ _ _ _).symm)
  obtain ⟨_, _, e₁⟩ := (σ.fuseOperation (r + 1)).one_slide
    (σ.fuseOperation_slides (fixFirst τ)) (P := rotateThree r * 1)
    (P' := rotateThree r * fixFirst (fixFirst (fixFirst τ)))
    (R := fixFirst (fixFirst τ) * swapFirst r) (R' := swapFirst r)
    (Equiv.ext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl))))
    (Equiv.ext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))) _ _
  exact e₁.symm

theorem shift_unit_relabel (τ : Equiv.Perm (Fin r)) (e : DiscEmbeddings o' (r + 1))
    (X : Fin r → A) :
    DiscValue.relabelAt (shiftRelabel I σ α τ) _ X ≪≫ DiscValue.unitAt (shiftUnit I σ α) e X =
      (shiftValue I σ α).cast (DiscConfiguration.drop_relabel τ e) rfl ≪≫
        DiscValue.unitAt (shiftUnit I σ α) _ _ ≪≫
        (shiftValue I σ α).cast rfl (DiscTuple.addUnit_fixFirst τ X) ≪≫
        DiscValue.relabelAt (shiftRelabel I σ α (fixFirst τ)) e _ := by
  refine Eq.trans ?_ (congrArg (fun f => _ ≪≫ _ ≪≫ f)
    (shiftValue_move I σ α (fixFirst τ) _ _)).symm
  rw [shiftValue_cast]
  show σ.move _ _ _ ≪≫ σ.value.cast _ _ ≪≫ DiscValue.unitAt σ.unit _ _ ≪≫ σ.move _ _ _ =
    σ.value.cast _ _ ≪≫
      (σ.value.cast _ _ ≪≫ DiscValue.unitAt σ.unit _ _ ≪≫ σ.move _ _ _) ≪≫ σ.move _ _ _
  simp only [Iso.trans_assoc, σ.cast_eq_move]
  rw [σ.move_trans_assoc, σ.move_trans_assoc, σ.move_trans]
  refine ((σ.unitOperation (r + 1)).eq_one _ _ _ _ _ _).trans (Eq.trans ?_
    ((σ.unitOperation (r + 1)).eq_one _ _ _ _ _ _).symm)
  obtain ⟨_, _, e₁⟩ := (σ.unitOperation (r + 1)).one_slide
    (σ.unitOperation_slides (fixFirst τ)) (P := (1 : Equiv.Perm (Fin (r + 1))) * 1)
    (P' := 1 * fixFirst τ) (R := fixFirst (fixFirst τ) * swapFirst r) (R' := swapFirst r)
    (Equiv.ext fun _ => rfl) (Equiv.ext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))) _ _
  exact e₁.symm

theorem shift_unit_unit (e : DiscEmbeddings o' (r + 2)) (T : Fin r → A) :
    DiscValue.unitAt (shiftUnit I σ α) _ T ≪≫ DiscValue.unitAt (shiftUnit I σ α) e _ =
      (shiftValue I σ α).cast (DiscConfiguration.drop_drop e) rfl ≪≫
        DiscValue.unitAt (shiftUnit I σ α) _ T ≪≫ DiscValue.unitAt (shiftUnit I σ α) _ _ ≪≫
        (shiftValue I σ α).cast rfl
          (X' := Fin.cons (𝟙_ A) (Fin.cons (𝟙_ A) T) ∘ swapFirst r)
          (DiscTuple.cons_swapFirst _ _ _) ≪≫
        DiscValue.relabelAt (shiftRelabel I σ α (swapFirst r)) e _ := by
  refine Eq.trans ?_ (congrArg (fun f => _ ≪≫ _ ≪≫ _ ≪≫ f)
    (shiftValue_move I σ α (swapFirst r) _ _)).symm
  rw [shiftValue_cast]
  show (σ.value.cast _ _ ≪≫ DiscValue.unitAt σ.unit _ _ ≪≫ σ.move _ _ _) ≪≫
      σ.value.cast _ _ ≪≫ DiscValue.unitAt σ.unit _ _ ≪≫ σ.move _ _ _ =
    σ.value.cast _ _ ≪≫
      (σ.value.cast _ _ ≪≫ DiscValue.unitAt σ.unit _ _ ≪≫ σ.move _ _ _) ≪≫
      (σ.value.cast _ _ ≪≫ DiscValue.unitAt σ.unit _ _ ≪≫ σ.move _ _ _) ≪≫ σ.move _ _ _
  simp only [Iso.trans_assoc, σ.cast_eq_move]
  rw [σ.move_trans_assoc, σ.move_trans_assoc, σ.move_trans_assoc, σ.move_trans]
  refine ((σ.unitOperation (r + 1)).eq_chain (σ.unitOperation (r + 2)) _ _ _ _ _ _ _ _ _).trans
    (Eq.trans ?_
      ((σ.unitOperation (r + 1)).eq_chain (σ.unitOperation (r + 2)) _ _ _ _ _ _ _ _ _).symm)
  have slides₁ : (σ.unitOperation (r + 1)).Slides 1 1 := by
    simpa only [fixFirst_one] using σ.unitOperation_slides (1 : Equiv.Perm (Fin (r + 1)))
  obtain ⟨_, _, e₁⟩ := (σ.unitOperation (r + 1)).chain_slide (σ.unitOperation (r + 2)) slides₁
    (σ.unitOperation_slides (swapFirst r)) (P := 1) (P' := 1) (Q := 1 * swapFirst r) (Q' := 1)
    (R := swapFirst (r + 1)) (R' := swapFirst (r + 1) * fixFirst (swapFirst r))
    rfl (Equiv.ext (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))
    (Equiv.ext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))) _ _
  obtain ⟨_, _, e₂⟩ := σ.unit_unit_chain _ _
  obtain ⟨_, _, e₃⟩ := (σ.unitOperation (r + 1)).chain_slide (σ.unitOperation (r + 2)) slides₁
    (σ.unitOperation_slides (swapFirst r)) (P := 1 * 1) (P' := 1) (Q := 1 * swapFirst r) (Q' := 1)
    (R := fixFirst (swapFirst r) * swapFirst (r + 1))
    (R' := swapFirst (r + 1) * fixFirst (swapFirst r) * swapFirst (r + 1))
    rfl (Equiv.ext (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))
    (Equiv.ext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))) _ _
  exact (e₁.trans e₂).trans e₃.symm

theorem shift_fuse_unit (e : DiscEmbeddings o' (r + 2)) (a b : A) (T : Fin r → A) :
    DiscValue.fuseAt (shiftFuse I σ α) _ (Fin.cons a (Fin.cons b T)) ≪≫
        DiscValue.unitAt (shiftUnit I σ α) _ _ ≪≫
        (shiftValue I σ α).cast rfl
          (X' := Fin.cons (a ⊗ b) (Fin.cons (𝟙_ A) T) ∘ swapFirst r)
            (DiscTuple.cons_swapFirst _ _ _) ≪≫
        DiscValue.relabelAt (shiftRelabel I σ α (swapFirst r)) e _ =
      (shiftValue I σ α).cast (DiscConfiguration.pair_drop e)
          (X' := Fin.cons b (Fin.cons a T) ∘ swapFirst r) (DiscTuple.cons_swapFirst _ _ _) ≪≫
        DiscValue.relabelAt (shiftRelabel I σ α (swapFirst r)) _ _ ≪≫
        DiscValue.unitAt (shiftUnit I σ α) _ _ ≪≫
        (shiftValue I σ α).cast rfl
          (X' := Fin.cons a (Fin.cons b (Fin.cons (𝟙_ A) T)) ∘ swapOuter r)
            (DiscTuple.cons_swapOuter _ _ _ _) ≪≫
        DiscValue.relabelAt (shiftRelabel I σ α (swapOuter r)) _ _ ≪≫
        DiscValue.fuseAt (shiftFuse I σ α) e (Fin.cons a (Fin.cons b (Fin.cons (𝟙_ A) T))) := by
  refine ((congrArg (fun f => _ ≪≫ _ ≪≫ f) (shiftValue_move I σ α (swapFirst r) _ _))).trans
    (Eq.trans ?_ (Eq.symm ((Iso.trans_assoc _ _ _).symm.trans (congrArg₂ (fun f g => f ≪≫ _ ≪≫ g)
      (shiftValue_move I σ α (swapFirst r) _ _) ((Iso.trans_assoc _ _ _).symm.trans
        (congrArg (fun f => f ≪≫ _) (shiftValue_move I σ α (swapOuter r) _ _)))))))
  show (σ.move _ _ _ ≪≫ DiscValue.fuseAt σ.fuse _ _ ≪≫ σ.move _ _ _) ≪≫
      (σ.value.cast _ _ ≪≫ DiscValue.unitAt σ.unit _ _ ≪≫ σ.move _ _ _) ≪≫ σ.move _ _ _ =
    σ.move _ _ _ ≪≫ (σ.value.cast _ _ ≪≫ DiscValue.unitAt σ.unit _ _ ≪≫ σ.move _ _ _) ≪≫
      σ.move _ _ _ ≪≫ σ.move _ _ _ ≪≫ DiscValue.fuseAt σ.fuse _ _ ≪≫ σ.move _ _ _
  simp only [Iso.trans_assoc, σ.cast_eq_move]
  rw [σ.move_trans_assoc, σ.move_trans, σ.move_trans_assoc, σ.move_trans_assoc,
    σ.move_trans_assoc]
  refine ((σ.fuseOperation (r + 1)).eq_chain (σ.unitOperation (r + 2)) _ _ _ _ _ _ _ _ _).trans
    (Eq.trans ?_
      ((σ.unitOperation (r + 3)).eq_chain (σ.fuseOperation (r + 2)) _ _ _ _ _ _ _ _ _).symm)
  have slides₁ : (σ.fuseOperation (r + 1)).Slides 1 1 := by
    simpa only [fixFirst_one] using σ.fuseOperation_slides (1 : Equiv.Perm (Fin (r + 1)))
  obtain ⟨_, _, e₁⟩ := (σ.fuseOperation (r + 1)).chain_slide (σ.unitOperation (r + 2)) slides₁
    (σ.unitOperation_slides (swapFirst r)) (P := rotateThree r) (P' := rotateThree r)
    (Q := 1 * swapFirst r) (Q' := 1) (R := fixFirst (swapFirst r) * swapFirst (r + 1))
    (R' := swapFirst (r + 1) * fixFirst (swapFirst r) * swapFirst (r + 1))
    rfl (Equiv.ext (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))
    (Equiv.ext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))) _ _
  obtain ⟨_, _, e₂⟩ := σ.fuse_unit_chain _ _
  obtain ⟨_, _, e₃⟩ := (σ.unitOperation (r + 3)).chain_slide (σ.fuseOperation (r + 2))
    (σ.unitOperation_slides (rotateThree r)) (σ.fuseOperation_slides (swapFirst r))
    (P := 1 * fixFirst (swapFirst r)) (P' := swapFirst (r + 1) * rotateThree r)
    (Q := rotateThree (r + 1) * (fixFirst (swapOuter r) * swapFirst (r + 2)))
    (Q' := swapOuter (r + 1)) (R := swapFirst (r + 1))
    (R' := swapFirst (r + 1) * fixFirst (swapFirst r))
    (Equiv.ext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl))))
    (Equiv.ext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))))
    (Equiv.ext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))) _ _
  exact (e₁.trans e₂).trans e₃.symm

end Canon.DiscJoining

end
