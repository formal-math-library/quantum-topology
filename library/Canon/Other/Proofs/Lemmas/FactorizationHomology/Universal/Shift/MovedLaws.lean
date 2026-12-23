import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.Chains

/-!
# The laws of a cocone at moved families

Two forgettings commute, and forgetting commutes with splitting, between arbitrary moves.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.DiscCocone

universe w v u vE uE uM

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M} (σ : DiscCocone k A E o)
  {r : ℕ}

/-- A cast and a renumbering, followed by a map, are a move followed by it. -/
theorem cast_relabelAt_assoc {τ : Equiv.Perm (Fin r)} {e e' : DiscEmbeddings o r}
    {X X' : Fin r → A} (he : e' = (DiscConfiguration.relabel τ).precomp e) (hX : X' = X ∘ τ)
    {Z : E} (f : σ.value.obj e X ≅ Z) :
    σ.value.cast he hX ≪≫ DiscValue.relabelAt (σ.relabel τ) e X ≪≫ f = σ.move τ he hX ≪≫ f :=
  (Iso.trans_assoc _ _ _).symm

/-- Two forgettings commute, at moved families. -/
theorem unit_unit_chain {P : Equiv.Perm (Fin r)} {R : Equiv.Perm (Fin (r + 2))}
    {eL : DiscEmbeddings o r} {eR : DiscEmbeddings o (r + 2)} {XL : Fin r → A}
    {XR : Fin (r + 2) → A}
    (he : eL = (DiscConfiguration.relabel P).precomp ((DiscConfiguration.drop r).precomp
      ((DiscConfiguration.relabel 1).precomp ((DiscConfiguration.drop (r + 1)).precomp
        ((DiscConfiguration.relabel R).precomp eR)))))
    (hX : Fin.cons (𝟙_ A) (Fin.cons (𝟙_ A) (XL ∘ ⇑P⁻¹)) = XR ∘ R) :
    ∃ he' hX', (σ.unitOperation r).chain (σ.unitOperation (r + 1)) P 1 R he hX =
      (σ.unitOperation r).chain (σ.unitOperation (r + 1)) (eL := eL) (eR := eR) (XL := XL)
        (XR := XR) P 1 (R * swapFirst r) he' hX' := by
  set eB := (DiscConfiguration.relabel R).precomp eR with heB
  have hP : eL = (DiscConfiguration.relabel P).precomp ((DiscConfiguration.drop r).precomp
      ((DiscConfiguration.drop (r + 1)).precomp eB)) := by
    rwa [DiscConfiguration.relabel_one_precomp] at he
  obtain ⟨_, _, e₁⟩ := (σ.unitOperation r).eq_chain_one (σ.unitOperation (r + 1)) P R hP
    (perm_comp_inv XL P) heB hX
  obtain ⟨_, _, e₂⟩ := (σ.unitOperation r).eq_chain_one (σ.unitOperation (r + 1)) P
    (R * swapFirst r) (eR := eR) (XR := XR)
    (eB := (DiscConfiguration.relabel (swapFirst r)).precomp eB)
    (hP.trans (congrArg _ (DiscConfiguration.drop_drop eB))) (perm_comp_inv XL P)
    (by rw [heB, DiscConfiguration.relabel_mul_precomp])
    (by
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, ← hX]
      exact DiscTuple.cons_swapFirst _ _ _)
  refine ⟨_, _, e₁.symm.trans (Eq.trans ?_ e₂)⟩
  dsimp only [unitOperation]
  rw [← Iso.trans_assoc (DiscValue.unitAt σ.unit _ _), σ.unit_unit eB (XL ∘ ⇑P⁻¹)]
  simp only [Iso.trans_assoc]
  rw [σ.cast_relabelAt_assoc, σ.cast_eq_move, σ.move_trans_assoc, σ.move_trans,
    σ.move_congr (one_mul P)]

/-- Forgetting and splitting commute, at moved families. -/
theorem fuse_unit_chain {P : Equiv.Perm (Fin (r + 2))} {R : Equiv.Perm (Fin (r + 2))}
    {eL : DiscEmbeddings o (r + 2)} {eR : DiscEmbeddings o (r + 2)} {XL : Fin (r + 2) → A}
    {XR : Fin (r + 2) → A}
    (he : eL = (DiscConfiguration.relabel P).precomp ((DiscConfiguration.pair r).precomp
      ((DiscConfiguration.relabel 1).precomp ((DiscConfiguration.drop (r + 1)).precomp
        ((DiscConfiguration.relabel (R * swapFirst r)).precomp eR)))))
    (hX : Fin.cons (𝟙_ A) ((DiscTuple.merge A r).obj (XL ∘ ⇑P⁻¹)) = XR ∘ (R * swapFirst r)) :
    ∃ he' hX', (σ.fuseOperation r).chain (σ.unitOperation (r + 1)) P 1 (R * swapFirst r) he hX =
      (σ.unitOperation (r + 2)).chain (σ.fuseOperation (r + 1)) (eL := eL) (eR := eR) (XL := XL)
        (XR := XR) (swapFirst r * P) (swapOuter r) R he' hX' := by
  obtain ⟨a, b, T, hT⟩ : ∃ a b T, XL ∘ ⇑P⁻¹ = Fin.cons a (Fin.cons b T) :=
    ⟨(XL ∘ ⇑P⁻¹) 0, (XL ∘ ⇑P⁻¹) 1, fun i => (XL ∘ ⇑P⁻¹) i.succ.succ,
      funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))⟩
  set eB := (DiscConfiguration.relabel R).precomp eR with heB
  have hL : XL = Fin.cons a (Fin.cons b T) ∘ P := by
    rw [← hT]
    exact perm_comp_inv XL P
  have hR : (Fin.cons (a ⊗ b) (Fin.cons (𝟙_ A) T) : Fin (r + 2) → A) = XR ∘ R := by
    rw [hT, Equiv.Perm.coe_mul, ← Function.comp_assoc] at hX
    refine (perm_comp_cancel (hX.symm.trans (DiscTuple.cons_swapFirst _ _ _))).trans ?_
    funext i
    simp
  have hP : eL = (DiscConfiguration.relabel P).precomp ((DiscConfiguration.pair r).precomp
      ((DiscConfiguration.drop (r + 1)).precomp
        ((DiscConfiguration.relabel (swapFirst r)).precomp eB))) := by
    rwa [DiscConfiguration.relabel_one_precomp, DiscConfiguration.relabel_mul_precomp] at he
  obtain ⟨_, _, e₁⟩ := (σ.fuseOperation r).eq_chain_one (σ.unitOperation (r + 1)) P
    (R * swapFirst r) (eR := eR) (XR := XR) hP hL
    (by rw [heB, DiscConfiguration.relabel_mul_precomp])
    (by
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, ← hR]
      exact DiscTuple.cons_swapFirst _ _ _)
  refine ⟨?_, ?_, ?_⟩
  rotate_left 2
  refine e₁.symm.trans ?_
  refine (congrArg (fun f => _ ≪≫ _ ≪≫ _ ≪≫ f)
    (σ.move_trans (swapFirst r) R rfl (DiscTuple.cons_swapFirst _ _ _) heB hR).symm).trans ?_
  dsimp only [unitOperation, fuseOperation]
  have law := congrArg (fun f => σ.move P hP hL ≪≫ f ≪≫ σ.move R heB hR) (σ.fuse_unit eB a b T)
  simp only [Iso.trans_assoc, σ.cast_relabelAt_assoc] at law
  refine Eq.trans (Eq.trans ?_ law) ?_
  · exact congrArg (fun f => _ ≪≫ _ ≪≫ _ ≪≫ f) (Iso.trans_assoc _ _ _)
  refine (congrArg (fun f => σ.move P hP hL ≪≫ f) ((Iso.trans_assoc _ _ _).trans
    (congrArg (fun f => _ ≪≫ f) ((Iso.trans_assoc _ _ _).trans
      (congrArg (fun f => _ ≪≫ f) (Iso.trans_assoc _ _ _)))))).trans ?_
  refine (σ.move_trans_assoc _ _ _ _ _ _ _).trans ?_
  exact (σ.unitOperation (r + 2)).eq_chain (σ.fuseOperation (r + 1)) _ _ _ _ _ _ _ _ _

end Canon.DiscCocone

end
