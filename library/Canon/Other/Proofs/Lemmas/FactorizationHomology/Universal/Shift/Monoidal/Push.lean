import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.Monoidal.Slide

/-!
# The push between a cocone and the one shifted by the unit

Pushing a family off the marked disc and adding that disc with the unit as label is an isomorphism
of a cocone with the one shifted by the unit.

## Main definitions

* `Canon.MarkedInterval.pushAt`: the push at one family.
* `Canon.MarkedInterval.pushHom`: the push, as an isomorphism of cocones.
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Canon.MarkedInterval

universe w v u vE uE uS

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  {S : Type uS} [TopologicalSpace S] {o : SurfaceOrientation S}
  (I : MarkedInterval o) (σ : DiscCocone k A E o) {r : ℕ}

/-- A family pushed off the marked disc, and that disc added with the unit as label. -/
def pushAt (e : DiscEmbeddings o r) (X : Fin r → A) :
    σ.value.obj e X ≅ σ.value.obj (I.join r e) (Fin.cons (𝟙_ A) X) :=
  σ.value.transport (I.pushPath e) X ≪≫ DiscValue.unitAt σ.unit (I.join r e) X

/-- The push commutes with isotopies of the family. -/
theorem transport_pushAt {e e' : DiscEmbeddings o r} (p : Path e e') (X : Fin r → A) :
    σ.value.transport p X ≪≫ pushAt I σ e' X =
      pushAt I σ e X ≪≫ σ.value.transport (p.map (I.join r).continuous) (Fin.cons (𝟙_ A) X) := by
  have hp := Path.Homotopic.map_trans_evalAt (I.pushHomotopy r) p
  rw [I.pushHomotopy_evalAt, I.pushHomotopy_evalAt] at hp
  have h := σ.value.transport_homotopic hp X
  have h' : σ.value.transport p X ≪≫ σ.value.transport (I.pushPath e') X =
      σ.value.transport (I.pushPath e) X ≪≫
        σ.value.transport ((p.map (I.join r).continuous).map
          (DiscConfiguration.drop r).precomp.continuous) X :=
    Iso.ext ((σ.value.transport_trans _ _ _).symm.trans (h.trans (σ.value.transport_trans _ _ _)))
  rw [pushAt, pushAt, ← Iso.trans_assoc, h', Iso.trans_assoc, Iso.trans_assoc]
  exact congrArg (_ ≪≫ ·) (σ.transport_unit (p.map (I.join r).continuous) _ (fun _ => rfl) X)

/-- The push commutes with renumbering. -/
theorem relabel_pushAt (τ : Equiv.Perm (Fin r)) (e : DiscEmbeddings o r) (X : Fin r → A) :
    DiscValue.relabelAt (σ.relabel τ) e X ≪≫ pushAt I σ e X =
      pushAt I σ _ (X ∘ τ) ≪≫ DiscJoining.shiftRelabelAt I.toJoining σ (𝟙_ A) τ e X := by
  have hd : (DiscConfiguration.drop r).precomp
      (I.join r ((DiscConfiguration.relabel τ).precomp e)) =
        (DiscConfiguration.relabel τ).precomp
          ((DiscConfiguration.drop r).precomp (I.join r e)) := by
    simpa only [Path.target] using I.pushPath_precomp (DiscConfiguration.relabel τ) e 1
  have hm : DiscValue.relabelAt (σ.relabel τ) e X = σ.move τ rfl rfl := (Iso.refl_trans _).symm
  rw [hm, pushAt, pushAt, DiscJoining.shiftRelabelAt, ← Iso.trans_assoc,
    ← σ.transport_move τ (I.pushPath e) _ (I.pushPath_precomp _ e) rfl hd rfl, Iso.trans_assoc,
    Iso.trans_assoc]
  exact congrArg (_ ≪≫ ·) ((σ.unitOperation_slides τ).move (I.join_relabel τ e) rfl hd
    (DiscTuple.cons_fixFirst A (𝟙_ A) τ X))

/-- A transport to a pushed family is one before the operations. -/
theorem transport_pushPath_precomp {s : ℕ} (c : DiscConfiguration s r) (e : DiscEmbeddings o r)
    (hc : (DiscConfiguration.drop s).precomp (I.join s (c.precomp e)) =
      (DiscConfiguration.relabel 1).precomp
        (c.precomp ((DiscConfiguration.drop r).precomp (I.join r e)))) (X : Fin s → A) :
    σ.value.transport (I.pushPath (c.precomp e)) X ≪≫ σ.move 1 hc rfl =
      σ.value.transport ((I.pushPath e).map c.precomp.continuous) X := by
  refine (σ.transport_move 1 ((I.pushPath e).map c.precomp.continuous) _
    (fun t => (I.pushPath_precomp c e t).trans
    (DiscConfiguration.relabel_one_precomp _).symm)
      (DiscConfiguration.relabel_one_precomp _).symm _ rfl).trans ?_
  exact (congrArg (· ≪≫ _) (σ.move_one _ _)).trans (Iso.refl_trans _)

/-- The push commutes with splitting. -/
theorem fuse_pushAt (e : DiscEmbeddings o (r + 1)) (X : Fin (r + 2) → A) :
    DiscValue.fuseAt σ.fuse e X ≪≫ pushAt I σ e ((DiscTuple.merge A r).obj X) =
      pushAt I σ _ X ≪≫ DiscJoining.shiftFuseAt I.toJoining σ (𝟙_ A) e X := by
  have hd : (DiscConfiguration.drop (r + 2)).precomp
      (I.join (r + 2) ((DiscConfiguration.pair r).precomp e)) =
        (DiscConfiguration.relabel 1).precomp ((DiscConfiguration.pair r).precomp
          ((DiscConfiguration.drop (r + 1)).precomp (I.join (r + 1) e))) := by
    simpa only [Path.target, DiscConfiguration.relabel_one_precomp] using
      I.pushPath_precomp (DiscConfiguration.pair r) e 1
  rw [pushAt, pushAt, ← Iso.trans_assoc, ← σ.transport_fuse (I.pushPath e)
    ((I.pushPath e).map (DiscConfiguration.pair r).precomp.continuous) fun _ => rfl,
    ← transport_pushPath_precomp I σ _ e hd, DiscJoining.shiftFuseAt]
  simp only [Iso.trans_assoc]
  refine congrArg (_ ≪≫ ·) ?_
  refine ((congrArg (fun g => _ ≪≫ _ ≪≫ g)
    ((congrArg (fun g => _ ≪≫ g) (σ.move_one
      (DiscConfiguration.relabel_one_precomp _).symm rfl)).trans (Iso.trans_refl _)).symm).trans
    ((σ.fuseOperation r).eq_chain_one (σ.unitOperation (r + 1)) 1 1 hd rfl
      (DiscConfiguration.relabel_one_precomp _).symm rfl).2.2).trans ?_
  refine Eq.trans ?_ (σ.eq_chain_right (σ.unitOperation (r + 2)) (σ.fuseOperation (r + 1))
    _ _ _ _ _ _).2.2.symm
  have slides₁ : (σ.fuseOperation r).Slides 1 1 := by
    simpa only [DiscJoining.fixFirst_one] using σ.fuseOperation_slides (1 : Equiv.Perm (Fin r))
  have slides₂ : (σ.unitOperation (r + 1)).Slides 1 1 := by
    simpa only [DiscJoining.fixFirst_one] using σ.unitOperation_slides
        (1 : Equiv.Perm (Fin (r + 1)))
  have slides₃ : (σ.fuseOperation (r + 1)).Slides 1 1 := by
    simpa only [DiscJoining.fixFirst_one] using σ.fuseOperation_slides
        (1 : Equiv.Perm (Fin (r + 1)))
  obtain ⟨_, _, e₁⟩ := (σ.fuseOperation r).chain_slide (σ.unitOperation (r + 1)) slides₁ slides₂
    (P := 1) (P' := 1) (Q := 1) (Q' := 1) (R := 1) (R' := swapFirst r * swapFirst r) rfl rfl
    (Equiv.ext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))) _ _
  obtain ⟨_, _, e₂⟩ := σ.fuse_unit_chain _ _
  obtain ⟨_, _, e₃⟩ := (σ.unitOperation (r + 2)).chain_slide (σ.fuseOperation (r + 1))
    (σ.unitOperation_slides (swapFirst r)) slides₃ (P := 1) (P' := swapFirst r * 1)
    (Q := rotateThree r) (Q' := swapOuter r) (R := swapFirst r) (R' := swapFirst r) rfl
    (Equiv.ext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))) (mul_one _).symm _ _
  exact (e₁.trans e₂).trans e₃.symm

/-- The push commutes with forgetting. -/
theorem unit_pushAt (e : DiscEmbeddings o (r + 1)) (X : Fin r → A) :
    DiscValue.unitAt σ.unit e X ≪≫ pushAt I σ e (Fin.cons (𝟙_ A) X) =
      pushAt I σ _ X ≪≫ DiscJoining.shiftUnitAt I.toJoining σ (𝟙_ A) e X := by
  have hd : (DiscConfiguration.drop r).precomp
      (I.join r ((DiscConfiguration.drop r).precomp e)) =
        (DiscConfiguration.relabel 1).precomp ((DiscConfiguration.drop r).precomp
          ((DiscConfiguration.drop (r + 1)).precomp (I.join (r + 1) e))) := by
    simpa only [Path.target, DiscConfiguration.relabel_one_precomp] using
      I.pushPath_precomp (DiscConfiguration.drop r) e 1
  rw [pushAt, pushAt, ← Iso.trans_assoc, ← σ.transport_unit (I.pushPath e)
    ((I.pushPath e).map (DiscConfiguration.drop r).precomp.continuous) fun _ => rfl,
    ← transport_pushPath_precomp I σ _ e hd, DiscJoining.shiftUnitAt, σ.cast_eq_move]
  simp only [Iso.trans_assoc]
  refine congrArg (_ ≪≫ ·) ?_
  refine ((congrArg (fun g => _ ≪≫ _ ≪≫ g)
    ((congrArg (fun g => _ ≪≫ g) (σ.move_one
      (DiscConfiguration.relabel_one_precomp _).symm rfl)).trans (Iso.trans_refl _)).symm).trans
    ((σ.unitOperation r).eq_chain_one (σ.unitOperation (r + 1)) 1 1 hd rfl
      (DiscConfiguration.relabel_one_precomp _).symm rfl).2.2).trans ?_
  refine Eq.trans ?_ (σ.eq_chain_right (σ.unitOperation r) (σ.unitOperation (r + 1))
    _ _ _ _ _ _).2.2.symm
  have slides₁ : (σ.unitOperation r).Slides 1 1 := by
    simpa only [DiscJoining.fixFirst_one] using σ.unitOperation_slides (1 : Equiv.Perm (Fin r))
  have slides₂ : (σ.unitOperation (r + 1)).Slides 1 1 := by
    simpa only [DiscJoining.fixFirst_one] using σ.unitOperation_slides
        (1 : Equiv.Perm (Fin (r + 1)))
  obtain ⟨_, _, e₁⟩ := σ.unit_unit_chain (P := (1 : Equiv.Perm (Fin r)))
    (R := (1 : Equiv.Perm (Fin (r + 2)))) _ _
  obtain ⟨_, _, e₂⟩ := (σ.unitOperation r).chain_slide (σ.unitOperation (r + 1)) slides₁ slides₂
    (P := 1) (P' := 1) (Q := 1) (Q' := 1) (R := 1 * swapFirst r) (R' := swapFirst r) rfl rfl
    (by rw [one_mul, mul_one]) _ _
  exact e₁.trans e₂

/-- The push, as an isomorphism of the cocone with the one shifted by the unit. -/
def pushHom :
    (σ.postcomp (𝟭 E)).Hom (DiscJoining.shiftCocone I.toJoining σ (𝟙_ A)) where
  iso r := NatIso.ofComponents
    (fun e => NatIso.ofComponents (fun X => pushAt I σ e.as X) fun {X Y} u => by
      show _ ≫ _ ≫ _ = (_ ≫ _) ≫ _
      refine (comp_square (((σ.value r).map (X := ⟨_⟩) (Y := ⟨_⟩)
        (Path.Homotopic.Quotient.mk (I.pushPath e.as))).naturality u) ?_).trans
          (Category.assoc _ _ _).symm
      exact ((σ.unit r).hom.app ⟨I.join r e.as⟩).naturality u)
    fun {e e'} p => by
      induction p using Quotient.inductionOn with
      | _ p => exact NatTrans.ext (funext fun X => congrArg Iso.hom (transport_pushAt I σ p X))
  relabel_comm τ := by
    ext e X
    exact congrArg Iso.hom (relabel_pushAt I σ τ e.as X)
  fuse_comm r := by
    ext e X
    exact congrArg Iso.hom (fuse_pushAt I σ e.as X)
  unit_comm r := by
    ext e X
    exact congrArg Iso.hom (unit_pushAt I σ e.as X)

end Canon.MarkedInterval

end
