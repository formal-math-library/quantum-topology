import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternAction.Evaluation
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.JumpBlock

/-!
# The slide at the marked interval on lists

Two objects acting one after the other on the free module on labelled indices, then the two new
indices exchanged in their numbering and merged into one, is the associativity of the action
followed by their product acting.

## Main results

* `Canon.freeModuleAppendIso_append`: acting twice.
* `Canon.appendZero_appendZero_eq`: the lists of the slide.
* `Canon.ListedMove.appendObjIso_slide`: the identity.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {r : ℕ}

/-- Acting twice on a free module is acting with the product. -/
theorem freeModuleAppendIso_append (a : Mon A) {P Q x c d : A} (p : P ≅ x ⊗ c) (q : Q ≅ P ⊗ d) :
    ((moduleRightAction a).obj d).map (freeModuleAppendIso a c p).hom ≫
        (freeModuleAppendIso a d q).hom =
      (moduleRightActionTensorIso a c d).hom.app ((freeModule a).obj x) ≫
        (freeModuleAppendIso a (c ⊗ d) (q ≪≫ whiskerRightIso p d ≪≫ α_ x c d)).hom := by
  refine Monad.Algebra.Hom.ext ?_
  show ((α_ a.X x c).hom ≫ a.X ◁ p.inv) ▷ d ≫ (α_ a.X P d).hom ≫ a.X ◁ q.inv =
    (α_ (a.X ⊗ x) c d).hom ≫ (α_ a.X x (c ⊗ d)).hom ≫
      a.X ◁ ((((α_ x c d).inv ≫ p.inv ▷ d)) ≫ q.inv)
  monoidal

/-- A map of generators absorbed by the identification. -/
theorem freeModuleAppendIso_comp_map (a : Mon A) {P Q x c : A} (g : Q ≅ P) (p : P ≅ x ⊗ c) :
    (freeModuleAppendIso a c p).hom =
      (freeModuleAppendIso a c (g ≪≫ p)).hom ≫ (freeModule a).map g.hom := by
  refine Monad.Algebra.Hom.ext ?_
  show (α_ a.X x c).hom ≫ a.X ◁ p.inv =
    ((α_ a.X x c).hom ≫ a.X ◁ (p.inv ≫ g.inv)) ≫ a.X ◁ g.hom
  rw [Category.assoc, ← whiskerLeft_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The two new indices listed last, as the renumbering of the blocks of their merge. -/
theorem appendZero_appendZero_eq : ∀ L : List (Fin r),
    appendZero (appendZero L) =
      ((appendZero L).flatMap (DiscTuple.mergeBlocks r)).flatMap
        (DiscTuple.relabelBlocks (swapFirst r))
  | [] => rfl
  | i :: L => congrArg (i.succ.succ :: ·) (appendZero_appendZero_eq L)

/-- A block of one label in front. -/
theorem tensorListBlock_single {x R G : A} (w : R ⟶ G) :
    (x ◁ (λ_ R).inv ≫ (α_ x (𝟙_ A) R).inv) ≫ ((ρ_ x).hom ⊗ₘ w) = x ◁ w := by
  rw [tensorHom_def]
  monoidal

/-- The products along the lists of the slide agree. -/
theorem tensorListAppendZeroIso_slide (f : Fin (r + 2) → A) : ∀ L : List (Fin r),
    eqToHom (congrArg (tensorList f) (appendZero_appendZero_eq L)) ≫
        (DiscTuple.relabelListIso A (swapFirst r)
          ((appendZero L).flatMap (DiscTuple.mergeBlocks r))).hom.app f ≫
        (DiscTuple.mergeListIso A (appendZero L)).hom.app (f ∘ swapFirst r) ≫
        (tensorListAppendZeroIso ((DiscTuple.merge A r).obj (f ∘ swapFirst r)) L).hom =
      (tensorListAppendZeroIso f (appendZero L)).hom ≫
        (tensorListAppendZeroIso (fun i => f i.succ) L).hom ▷ f 0 ≫ (α_ _ _ _).hom
  | [] => by
    have key {p q : A} :
        𝟙 (p ⊗ q ⊗ 𝟙_ A) ≫ p ◁ (q ◁ 𝟙 (𝟙_ A)) ≫
            ((α_ p q (𝟙_ A)).inv ≫ (p ⊗ q) ◁ 𝟙 (𝟙_ A)) ≫
            ((ρ_ (p ⊗ q)).hom ≫ (λ_ (p ⊗ q)).inv) =
          (p ◁ ((ρ_ q).hom ≫ (λ_ q).inv) ≫ (α_ p (𝟙_ A) q).inv) ≫
            ((ρ_ p).hom ≫ (λ_ p).inv) ▷ q ≫ (α_ (𝟙_ A) p q).hom := by
      monoidal
    have h₂ : (DiscTuple.relabelListIso A (swapFirst r)
          ((appendZero []).flatMap (DiscTuple.mergeBlocks r))).hom.app f =
        f (Fin.succ 0) ◁ (f 0 ◁ 𝟙 (𝟙_ A)) :=
      ((tensorListBlockIso_cons f _ _ _ _).trans (tensorListBlock_single _)).trans
        (congrArg (f (Fin.succ 0) ◁ ·) (((tensorListBlockIso_cons f _ _ _ _).trans
          (tensorListBlock_single _)).trans (congrArg (f 0 ◁ ·) (Category.id_comp _))))
    have h₃ : (DiscTuple.mergeListIso A (appendZero [])).hom.app (f ∘ swapFirst r) =
        (α_ (f (Fin.succ 0)) (f 0) (𝟙_ A)).inv ≫ (f (Fin.succ 0) ⊗ f 0) ◁ 𝟙 (𝟙_ A) :=
      (DiscTuple.mergeListIso_zero_cons _ _).trans
        (congrArg (fun w => _ ≫ _ ◁ w) (Category.id_comp _))
    rw [h₂, h₃]
    exact key
  | i :: L => by
    have ih := tensorListAppendZeroIso_slide f L
    have key {x T U V W W' Q z : A} (e : T ⟶ U) (g : U ⟶ V) (m : V ⟶ W) (h : W ⟶ W' ⊗ z)
        {t : T ⟶ Q} {s : Q ⟶ W' ⊗ z} (w : e ≫ g ≫ m ≫ h = t ≫ s) :
        x ◁ e ≫ x ◁ g ≫ x ◁ m ≫ x ◁ h ≫ (α_ x W' z).inv = x ◁ t ≫ x ◁ s ≫ (α_ x W' z).inv := by
      rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc,
        Category.assoc, Category.assoc, w, whiskerLeft_comp, Category.assoc]
    have h₁ : eqToHom (congrArg (tensorList f) (appendZero_appendZero_eq (i :: L))) =
        f i.succ.succ ◁ eqToHom (congrArg (tensorList f) (appendZero_appendZero_eq L)) := by
      rw [whiskerLeft_eqToHom]
      rfl
    have h₂ : (DiscTuple.relabelListIso A (swapFirst r)
          ((appendZero (i :: L)).flatMap (DiscTuple.mergeBlocks r))).hom.app f =
        f i.succ.succ ◁ (DiscTuple.relabelListIso A (swapFirst r)
          ((appendZero L).flatMap (DiscTuple.mergeBlocks r))).hom.app f :=
      (tensorListBlockIso_cons f _ _ i.succ.succ _).trans (tensorListBlock_single _)
    have h₃ : (DiscTuple.mergeListIso A (appendZero (i :: L))).hom.app (f ∘ swapFirst r) =
        f i.succ.succ ◁ (DiscTuple.mergeListIso A (appendZero L)).hom.app (f ∘ swapFirst r) :=
      DiscTuple.mergeListIso_succ_cons i _ _
    rw [h₁, h₂, h₃]
    refine (key _ _ _ _ ih).trans ?_
    simp only [tensorListAppendZeroIso_cons, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
    exact (by intros; monoidal : ∀ {x T Q V b c : A} (t : T ⟶ Q ⊗ c) (s : Q ⟶ V ⊗ b),
      x ◁ t ≫ x ◁ (s ▷ c ≫ (α_ V b c).hom) ≫ (α_ x V (b ⊗ c)).inv =
        (x ◁ t ≫ (α_ x Q c).inv) ≫ (x ◁ s ≫ (α_ x V b).inv) ▷ c ≫ (α_ (x ⊗ V) b c).hom) _ _

namespace ListedMove

variable (a : Mon A) {L : List (Fin r)} {L₁ L₃ : List (Fin (r + 1))} {L₂ : List (Fin (r + 2))}

/-- Two objects acting in succession, exchanged in their numbering and merged: the associativity
and then their product. -/
theorem appendObjIso_slide (h₁ : L₁ = appendZero L) (h₂ : L₂ = appendZero L₁)
    (hr : L₂ = (L₁.flatMap (DiscTuple.mergeBlocks r)).flatMap
      (DiscTuple.relabelBlocks (swapFirst r)))
    (c d : A) (X : Fin r → A) :
    ((moduleRightAction a).obj d).map (appendObjIso a h₁ c X).hom ≫
        (appendObjIso a h₂ d (Fin.cons c X)).hom ≫
        (blockValueIso a (DiscTuple.relabelBlockIso A (swapFirst r)) hr).hom.app
          (Fin.cons d (Fin.cons c X)) ≫
        (blockValueIso a (DiscTuple.mergeBlockIso A) (rfl : L₁.flatMap _ = _)).hom.app
          ((Fin.cons d (Fin.cons c X) : Fin (r + 2) → A) ∘ swapFirst r) =
      (moduleRightActionTensorIso a c d).hom.app ((value a L).obj X) ≫
        (appendObjIso a h₁ (c ⊗ d) X).hom := by
  subst h₁ h₂
  let f : Fin (r + 2) → A := Fin.cons d (Fin.cons c X)
  let g : tensorList f (appendZero (appendZero L)) ≅
      tensorList ((DiscTuple.merge A r).obj (f ∘ swapFirst r)) (appendZero L) :=
    eqToIso (congrArg (tensorList f) hr) ≪≫
      (DiscTuple.relabelListIso A (swapFirst r) _).app f ≪≫
      (DiscTuple.mergeListIso A (appendZero L)).app (f ∘ swapFirst r)
  have hg : g ≪≫ tensorListConsIso (rfl : appendZero L = _) (c ⊗ d) X =
      tensorListConsIso (rfl : appendZero (appendZero L) = _) d (Fin.cons c X) ≪≫
        whiskerRightIso (tensorListConsIso (rfl : appendZero L = _) c X) d ≪≫ α_ _ c d := by
    refine Iso.ext ?_
    show (eqToHom (congrArg (tensorList f) hr) ≫
        (DiscTuple.relabelListIso A (swapFirst r) _).hom.app f ≫
        (DiscTuple.mergeListIso A (appendZero L)).hom.app (f ∘ swapFirst r)) ≫
          (tensorListConsIso (rfl : appendZero L = _) (c ⊗ d) X).hom =
      (tensorListConsIso (rfl : appendZero (appendZero L) = _) d (Fin.cons c X)).hom ≫
        (tensorListConsIso (rfl : appendZero L = _) c X).hom ▷ d ≫ (α_ _ c d).hom
    rw [tensorListConsIso_rfl, tensorListConsIso_rfl, tensorListConsIso_rfl]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
      (tensorListAppendZeroIso_slide f L))
  have key {P Q R : A} (e : P ⟶ Q) (m : Q ⟶ R) {S : A} (n : R ⟶ S) :
      (e ≫ m) ≫ 𝟙 R ≫ n = e ≫ m ≫ n := by simp
  have hb : (blockValueIso a (DiscTuple.relabelBlockIso A (swapFirst r)) hr).hom.app f ≫
      (blockValueIso a (DiscTuple.mergeBlockIso A)
        (rfl : (appendZero L).flatMap (DiscTuple.mergeBlocks r) = _)).hom.app (f ∘ swapFirst r) =
      (freeModule a).map g.hom :=
    (congrArg₂ (· ≫ ·) (blockValueIso_app _ hr f) (blockValueIso_app _ _ _)).trans
      (((freeModule a).map_comp _ _).symm.trans (congrArg (freeModule a).map (key _ _ _)))
  refine (congrArg (fun t => _ ≫ _ ≫ t) hb).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (freeModuleAppendIso_append a
    (tensorListConsIso (rfl : appendZero L = _) c X)
    (tensorListConsIso (rfl : appendZero (appendZero L) = _) d (Fin.cons c X))))).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  rw [← hg]
  exact (freeModuleAppendIso_comp_map a g
    (tensorListConsIso (rfl : appendZero L = _) (c ⊗ d) X)).symm

end ListedMove

end Canon

end
