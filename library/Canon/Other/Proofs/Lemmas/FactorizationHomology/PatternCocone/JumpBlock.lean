import Canon.Other.Proofs.Lemmas.Category.Pattern.Slots.ListedMove
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.ListBlock

/-!
# Braids and jumps of blocks of keys

When every disc consists of a block of discs whose keys are neighbours, braids of keys and jumps
of a disc which is a block of its own commute with the identification of the blocks.

## Main definitions

* `Canon.ListedMove.blockValueIso`: values at lists of blocks.

## Main results

* `Canon.ListedMove.listMap_blockValueIso`, `Canon.ListedMove.braid_blockValueIso`: braids;
* `Canon.ListedMove.step_blockValueIso`: jumps of a disc which is a block of its own.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.ListedMove

universe v u t t'

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {a : Mon A} {r r' : ℕ}
  {B : Fin r → List (Fin r')} {G : (Fin r' → A) ⥤ (Fin r → A)}
  (e : ∀ b, tensorListFunctor A (B b) ≅ G ⋙ Pi.eval (fun _ => A) b)

variable (a) in
/-- The value at a list of blocks is the value at the list for the tuple of their products. -/
def blockValueIso {L : List (Fin r)} {L' : List (Fin r')} (h : L' = L.flatMap B) :
    value a L' ≅ G ⋙ value a L :=
  eqToIso (congrArg (value a) h) ≪≫
    Functor.isoWhiskerRight (DiscTuple.blocksListIso e L) (freeModule a)

theorem blockValueIso_app {L : List (Fin r)} {L' : List (Fin r')} (h : L' = L.flatMap B)
    (X : Fin r' → A) :
    (blockValueIso a e h).hom.app X = (freeModule a).map
      (eqToHom (congrArg (tensorList X) h) ≫ (DiscTuple.blocksListIso e L).hom.app X) := by
  subst h
  exact (Category.id_comp _).trans (congrArg (freeModule a).map (Category.id_comp _).symm)

/-- The map from the object of a disc to that of the block of the disc alone. -/
def singleBlockHom {b : Fin r} (e₀ : ∀ X : Fin r' → A, tensorList X (B b) ⟶ G.obj X b) {i : Fin r'}
    (hb : B b = [i]) (X : Fin r' → A) : X i ⟶ G.obj X b :=
  (ρ_ (X i)).inv ≫ eqToHom (congrArg (tensorList X) hb.symm) ≫ e₀ X

/-- A block of one disc in front. -/
theorem blocksListIso_single_cons {b : Fin r} {i : Fin r'} (hb : B b = [i]) (L : List (Fin r))
    (X : Fin r' → A) (h : i :: L.flatMap B = (b :: L).flatMap B) :
    eqToHom (congrArg (tensorList X) h) ≫ (DiscTuple.blocksListIso e (b :: L)).hom.app X =
      singleBlockHom (fun Y => (e b).hom.app Y) hb X ▷ tensorList X (L.flatMap B) ≫
        G.obj X b ◁ (DiscTuple.blocksListIso e L).hom.app X := by
  rw [show (DiscTuple.blocksListIso e (b :: L)).hom.app X = _ from
    tensorListBlockIso_cons X B (fun b => (e b).app X) b L]
  have key : ∀ (P : List (Fin r')) (hP : P = [i]) (h : i :: L.flatMap B = P ++ L.flatMap B)
      {g : A} (u : tensorList X P ⟶ g) {R : A} (w : tensorList X (L.flatMap B) ⟶ R),
      eqToHom (congrArg (tensorList X) h) ≫ (tensorListAppendIso X P (L.flatMap B)).hom ≫
          (u ⊗ₘ w) =
        ((ρ_ (X i)).inv ≫ eqToHom (congrArg (tensorList X) hP.symm) ≫ u) ▷
            tensorList X (L.flatMap B) ≫ g ◁ w := by
    intro P hP h g u R w
    subst hP
    have key' {x R g R' : A} (u : x ⊗ 𝟙_ A ⟶ g) (w : R ⟶ R') :
        𝟙 (x ⊗ R) ≫ (x ◁ (λ_ R).inv ≫ (α_ x (𝟙_ A) R).inv) ≫ (u ⊗ₘ w) =
          ((ρ_ x).inv ≫ 𝟙 (x ⊗ 𝟙_ A) ≫ u) ▷ R ≫ g ◁ w := by
      simp [tensorHom_def]
    exact key' u w
  exact key (B b) hb h _ _

variable [BraidedCategory A]

/-- Braids of blocks. -/
theorem listMap_blockValueIso {L M : List (Fin r)} {L' M' : List (Fin r')} (hL : L.Nodup)
    (hL' : L'.Nodup) (eL : L' = L.flatMap B) (eM : M' = M.flatMap B) (h : L.Perm M)
    (h' : L'.Perm M') :
    listMap a h' ≪≫ blockValueIso a e eM =
      blockValueIso a e eL ≪≫ Functor.isoWhiskerLeft G (listMap a h) := by
  subst eL eM
  ext X : 3
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, blockValueIso_app, listMap_app, eqToHom_refl]
  have key {p q q' s : A} {f : p ⟶ q} {g : q ⟶ q'} {u : p ⟶ s} {v : s ⟶ q'}
      (h : f ≫ g = u ≫ v) :
      (freeModule a).map f ≫ (freeModule a).map (𝟙 q ≫ g) =
        (freeModule a).map (𝟙 p ≫ u) ≫ (freeModule a).map v := by
    rw [Category.id_comp, Category.id_comp, ← Functor.map_comp, h, Functor.map_comp]
  exact key (DiscTuple.positiveBraid_blocksListIso e hL hL' h h' X)

omit [BraidedCategory A] in
/-- A jump of the head when it is a block of its own. -/
theorem jumpHead_blockValueIso (Φ : freeModule a ≅ freeModule a) {b : Fin r} {i : Fin r'}
    (hb : B b = [i]) {L : List (Fin r)} {L' : List (Fin r')} (eL : L' = L.flatMap B)
    (h : i :: L' = (b :: L).flatMap B) :
    jumpHead Φ i L' ≪≫ blockValueIso a e h =
      blockValueIso a e h ≪≫ Functor.isoWhiskerLeft G (jumpHead Φ b L) := by
  subst eL
  ext X : 3
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, blockValueIso_app, blocksListIso_single_cons e hb L X h, jumpHead_app]
  generalize singleBlockHom (fun Y => (e b).hom.app Y) hb X = v
  generalize (DiscTuple.blocksListIso e L).hom.app X = w
  have key {x g R R' : A} (v : x ⟶ g) (w : R ⟶ R') :
      freeModuleTensorMap a (Φ.hom.app x) R ≫ (freeModule a).map (v ▷ R ≫ g ◁ w) =
        (freeModule a).map (v ▷ R ≫ g ◁ w) ≫ freeModuleTensorMap a (Φ.hom.app g) R' := by
    rw [Functor.map_comp, ← freeModuleTensorMap_map, ← Category.assoc,
      ← freeModuleTensorMap_comp, ← Φ.hom.naturality, freeModuleTensorMap_comp, Category.assoc,
      Category.assoc, freeModuleTensorMap_naturality]
  exact key v w

variable {K : Type t} [LinearOrder K] {K' : Type t'} [LinearOrder K'] {k l : Fin r → K}
  {k' l' : Fin r' → K'}

/-- Braids of keys of blocks. -/
theorem braid_blockValueIso (hk : keyList k' = (keyList k).flatMap B)
    (hl : keyList l' = (keyList l).flatMap B) :
    braid a k' l' ≪≫ blockValueIso a e hl =
      blockValueIso a e hk ≪≫ Functor.isoWhiskerLeft G (braid a k l) :=
  listMap_blockValueIso e (nodup_keyList k) (nodup_keyList k') hk hl _ _

omit [MonoidalCategory A] [BraidedCategory A] in
/-- The list without a disc which is a block of its own consists of the other blocks. -/
theorem restList_eq_flatMap {b : Fin r} {i : Fin r'} (hb : B b = [i])
    (hi : ∀ c, c ≠ b → i ∉ B c) (hk : keyList k' = (keyList k).flatMap B) :
    restList k' i = (restList k b).flatMap B := by
  rw [restList, restList, hk]
  generalize keyList k = L
  induction L with
  | nil => rfl
  | cons c L ih =>
    rw [List.flatMap_cons, List.filter_append, ih]
    rcases eq_or_ne c b with rfl | hc
    · simp [hb]
    · rw [List.filter_cons_of_pos (by simp [hc]), List.flatMap_cons,
        List.filter_eq_self.2 fun x hx => decide_eq_true (ne_of_mem_of_not_mem hx (hi c hc))]

/-- A jump of a disc which is a block of its own. -/
theorem step_blockValueIso (Φ : freeModule a ≅ freeModule a) {b : Fin r} {i : Fin r'}
    (hb : B b = [i]) (hi : ∀ c, c ≠ b → i ∉ B c) (hk : keyList k' = (keyList k).flatMap B)
    (hl : keyList l' = (keyList l).flatMap B) :
    step Φ k' l' i ≪≫ blockValueIso a e hl =
      blockValueIso a e hk ≪≫ Functor.isoWhiskerLeft G (step Φ k l b) := by
  have hR := restList_eq_flatMap hb hi hk
  have hC : i :: restList k' i = (b :: restList k b).flatMap B := by
    rw [List.flatMap_cons, hb, hR]
    rfl
  have hn := nodup_cons_restList k b
  have hn' := nodup_cons_restList k' i
  have h₁ : unfront a k' k' i ≪≫ blockValueIso a e hk =
      blockValueIso a e hC ≪≫ Functor.isoWhiskerLeft G (unfront a k k b) :=
    listMap_blockValueIso e hn hn' hC hk _ _
  have h₂ : unfront a k' l' i ≪≫ blockValueIso a e hl =
      blockValueIso a e hC ≪≫ Functor.isoWhiskerLeft G (unfront a k l b) :=
    listMap_blockValueIso e hn hn' hC hl _ _
  have hJ := jumpHead_blockValueIso e Φ hb hR hC
  apply Iso.ext
  simp only [step, Iso.trans_hom, Iso.symm_hom, Category.assoc, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_comp]
  have e₁ := congrArg Iso.hom h₁
  have e₂ := congrArg Iso.hom h₂
  have eJ := congrArg Iso.hom hJ
  simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom] at e₁ e₂ eJ
  rw [e₂, reassoc_of% eJ, Iso.inv_comp_eq, ← Category.assoc (unfront a k' k' i).hom, e₁,
    Category.assoc, ← Functor.whiskerLeft_comp_assoc, Iso.hom_inv_id, Functor.whiskerLeft_id',
    Category.id_comp]

end Canon.ListedMove

end
