import Canon.Other.Proofs.FactorizationHomology.BoundaryAction
import Canon.Other.Proofs.Lemmas.Category.Pattern.Slots.ListedMove

/-!
# A last label for the action from the right

The free module on labelled indices, acted on by an object, is the free module with that object as
the label of a new first index listed last. Positive braids, jumps and steps of the old indices
commute with this identification, as none of them moves the new index.

## Main definitions

* `Canon.appendZero`: indices moved up by one, then the new index.
* `Canon.ListedMove.appendIso`: the identification.
* `Canon.ListedMove.IsAppended`: commuting with it.

## Main results

* `Canon.keyList_eq_appendZero`: a new index with the greatest key is listed last.
* `Canon.ListedMove.isAppended_listMap`, `Canon.ListedMove.isAppended_step`
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe v u w t

variable {r : ℕ}

/-- A list of indices moved up by one, followed by the new index. -/
abbrev appendZero (L : List (Fin r)) : List (Fin (r + 1)) := L.map Fin.succ ++ [0]

/-- The new index is not repeated. -/
theorem nodup_appendZero {L : List (Fin r)} (hL : L.Nodup) : (appendZero L).Nodup :=
  List.nodup_append.2 ⟨hL.map (Fin.succ_injective _), List.nodup_singleton _,
    fun a ha b hb h => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
      exact Fin.succ_ne_zero i (h.trans (List.mem_singleton.1 hb))⟩

section Keys

variable {K : Type w} [LinearOrder K] {k : Fin r → K} {k' : Fin (r + 1) → K}

/-- A new index with the greatest key is listed last, after the others in their order. -/
theorem keyList_eq_appendZero (hk : Function.Injective k) (hk' : Function.Injective k')
    (h : ∀ i j, k i < k j → k' i.succ < k' j.succ) (h₀ : ∀ i : Fin r, k' i.succ < k' 0) :
    keyList k' = appendZero (keyList k) := by
  refine (keyList_eq_iff hk').2 ⟨List.pairwise_append.2
    ⟨List.pairwise_map.2 ((pairwise_keyList hk).imp (h _ _)), List.pairwise_singleton _ _,
      fun a ha b hb => ?_⟩, fun i => ?_⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_singleton.1 hb]
    exact h₀ i
  · induction i using Fin.cases with
    | zero => simp
    | succ i => simp [mem_keyList]

/-- The list without an old index, when the new one is listed last. -/
theorem restList_eq_appendZero (h : keyList k' = appendZero (keyList k)) (j : Fin r) :
    restList k' j.succ = appendZero (restList k j) := by
  simp [restList, h, appendZero, List.filter_map, Function.comp_def, Fin.succ_ne_zero, Ne.symm]

end Keys

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] (f : Fin (r + 1) → A)

/-- The product of a list with the new index last is the product of the others tensored with the
new label. -/
def tensorListAppendZeroIso : ∀ L : List (Fin r),
    tensorList f (appendZero L) ≅ tensorList (fun i => f i.succ) L ⊗ f 0
  | [] => ρ_ (f 0) ≪≫ (λ_ (f 0)).symm
  | j :: L => whiskerLeftIso (f j.succ) (tensorListAppendZeroIso L) ≪≫ (α_ _ _ _).symm

@[simp]
theorem tensorListAppendZeroIso_cons (j : Fin r) (L : List (Fin r)) :
    tensorListAppendZeroIso f (j :: L) =
      whiskerLeftIso (f j.succ) (tensorListAppendZeroIso f L) ≪≫ (α_ _ _ _).symm :=
  rfl

/-- It is the rebracketing of a concatenation. -/
theorem tensorListAppendZeroIso_eq : ∀ L : List (Fin r),
    (tensorListAppendZeroIso f L).hom =
      (tensorListAppendIso f (L.map Fin.succ) [0]).hom ≫
        ((tensorListRelabelIso f Fin.succ L).hom ⊗ₘ (ρ_ (f 0)).hom)
  | [] => by
    show (ρ_ (f 0)).hom ≫ (λ_ (f 0)).inv =
      (λ_ (f 0 ⊗ 𝟙_ A)).inv ≫ (𝟙 (𝟙_ A) ⊗ₘ (ρ_ (f 0)).hom)
    rw [id_tensorHom, leftUnitor_inv_naturality]
  | j :: L => by
    have key {x L₁ L₂ M₁ M₂ T : A} (p : T ⟶ L₁ ⊗ M₁) (g : L₁ ⟶ L₂) (h : M₁ ⟶ M₂) :
        x ◁ (p ≫ (g ⊗ₘ h)) ≫ (α_ x L₂ M₂).inv =
          (x ◁ p ≫ (α_ x L₁ M₁).inv) ≫ ((x ◁ g) ⊗ₘ h) := by
      rw [tensorHom_def, tensorHom_def]
      monoidal
    rw [tensorListAppendZeroIso_cons, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
      tensorListAppendZeroIso_eq L]
    exact key _ _ _

/-- The identification is natural in the labels. -/
theorem tensorListAppendZeroIso_naturality {f g : Fin (r + 1) → A} (η : ∀ i, f i ⟶ g i) :
    ∀ L : List (Fin r), tensorListMap η (appendZero L) ≫ (tensorListAppendZeroIso g L).hom =
      (tensorListAppendZeroIso f L).hom ≫
        (tensorListMap (f := fun i => f i.succ) (g := fun i => g i.succ) (fun i => η i.succ) L ⊗ₘ
          η 0)
  | [] => by
    show (η 0 ⊗ₘ 𝟙 (𝟙_ A)) ≫ (ρ_ (g 0)).hom ≫ (λ_ (g 0)).inv =
      ((ρ_ (f 0)).hom ≫ (λ_ (f 0)).inv) ≫ (𝟙 (𝟙_ A) ⊗ₘ η 0)
    simp
  | _ :: L => associator_inv_square (tensorListAppendZeroIso_naturality η L)

/-- The positive braid of the old indices with the new one kept last. -/
theorem positiveBraid_appendZero [BraidedCategory A] {L M : List (Fin r)} (hL : L.Nodup)
    (h : L.Perm M) (h' : (appendZero L).Perm (appendZero M)) :
    (positiveBraid f h').hom ≫ (tensorListAppendZeroIso f M).hom =
      (tensorListAppendZeroIso f L).hom ≫
        (positiveBraid (fun i => f i.succ) h).hom ▷ f 0 := by
  simp only [tensorListAppendZeroIso_eq]
  rw [← Category.assoc, show positiveBraid f h' =
      positiveBraid f ((h.map Fin.succ).append (List.Perm.refl [0])) from rfl,
    positiveBraid_append (nodup_appendZero hL) (h.map Fin.succ) (List.Perm.refl [0]),
    positiveBraid_refl (List.nodup_singleton _) (List.Perm.refl [0]), Category.assoc,
    Category.assoc]
  congr 1
  have key {P P' Q Q' z z' : A} (p : P ⟶ P') (q : Q ⟶ Q') (r₁ : P ⟶ Q) (r₂ : P' ⟶ Q')
      (e : z ⟶ z') (w : p ≫ r₂ = r₁ ≫ q) :
      (p ⊗ₘ 𝟙 z) ≫ (r₂ ⊗ₘ e) = (r₁ ⊗ₘ e) ≫ q ▷ z' := by
    rw [tensorHom_comp_tensorHom, w, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id,
      Category.id_comp]
  exact key _ _ _ _ _ (positiveBraid_map Fin.succ (hL.map (Fin.succ_injective _)) h)

/-- The product of a list with the new index last, for labels put after a first one. -/
def tensorListConsIso {L' : List (Fin (r + 1))} {L : List (Fin r)} (h : L' = appendZero L) (c : A)
    (X : Fin r → A) : tensorList (Fin.cons c X) L' ≅ tensorList X L ⊗ c :=
  eqToIso (congrArg (tensorList (Fin.cons c X)) h) ≪≫ tensorListAppendZeroIso (Fin.cons c X) L

theorem tensorListConsIso_rfl (L : List (Fin r)) (c : A) (X : Fin r → A) :
    (tensorListConsIso (rfl : appendZero L = _) c X).hom =
      (tensorListAppendZeroIso (Fin.cons c X) L).hom :=
  Category.id_comp _

/-- An object acting on a free module, as the free module on a product identified with the tensor
product by `p`. -/
def freeModuleAppendIso (a : Mon A) {P x : A} (c : A) (p : P ≅ x ⊗ c) :
    ((moduleRightAction a).obj c).obj ((freeModule a).obj x) ≅ (freeModule a).obj P :=
  (freeModuleTensorIso a c).app x ≪≫ (freeModule a).mapIso p.symm

/-- It is natural in the generators. -/
theorem freeModuleAppendIso_map (a : Mon A) {P Q x y c : A} (g : x ⟶ y) (g' : P ⟶ Q)
    (p : P ≅ x ⊗ c) (q : Q ≅ y ⊗ c) (h : g' ≫ q.hom = p.hom ≫ g ▷ c) :
    ((moduleRightAction a).obj c).map ((freeModule a).map g) ≫ (freeModuleAppendIso a c q).hom =
      (freeModuleAppendIso a c p).hom ≫ (freeModule a).map g' := by
  refine Monad.Algebra.Hom.ext ?_
  show (a.X ◁ g) ▷ c ≫ (α_ a.X y c).hom ≫ a.X ◁ q.inv =
    ((α_ a.X x c).hom ≫ a.X ◁ p.inv) ≫ a.X ◁ g'
  rw [associator_naturality_middle_assoc, Category.assoc, ← whiskerLeft_comp, ← whiskerLeft_comp,
    (Iso.eq_inv_comp p).2 (((Iso.eq_comp_inv q).2 h).trans (Category.assoc _ _ _)).symm]

/-- It is natural in the acting object. -/
theorem freeModuleAppendIso_object (a : Mon A) {P Q x c d : A} (g : c ⟶ d) (g' : P ⟶ Q)
    (p : P ≅ x ⊗ c) (q : Q ≅ x ⊗ d) (h : g' ≫ q.hom = p.hom ≫ x ◁ g) :
    ((moduleRightAction a).map g).app ((freeModule a).obj x) ≫ (freeModuleAppendIso a d q).hom =
      (freeModuleAppendIso a c p).hom ≫ (freeModule a).map g' := by
  refine Monad.Algebra.Hom.ext ?_
  show (a.X ⊗ x) ◁ g ≫ (α_ a.X x d).hom ≫ a.X ◁ q.inv =
    ((α_ a.X x c).hom ≫ a.X ◁ p.inv) ≫ a.X ◁ g'
  rw [associator_naturality_right_assoc, Category.assoc, ← whiskerLeft_comp, ← whiskerLeft_comp,
    (Iso.eq_inv_comp p).2 (((Iso.eq_comp_inv q).2 h).trans (Category.assoc _ _ _)).symm]

/-- It takes a tensored map to the map tensored with all further factors. -/
theorem freeModuleAppendIso_tensorMap (a : Mon A) {P Q x c : A}
    (φ : (freeModule a).obj x ⟶ (freeModule a).obj x) (i : P ≅ Q ⊗ c) :
    ((moduleRightAction a).obj c).map (freeModuleTensorMap a φ Q) ≫
        (freeModuleAppendIso a c (whiskerLeftIso x i ≪≫ (α_ x Q c).symm)).hom =
      (freeModuleAppendIso a c (whiskerLeftIso x i ≪≫ (α_ x Q c).symm)).hom ≫
        freeModuleTensorMap a φ P := by
  let t := (freeModuleTensorIso a c).app (x ⊗ Q)
  have e₁ : ((moduleRightAction a).obj c).map (freeModuleTensorMap a φ Q) ≫ t.hom =
      t.hom ≫ freeModuleTensorMap a (freeModuleTensorMap a φ Q) c :=
    (t.hom_inv_id_assoc _).symm
  have e₂ : freeModuleTensorMap a (freeModuleTensorMap a φ Q) c ≫
      (freeModule a).map ((α_ x Q c).hom ≫ x ◁ i.inv) =
      (freeModule a).map ((α_ x Q c).hom ≫ x ◁ i.inv) ≫ freeModuleTensorMap a φ P := by
    rw [Functor.map_comp, reassoc_of% freeModuleTensorMap_tensor,
      freeModuleTensorMap_naturality, Category.assoc]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₂).trans (Category.assoc _ _ _).symm)))

namespace ListedMove

variable (a : Mon A) {L M N : List (Fin r)} {L' M' N' : List (Fin (r + 1))}

/-- An object acting on the free module on labelled indices, as the free module with it as the
label of the new last index. -/
def appendObjIso (h : L' = appendZero L) (c : A) (X : Fin r → A) :
    ((moduleRightAction a).obj c).obj ((value a L).obj X) ≅ (value a L').obj (Fin.cons c X) :=
  freeModuleAppendIso a c (tensorListConsIso h c X)

/-- It is natural in the labels. -/
theorem appendObjIso_naturality (h : L' = appendZero L) (c : A) {X Y : Fin r → A} (φ : X ⟶ Y) :
    ((moduleRightAction a).obj c).map ((value a L).map φ) ≫ (appendObjIso a h c Y).hom =
      (appendObjIso a h c X).hom ≫
        (value a L').map (((DiscTuple.prepend A r).obj c).map φ) := by
  subst h
  refine freeModuleAppendIso_map a _ _ _ _ ?_
  rw [tensorListConsIso_rfl, tensorListConsIso_rfl]
  exact (tensorListAppendZeroIso_naturality (((DiscTuple.prepend A r).obj c).map φ) L).trans
    (congrArg (_ ≫ ·) (tensorHom_id _ _))

/-- It is natural in the acting object. -/
theorem appendObjIso_naturality_object (h : L' = appendZero L) {c d : A} (g : c ⟶ d)
    (X : Fin r → A) :
    ((moduleRightAction a).map g).app ((value a L).obj X) ≫ (appendObjIso a h d X).hom =
      (appendObjIso a h c X).hom ≫
        (value a L').map (((DiscTuple.prepend A r).map g).app X) := by
  subst h
  refine freeModuleAppendIso_object a g _ _ _ ?_
  rw [tensorListConsIso_rfl, tensorListConsIso_rfl]
  exact (tensorListAppendZeroIso_naturality (((DiscTuple.prepend A r).map g).app X) L).trans
    (congrArg (_ ≫ ·)
      ((congrArg (· ⊗ₘ _) (tensorListMap_id L)).trans (id_tensorHom _ _)))

/-- An object acting on the free module on labelled indices, naturally in the labels. -/
def appendIso (h : L' = appendZero L) (c : A) :
    value a L ⋙ (moduleRightAction a).obj c ≅ (DiscTuple.prepend A r).obj c ⋙ value a L' :=
  NatIso.ofComponents (appendObjIso a h c) (appendObjIso_naturality a h c)

variable {a}

/-- A map of values on the old indices commutes with appending the new one to a map on all. -/
def IsAppended (hL : L' = appendZero L) (hM : M' = appendZero M) (τ : value a L ⟶ value a M)
    (τ' : value a L' ⟶ value a M') : Prop :=
  ∀ (c : A) (X : Fin r → A),
    ((moduleRightAction a).obj c).map (τ.app X) ≫ (appendObjIso a hM c X).hom =
      (appendObjIso a hL c X).hom ≫ τ'.app (Fin.cons c X)

namespace IsAppended

variable {hL : L' = appendZero L} {hM : M' = appendZero M} {hN : N' = appendZero N}

/-- Composites of appended maps are appended. -/
theorem comp {τ : value a L ⟶ value a M} {τ' : value a L' ⟶ value a M'}
    {σ : value a M ⟶ value a N} {σ' : value a M' ⟶ value a N'}
    (h : IsAppended hL hM τ τ') (h' : IsAppended hM hN σ σ') :
    IsAppended hL hN (τ ≫ σ) (τ' ≫ σ') := fun c X => by
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.map_comp, Category.assoc, h' c X,
    ← Category.assoc, h c X, Category.assoc]

/-- Inverses of appended maps are appended. -/
theorem symm {τ : value a L ≅ value a M} {τ' : value a L' ≅ value a M'}
    (h : IsAppended hL hM τ.hom τ'.hom) : IsAppended hM hL τ.inv τ'.inv := fun c X => by
  have h₁ : ((moduleRightAction a).obj c).map (τ.inv.app X) ≫
      ((moduleRightAction a).obj c).map (τ.hom.app X) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  rw [← cancel_mono (τ'.hom.app (Fin.cons c X)), Category.assoc, ← h c X, ← Category.assoc, h₁,
    Category.id_comp, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

end IsAppended

/-- A map of the labels which keeps the new label is appended. -/
theorem isAppended_map (hL : L' = appendZero L) (η : ∀ X : Fin r → A, ∀ i, X i ⟶ X i)
    (η' : ∀ Y : Fin (r + 1) → A, ∀ i, Y i ⟶ Y i) (h₀ : ∀ Y, η' Y 0 = 𝟙 (Y 0))
    (hs : ∀ (Y : Fin (r + 1) → A) i, η' Y i.succ = η (fun j => Y j.succ) i)
    {τ : value a L ⟶ value a L} {τ' : value a L' ⟶ value a L'}
    (hτ : ∀ X, τ.app X = (freeModule a).map (tensorListMap (η X) L))
    (hτ' : ∀ Y, τ'.app Y = (freeModule a).map (tensorListMap (η' Y) L')) :
    IsAppended hL hL τ τ' := by
  intro c X
  subst hL
  rw [hτ, hτ']
  refine freeModuleAppendIso_map a _ _ _ _ ?_
  rw [tensorListConsIso_rfl]
  refine (tensorListAppendZeroIso_naturality (η' (Fin.cons c X)) L).trans (congrArg (_ ≫ ·) ?_)
  exact (congrArg₂ (· ⊗ₘ ·) (congrArg (tensorListMap · L) (funext (hs _))) (h₀ _)).trans
    (tensorHom_id _ _)

/-- A jump of an old index at the front is appended. -/
theorem isAppended_jumpHead (hL : L' = appendZero L) (Φ : freeModule a ≅ freeModule a) (j : Fin r) :
    IsAppended (L := j :: L) (M := j :: L) (congrArg (j.succ :: ·) hL) (congrArg (j.succ :: ·) hL)
      (jumpHead Φ j L).hom (jumpHead Φ j.succ L').hom := by
  intro c X
  subst hL
  have e : tensorListConsIso (rfl : appendZero (j :: L) = _) c X =
      whiskerLeftIso (X j) (tensorListAppendZeroIso (Fin.cons c X) L) ≪≫ (α_ _ _ _).symm :=
    Iso.ext (tensorListConsIso_rfl _ c X)
  rw [jumpHead_app, jumpHead_app]
  change _ ≫ (freeModuleAppendIso a c _).hom = (freeModuleAppendIso a c _).hom ≫ _
  rw [e]
  exact freeModuleAppendIso_tensorMap a (Φ.hom.app (X j))
    (tensorListAppendZeroIso (Fin.cons c X) L)

variable [BraidedCategory A]

/-- Positive braids of the old indices are appended. -/
theorem isAppended_listMap (hL : L' = appendZero L) (hM : M' = appendZero M) (hLn : L.Nodup)
    (h : L.Perm M) (h' : L'.Perm M') :
    IsAppended hL hM (listMap a h).hom (listMap a h').hom := by
  intro c X
  subst hL hM
  rw [listMap_app, listMap_app]
  refine freeModuleAppendIso_map a _ _ _ _ ?_
  rw [tensorListConsIso_rfl, tensorListConsIso_rfl]
  exact positiveBraid_appendZero (Fin.cons c X) hLn h h'

variable {K : Type t} [LinearOrder K] {k₁ k₂ : Fin r → K} {k₁' k₂' : Fin (r + 1) → K}

/-- A change of keys which keeps the new index last is appended. -/
theorem isAppended_braid (h₁ : keyList k₁' = appendZero (keyList k₁))
    (h₂ : keyList k₂' = appendZero (keyList k₂)) :
    IsAppended h₁ h₂ (braid a k₁ k₂).hom (braid a k₁' k₂').hom :=
  isAppended_listMap h₁ h₂ (nodup_keyList k₁) _ _

/-- A step of an old index, the new one staying last, is appended. -/
theorem isAppended_step (h₁ : keyList k₁' = appendZero (keyList k₁))
    (h₂ : keyList k₂' = appendZero (keyList k₂)) (Φ : freeModule a ≅ freeModule a) (j : Fin r) :
    IsAppended h₁ h₂ (step Φ k₁ k₂ j).hom (step Φ k₁' k₂' j.succ).hom := by
  have hr : j.succ :: restList k₁' j.succ = appendZero (j :: restList k₁ j) :=
    congrArg (j.succ :: ·) (restList_eq_appendZero h₁ j)
  exact (IsAppended.symm (isAppended_listMap (a := a) hr h₁ (nodup_cons_restList k₁ j) _ _)).comp
    ((isAppended_jumpHead (restList_eq_appendZero h₁ j) Φ j).comp
      (isAppended_listMap hr h₂ (nodup_cons_restList k₁ j) _ _))

end ListedMove

end Canon

end
