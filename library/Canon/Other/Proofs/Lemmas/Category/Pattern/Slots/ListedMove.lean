import Canon.Other.Proofs.Lemmas.Category.FreeModules.Whisker
import Canon.Other.Proofs.Lemmas.Category.Braided.PermutationBraid
import Canon.Other.Proofs.Lemmas.Combinatorics.KeyList

/-!
# Moves of labelled keys in free modules

Labelled indices with keys stand for the free module on the product of the labels, in increasing
order of the keys. A change of the keys is the positive braid of the inverted pairs, and an index
jumps round a handle by coming to the front beneath the others, jumping there, and going back.

## Main definitions

* `Canon.ListedMove.value`, `Canon.ListedMove.braid`, `Canon.ListedMove.step`.

## Main results

* `Canon.ListedMove.braid_trans`: braids compose when no pair changes twice.
* `Canon.ListedMove.braid_step`: a braid commutes with a jump of an index which nothing passes.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.ListedMove

universe v u t w'

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] (a : Mon A) {r : ℕ}

/-- The free module on the product of the labels of a list of indices. -/
def value (L : List (Fin r)) : (Fin r → A) ⥤ (actionMonad a A).Algebra :=
  tensorListFunctor A L ⋙ freeModule a

theorem value_obj (L : List (Fin r)) (X : Fin r → A) :
    (value a L).obj X = (freeModule a).obj (tensorList X L) :=
  rfl

variable {a}

/-- The head of a list jumps. -/
def jumpHead (Φ : freeModule a ≅ freeModule a) (j : Fin r) (L : List (Fin r)) :
    value a (j :: L) ≅ value a (j :: L) :=
  NatIso.ofComponents (fun X => ((freeModuleTensorIso a (tensorList X L)).app (X j)).symm ≪≫
      ((moduleRightAction a).obj (tensorList X L)).mapIso (Φ.app (X j)) ≪≫
      (freeModuleTensorIso a (tensorList X L)).app (X j))
    fun {X Y} φ => by
      show (freeModule a).map (φ j ⊗ₘ tensorListMap φ L) ≫
          freeModuleTensorMap a (Φ.hom.app (Y j)) (tensorList Y L) =
        freeModuleTensorMap a (Φ.hom.app (X j)) (tensorList X L) ≫
          (freeModule a).map (φ j ⊗ₘ tensorListMap φ L)
      rw [tensorHom_def', Functor.map_comp, Category.assoc, ← freeModuleTensorMap_map,
        ← freeModuleTensorMap_comp, Φ.hom.naturality, freeModuleTensorMap_comp,
        ← reassoc_of% freeModuleTensorMap_naturality a (Φ.hom.app (X j)) (tensorListMap φ L)]

theorem jumpHead_app (Φ : freeModule a ≅ freeModule a) (j : Fin r) (L : List (Fin r))
    (X : Fin r → A) :
    (jumpHead Φ j L).hom.app X = freeModuleTensorMap a (Φ.hom.app (X j)) (tensorList X L) :=
  rfl

variable [BraidedCategory A]

variable (a) in
/-- The positive braid of a rearrangement, on free modules. -/
def listMap {L M : List (Fin r)} (h : L.Perm M) : value a L ≅ value a M :=
  Functor.isoWhiskerRight (positiveBraidNatIso A h) (freeModule a)

theorem listMap_app {L M : List (Fin r)} (h : L.Perm M) (X : Fin r → A) :
    (listMap a h).hom.app X = (freeModule a).map (positiveBraid X h).hom :=
  rfl

theorem listMap_refl {L : List (Fin r)} (hL : L.Nodup) :
    listMap a (List.Perm.refl L) = Iso.refl _ := by
  ext X : 3
  exact (congrArg (fun i => (freeModule a).map (Iso.hom i))
    (positiveBraid_refl (f := X) hL (List.Perm.refl L))).trans ((freeModule a).map_id _)

theorem listMap_trans {L M N : List (Fin r)} (h : L.Perm M) (h' : M.Perm N) (hL : L.Nodup)
    (hne : ∀ i j, L.idxOf i < L.idxOf j → M.idxOf j < M.idxOf i → N.idxOf j < N.idxOf i) :
    listMap a h ≪≫ listMap a h' = listMap a (h.trans h') := by
  ext X : 3
  refine ((freeModule a).map_comp _ _).symm.trans (congrArg (freeModule a).map
    (congrArg Iso.hom (positiveBraid_trans hL h h' fun i j hij hji => ?_)))
  have hM := h.nodup_iff.1 hL
  rw [pair_sublist_iff (h'.nodup_iff.1 hM)]
  exact ⟨h'.mem_iff.1 (hji.subset (by simp)),
    hne i j ((pair_sublist_iff hL).1 hij).2 ((pair_sublist_iff hM).1 hji).2⟩

variable {K : Type t} [LinearOrder K] {k k' k'' : Fin r → K}

variable (a) in
/-- The value at keys: the free module on the labels by increasing key. -/
abbrev keyValue (k : Fin r → K) : (Fin r → A) ⥤ (actionMonad a A).Algebra :=
  value a (keyList k)

variable (a) in
/-- The positive braid of a change of keys. -/
def braid (k k' : Fin r → K) : keyValue a k ≅ keyValue a k' :=
  listMap a (keyList_perm k k')

theorem braid_self (k : Fin r → K) : braid a k k = Iso.refl _ :=
  listMap_refl (nodup_keyList k)

/-- Braids compose when no pair changes its order twice. -/
theorem braid_trans (hk : Function.Injective k) (hk' : Function.Injective k')
    (hk'' : Function.Injective k'')
    (h : ∀ i j, k i < k j → k' j < k' i → k'' j < k'' i) :
    braid a k k' ≪≫ braid a k' k'' = braid a k k'' :=
  listMap_trans _ _ (nodup_keyList k) fun i j => by
    rw [idxOf_lt_idxOf_iff hk, idxOf_lt_idxOf_iff hk', idxOf_lt_idxOf_iff hk'']
    exact h i j

variable (a) in
/-- An index at the front, the others by increasing key, going back to its place. -/
def unfront (k k' : Fin r → K) (j : Fin r) : value a (j :: restList k j) ≅ keyValue a k' :=
  listMap a ((cons_restList_perm k j).trans (keyList_perm k k'))

/-- A jump of the index `j` from the keys `k` to the keys `k'`. -/
def step (Φ : freeModule a ≅ freeModule a) (k k' : Fin r → K) (j : Fin r) :
    keyValue a k ≅ keyValue a k' :=
  (unfront a k k j).symm ≪≫ jumpHead Φ j (restList k j) ≪≫ unfront a k k' j

omit [BraidedCategory A] in
/-- Where an index stands when `j` is put in front. -/
theorem idxOf_cons_restList_lt (hk : Function.Injective k) (j x y : Fin r) :
    (j :: restList k j).idxOf x < (j :: restList k j).idxOf y ↔
      x = j ∧ y ≠ j ∨ x ≠ j ∧ y ≠ j ∧ k x < k y := by
  by_cases hx : x = j <;> by_cases hy : y = j
  · simp [hx, hy]
  · subst hx
    simp [List.idxOf_cons_ne _ (Ne.symm hy), hy]
  · subst hy
    simp [List.idxOf_cons_ne _ (Ne.symm hx), hx]
  · rw [List.idxOf_cons_ne _ (Ne.symm hx), List.idxOf_cons_ne _ (Ne.symm hy),
      Nat.succ_lt_succ_iff]
    have key : ∀ x y, x ≠ j → y ≠ j → k x < k y →
        (restList k j).idxOf x < (restList k j).idxOf y := fun x y hx hy h => by
      by_contra hc
      rcases (not_lt.1 hc).lt_or_eq with hc | hc
      · have := List.pairwise_iff_getElem.1 ((pairwise_keyList hk).filter (fun i => decide (i ≠ j)))
          _ _ (List.idxOf_lt_length_iff.2 (mem_restList.2 hy))
          (List.idxOf_lt_length_iff.2 (mem_restList.2 hx)) hc
        rw [List.getElem_idxOf, List.getElem_idxOf] at this
        exact lt_asymm h this
      · exact h.ne (congrArg k ((List.idxOf_inj (mem_restList.2 hy)).1 hc).symm)
    refine ⟨fun h => Or.inr ⟨hx, hy, ?_⟩, fun h => ?_⟩
    · rcases lt_trichotomy (k x) (k y) with h' | h' | h'
      · exact h'
      · rw [hk h'] at h
        exact absurd h (lt_irrefl _)
      · exact absurd h (key y x hy hx h').not_gt
    · rcases h with ⟨e, -⟩ | ⟨-, -, h⟩
      · exact absurd e hx
      · exact key x y hx hy h

/-- Going back to a place and then braiding is braiding the others at the front and going back,
when what passes the index afterwards has not passed it on the way back. -/
theorem unfront_braid {k₀ k₀' : Fin r → K} (hk₀ : Function.Injective k₀)
    (hk₀' : Function.Injective k₀') (hk : Function.Injective k) (hk' : Function.Injective k')
    {j : Fin r} (h₀ : ∀ x y, x ≠ j → y ≠ j → k₀ x < k₀ y → k x < k y)
    (h₀' : ∀ x y, x ≠ j → y ≠ j → k₀' x < k₀' y → k' x < k' y)
    (hj : ∀ x, k x < k j → k' x < k' j) :
    unfront a k₀ k j ≪≫ braid a k k' =
      listMap a ((List.Perm.cons j ((keyList_perm k₀ k₀').filter _))) ≪≫ unfront a k₀' k' j := by
  have iff₀ : ∀ {k₁ k₂ : Fin r → K}, Function.Injective k₁ →
      (∀ x y, x ≠ j → y ≠ j → k₁ x < k₁ y → k₂ x < k₂ y) → ∀ x y, x ≠ j → y ≠ j →
        k₂ x < k₂ y → k₁ x < k₁ y := fun h₁ h x y hx hy hlt =>
    (lt_trichotomy _ _).resolve_right fun hc => hc.elim
      (fun e => hlt.ne (congrArg _ (h₁ e))) fun e => lt_asymm hlt (h y x hy hx e)
  refine (listMap_trans _ _ (nodup_cons_restList k₀ j) ?_).trans
    (listMap_trans _ _ (nodup_cons_restList k₀ j) ?_).symm
  · intro x y hxy hyx
    rw [idxOf_cons_restList_lt hk₀] at hxy
    rw [idxOf_lt_idxOf_iff hk] at hyx
    rw [idxOf_lt_idxOf_iff hk']
    rcases hxy with ⟨rfl, -⟩ | ⟨hx, hy, hlt⟩
    · exact hj y hyx
    · exact absurd (h₀ x y hx hy hlt) hyx.not_gt
  · intro x y hxy hyx
    change (j :: restList k₀' j).idxOf y < (j :: restList k₀' j).idxOf x at hyx
    rw [idxOf_cons_restList_lt hk₀] at hxy
    rw [idxOf_cons_restList_lt hk₀'] at hyx
    rw [idxOf_lt_idxOf_iff hk']
    rcases hyx with ⟨rfl, -⟩ | ⟨hy, hx, hlt⟩
    · rcases hxy with ⟨rfl, e⟩ | ⟨-, e, -⟩ <;> exact absurd rfl e
    · exact h₀' y x hy hx hlt

/-- A braid commutes with a jump of an index which nothing passes from before. -/
theorem braid_step (Φ : freeModule a ≅ freeModule a) {k₁ k₁' : Fin r → K} {j : Fin r}
    (hk : Function.Injective k) (hk' : Function.Injective k') (hk₁ : Function.Injective k₁)
    (hk₁' : Function.Injective k₁')
    (h₁ : ∀ x y, x ≠ j → y ≠ j → k x < k y → k₁ x < k₁ y)
    (h₁' : ∀ x y, x ≠ j → y ≠ j → k' x < k' y → k₁' x < k₁' y)
    (hj : ∀ x, k x < k j → k' x < k' j) (hj₁ : ∀ x, k₁ x < k₁ j → k₁' x < k₁' j) :
    braid a k k' ≪≫ step Φ k' k₁' j = step Φ k k₁ j ≪≫ braid a k₁ k₁' := by
  have e := unfront_braid (a := a) hk hk' hk hk' (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) hj
  have e₁ := unfront_braid (a := a) hk hk' hk₁ hk₁' h₁ h₁' hj₁
  let p : (j :: restList k j).Perm (j :: restList k' j) :=
    List.Perm.cons j ((keyList_perm k k').filter _)
  change _ = listMap a p ≪≫ _ at e e₁
  have comm : listMap a p ≪≫ jumpHead Φ j (restList k' j) =
      jumpHead Φ j (restList k j) ≪≫ listMap a p := by
    ext X : 3
    show (freeModule a).map (positiveBraid X p).hom ≫ _ =
      _ ≫ (freeModule a).map (positiveBraid X p).hom
    have hp : (positiveBraid X p).hom =
        X j ◁ (positiveBraid X ((keyList_perm k k').filter (fun i => decide (i ≠ j)))).hom :=
      positiveBraid_cons j (nodup_cons_restList k j) _
    exact (congrArg (fun q => (freeModule a).map q ≫ _) hp).trans
      ((freeModuleTensorMap_naturality a _ _).symm.trans
        (congrArg (fun q => _ ≫ (freeModule a).map q) hp).symm)
  have hb : braid a k k' ≪≫ (unfront a k' k' j).symm = (unfront a k k j).symm ≪≫ listMap a p := by
    ext1
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.eq_inv_comp]
    rw [← Category.assoc]
    exact (Iso.comp_inv_eq _).2 (congrArg Iso.hom e)
  rw [step, step, ← Iso.trans_assoc (braid a k k'), hb, Iso.trans_assoc, ← Iso.trans_assoc
    (listMap a p), comm, Iso.trans_assoc, Iso.trans_assoc, Iso.trans_assoc, e₁]

end Canon.ListedMove

end
