import Canon.Other.Proofs.Lemmas.Category.Pattern.Slots.ListedMoveTurn
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.JumpPair

/-!
# A full turn of two neighbours

Two neighbours which cross twice and each turn once are a full turn of the product of their labels.

## Main results

* `Canon.ListedMove.braid_braid_turnValue_merge`
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.ListedMove

universe v u t t'

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  {a : Mon A} {r : ℕ}

/-- The twist of a split first disc in front: two crossings and the twists of the halves. -/
theorem swap_swap_turnValue_front {L : List (Fin (r + 1))} (hL : (0 :: L).Nodup)
    (hs : (0 :: 1 :: L.flatMap (DiscTuple.mergeBlocks r)).Perm
      (1 :: 0 :: L.flatMap (DiscTuple.mergeBlocks r)))
    (hs' : (1 :: 0 :: L.flatMap (DiscTuple.mergeBlocks r)).Perm
      (0 :: 1 :: L.flatMap (DiscTuple.mergeBlocks r)))
    {t : Fin (r + 2) → ℤ} (h₀ : t 0 = 1) (h₁ : t 1 = 1) (ht : ∀ i : Fin r, t i.succ.succ = 0) :
    listMap a hs ≪≫ listMap a hs' ≪≫
        turnValue a t (0 :: 1 :: L.flatMap (DiscTuple.mergeBlocks r)) ≪≫
        blockValueIso a (DiscTuple.mergeBlockIso A) (L := 0 :: L)
          (L' := 0 :: 1 :: L.flatMap (DiscTuple.mergeBlocks r)) rfl =
      blockValueIso a (DiscTuple.mergeBlockIso A) (L := 0 :: L)
          (L' := 0 :: 1 :: L.flatMap (DiscTuple.mergeBlocks r)) rfl ≪≫
        Functor.isoWhiskerLeft _ (turnValue a (Pi.single 0 1) (0 :: L)) := by
  set R := L.flatMap (DiscTuple.mergeBlocks r)
  have hn : (0 :: 1 :: R).Nodup := DiscTuple.nodup_flatMap_mergeBlocks hL
  have hn' : (1 :: 0 :: R).Nodup := hs.nodup_iff.1 hn
  have hR : ∀ x ∈ R, t x = 0 := fun x hx => by
    induction x using Fin.cases with
    | zero => exact absurd hx fun h => (List.nodup_cons.1 hn).1 (List.mem_cons_of_mem _ h)
    | succ x =>
      induction x using Fin.cases with
      | zero =>
        exact absurd hx (List.nodup_cons.1 (List.nodup_cons.1 hn).2).1
      | succ i => exact ht i
  ext X : 3
  have hid : ∀ {m : ℕ} (Y : Fin m → A) (M : List (Fin m)) (s : Fin m → ℤ), (∀ x ∈ M, s x = 0) →
      tensorListMap (fun i => (twistPower (s i) (Y i)).hom) M = 𝟙 (tensorList Y M) := by
    intro m Y M s hM
    induction M with
    | nil => rfl
    | cons x M ih =>
      show (twistPower (s x) (Y x)).hom ⊗ₘ tensorListMap _ M = _
      rw [ih fun y hy => hM y (List.mem_cons_of_mem _ hy), hM x List.mem_cons_self, twistPower_zero]
      exact id_tensorHom_id _ _
  have e₀ : tensorListMap (fun i => (twistPower (t i) (X i)).hom) (0 :: 1 :: R) =
      (BalancedBraided.twist (X 0)).hom ⊗ₘ
        ((BalancedBraided.twist (X 1)).hom ⊗ₘ 𝟙 (tensorList X R)) := by
    show (twistPower (t 0) (X 0)).hom ⊗ₘ ((twistPower (t 1) (X 1)).hom ⊗ₘ tensorListMap _ R) = _
    rw [hid X R t hR, h₀, h₁, twistPower_one, twistPower_one]
  set Y := (DiscTuple.merge A r).obj X
  have e₁ : tensorListMap
      (fun b => (twistPower ((Pi.single 0 1 : Fin (r + 1) → ℤ) b) (Y b)).hom) (0 :: L) =
      (BalancedBraided.twist (X 0 ⊗ X 1)).hom ▷ tensorList Y L := by
    show (twistPower _ (Y 0)).hom ⊗ₘ tensorListMap _ L = _
    rw [hid Y L _ fun x hx => Pi.single_eq_of_ne
        (ne_of_mem_of_not_mem hx (List.nodup_cons.1 hL).1) _,
      Pi.single_eq_same, twistPower_one, tensorHom_id]
    rfl
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, listMap_app, turnValue_app]
  have key : ∀ {p q q' : A} (u : p ⟶ q) (v : q ⟶ p) (w : p ⟶ p) (m : p ⟶ q') (z : q' ⟶ q')
      (_ : m ≫ z = (u ≫ v) ≫ w ≫ m),
      (freeModule a).map u ≫ (freeModule a).map v ≫ (freeModule a).map w ≫
          (freeModule a).map (𝟙 p ≫ m) =
        (freeModule a).map (𝟙 p ≫ m) ≫ (freeModule a).map z := fun u v w m z h => by
    simp only [Category.id_comp, ← Functor.map_comp, h, Category.assoc]
  have eB := blockValueIso_app (a := a) (DiscTuple.mergeBlockIso A) (L := 0 :: L)
    (L' := 0 :: 1 :: R) rfl X
  refine (congrArg (fun g => _ ≫ _ ≫ _ ≫ g) eB).trans
    (Eq.trans ?_ (congrArg (· ≫ _) eB).symm)
  refine key _ _ _ _ _ ?_
  rw [e₀, positiveBraid_swap_front 0 1 R hn hs, positiveBraid_swap_front 1 0 R hn' hs']
  exact (congrArg (_ ≫ ·) e₁).trans (DiscTuple.twist_mergeListIso L X)

variable {K : Type t} [LinearOrder K] {K' : Type t'} [LinearOrder K'] {k : Fin (r + 1) → K}
  {k' m : Fin (r + 2) → K'}

/-- Two neighbours which exchange their places and come back, with a turn of each, turn their
product. -/
theorem braid_braid_turnValue_merge (hk' : Function.Injective k') (hm : Function.Injective m)
    (hk : keyList k' = (keyList k).flatMap (DiscTuple.mergeBlocks r))
    (hlt : ∀ x y, k' x < k' y → m y < m x → x = 0 ∧ y = 1) (h01 : k' 0 < k' 1) (h10 : m 1 < m 0)
    {t : Fin (r + 2) → ℤ} (h₀ : t 0 = 1) (h₁ : t 1 = 1) (ht : ∀ i : Fin r, t i.succ.succ = 0) :
    braid a k' m ≪≫ braid a m k' ≪≫ turnValue a t (keyList k') ≪≫
        blockValueIso a (DiscTuple.mergeBlockIso A) hk =
      blockValueIso a (DiscTuple.mergeBlockIso A) hk ≪≫
        Functor.isoWhiskerLeft _ (turnValue a (Pi.single 0 1) (keyList k)) := by
  have hn := nodup_cons_restList k 0
  set R := (restList k 0).flatMap (DiscTuple.mergeBlocks r)
  have hnd : (0 :: 1 :: R).Nodup := DiscTuple.nodup_flatMap_mergeBlocks hn
  have hnd' : (1 :: 0 :: R).Nodup := (List.Perm.swap 1 0 R).nodup_iff.1 hnd
  have p (s : Fin (r + 2) → K') : (0 :: 1 :: R).Perm (keyList s) := perm_merge k s
  have p' (s : Fin (r + 2) → K') : (1 :: 0 :: R).Perm (keyList s) :=
    (List.Perm.swap 0 1 R).trans (p s)
  have sw : ∀ x y, (0 :: 1 :: R).idxOf x < (0 :: 1 :: R).idxOf y →
      (1 :: 0 :: R).idxOf y < (1 :: 0 :: R).idxOf x → x = 0 ∧ y = 1 := by
    intro x y h h'
    have h01 : (0 : Fin (r + 2)) ≠ 1 := by simp
    rcases eq_or_ne x 0 with rfl | x0 <;> rcases eq_or_ne y 0 with rfl | y0 <;>
      (try rcases eq_or_ne x 1 with rfl | x1) <;> (try rcases eq_or_ne y 1 with rfl | y1) <;>
        simp_all [List.idxOf_cons_ne, Ne.symm]
    omega
  have lt : ∀ {x y : Fin (r + 2)}, (1 : Fin (r + 2)) = x → (0 : Fin (r + 2)) = y →
      ¬(0 :: 1 :: R).idxOf x < (0 :: 1 :: R).idxOf y := by
    rintro x y rfl rfl
    simp
  have h₁' : listMap a (p k') ≪≫ braid a k' m = listMap a (p m) :=
    listMap_trans _ _ hnd fun x y hxy hyx => by
      rw [idxOf_lt_idxOf_iff hk'] at hyx
      rw [idxOf_lt_idxOf_iff hm]
      refine (lt_trichotomy (m y) (m x)).resolve_right fun h => ?_
      rcases h with h | h
      · exact hyx.ne (congrArg k' (hm h))
      · obtain ⟨rfl, rfl⟩ := hlt y x hyx h
        exact lt rfl rfl hxy
  have h₂ : listMap a (List.Perm.swap 1 0 R) ≪≫ listMap a (p' m) = listMap a (p m) :=
    listMap_trans _ _ hnd fun x y hxy hyx => by
      obtain ⟨rfl, rfl⟩ := sw x y hxy hyx
      rwa [idxOf_lt_idxOf_iff hm]
  have h₃ : listMap a (p' m) ≪≫ braid a m k' = listMap a (p' k') :=
    listMap_trans _ _ hnd' fun x y hxy hyx => by
      rw [idxOf_lt_idxOf_iff hm] at hyx
      rw [idxOf_lt_idxOf_iff hk']
      refine (lt_trichotomy (k' y) (k' x)).resolve_right fun h => ?_
      rcases h with h | h
      · exact hyx.ne (congrArg m (hk' h))
      · obtain ⟨rfl, rfl⟩ := hlt x y h hyx
        simp at hxy
  have h₄ : listMap a (List.Perm.swap 0 1 R) ≪≫ listMap a (p k') = listMap a (p' k') :=
    listMap_trans _ _ hnd' fun x y hxy hyx => by
      obtain ⟨rfl, rfl⟩ := sw y x hyx hxy
      rwa [idxOf_lt_idxOf_iff hk']
  have h₅ := listMap_blockValueIso (a := a) (DiscTuple.mergeBlockIso A) (L' := 0 :: 1 :: R)
      hn hnd rfl hk
    ((cons_restList_perm k 0).trans (keyList_perm k k)) (p k')
  have h₆ := swap_swap_turnValue_front (a := a) hn (List.Perm.swap 1 0 R) (List.Perm.swap 0 1 R)
    h₀ h₁ ht
  have h₇ := turnValue_comm (a := a) t (listMap a (p k'))
  have h₈ := turnValue_comm (a := a) (Pi.single 0 1 : Fin (r + 1) → ℤ)
    (listMap a ((cons_restList_perm k 0).trans (keyList_perm k k)))
  refine Iso.ext ((cancel_epi (listMap a (p k')).hom).1 ?_)
  have f₁ := congrArg Iso.hom h₁'
  have f₂ := congrArg Iso.hom h₂
  have f₃ := congrArg Iso.hom h₃
  have f₄ := congrArg Iso.hom h₄
  have f₅ := congrArg Iso.hom h₅
  have f₆ := congrArg Iso.hom h₆
  have f₇ := congrArg Iso.hom h₇
  have f₈ := congrArg (Functor.whiskerLeft (DiscTuple.merge A r)) (congrArg Iso.hom h₈)
  simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_comp] at *
  rw [reassoc_of% f₅, ← f₈, ← reassoc_of% f₆, reassoc_of% f₁, ← reassoc_of% f₂, reassoc_of% f₃,
    ← reassoc_of% f₄, ← reassoc_of% f₇, f₅]

end Canon.ListedMove

end
