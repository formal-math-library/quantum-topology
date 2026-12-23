import Canon.Other.Proofs.Lemmas.Category.FreeModules.Whisker
import Canon.Other.Proofs.Lemmas.Category.Pattern.Slots.ListedMoveExchange
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.JumpBlock

/-!
# Jumps of a split disc and of the unit

For a multiplicative jump the two jumps of a split disc, the second one first, are the jump of the
product followed by the crossing which the final keys prescribe. The unit does not jump when left
out. The keys of a renumbered family and of one without its first disc are those of the blocks.

## Main results

* `Canon.ListedMove.step_step_merge`: the second of the pair jumps first;
* `Canon.ListedMove.step_addUnit`: the jump of the unit.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe v u t t'

section Keys

variable {r : ℕ} {K : Type t} [LinearOrder K]

/-- The keys without the first list the discs other than the first. -/
theorem keyList_comp_succ {k : Fin (r + 1) → K} (hk : Function.Injective k) :
    keyList (k ∘ Fin.succ) = (keyList k).flatMap (DiscTuple.addUnitBlocks r) := by
  refine (keyList_eq_iff (hk.comp (Fin.succ_injective _))).2 ⟨?_, fun i => ?_⟩
  · refine List.pairwise_flatMap.2 ⟨fun b _ => ?_, (pairwise_keyList hk).imp ?_⟩
    · induction b using Fin.cases <;> simp [DiscTuple.addUnitBlocks]
    · intro b c hbc
      induction b using Fin.cases <;> induction c using Fin.cases <;>
        simp_all [DiscTuple.addUnitBlocks]
  · exact List.mem_flatMap.2 ⟨i.succ, mem_keyList k _, by simp [DiscTuple.addUnitBlocks]⟩

/-- The keys of a renumbered family list the discs renumbered. -/
theorem keyList_relabel {k : Fin r → K} (hk : Function.Injective k) (τ : Equiv.Perm (Fin r)) :
    keyList k = (keyList (k ∘ τ)).flatMap (DiscTuple.relabelBlocks τ) := by
  refine (keyList_eq_iff hk).2 ⟨?_, fun i => ?_⟩
  · refine List.pairwise_flatMap.2 ⟨fun b _ => ?_,
      (pairwise_keyList (hk.comp τ.injective)).imp ?_⟩
    · simp [DiscTuple.relabelBlocks]
    · intro b c hbc
      simpa [DiscTuple.relabelBlocks] using hbc
  · exact List.mem_flatMap.2 ⟨τ.symm i, mem_keyList _ _, by simp [DiscTuple.relabelBlocks]⟩

end Keys

namespace ListedMove

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] {a : Mon A}
  {r : ℕ} (Φ : freeModule a ≅ freeModule a)

/-- Two jumps through intermediate places are two jumps with a crossing between. -/
theorem conj_swap {D : Type*} [Category* D] {k₀ p p' m₀ t₀ : D} {Qk : k₀ ⟶ p'} {Pk : k₀ ⟶ p}
    (J₁ : p' ⟶ p') (J₀ : p ⟶ p) {Qm : p' ⟶ m₀} {Pm : m₀ ⟶ p} (Pt : p ⟶ t₀) (s : p' ≅ p)
    (hs : Qm ≫ Pm = s.hom) (hs' : Qk = Pk ≫ s.inv) :
    (Qk ≫ J₁ ≫ Qm) ≫ Pm ≫ J₀ ≫ Pt = Pk ≫ (s.inv ≫ J₁ ≫ s.hom ≫ J₀) ≫ Pt := by
  simp [reassoc_of% hs, hs']

/-- The jump of a product is the jump of the first object and then that of the second, the first
crossing above it. -/
def IsMultiplicativeJump : Prop :=
  ∀ x y : A, Φ.hom.app (x ⊗ y) =
    freeModuleTensorMap a (Φ.hom.app x) y ≫ freeModuleWhiskerAbove a x (Φ.hom.app y)

variable {Φ}

/-- The jump of a product, the second object jumping first. -/
theorem IsMultiplicativeJump.app_tensor (hΦ : IsMultiplicativeJump Φ) (x y : A) :
    Φ.hom.app (x ⊗ y) = (freeModule a).map (β_ y x).inv ≫
      freeModuleTensorMap a (Φ.hom.app y) x ≫ (freeModule a).map (β_ y x).hom ≫
        freeModuleTensorMap a (Φ.hom.app x) y := by
  have e := Φ.hom.naturality (β_ y x).inv
  rw [hΦ y x] at e
  rw [← Category.comp_id (Φ.hom.app (x ⊗ y)),
    ← ((freeModule a).mapIso (β_ y x)).inv_hom_id, ← Category.assoc]
  simp only [Functor.mapIso_inv, Functor.mapIso_hom]
  rw [← e, freeModuleWhiskerAbove]
  simp

omit [BraidedCategory A] in
/-- Two neighbours jump, conjugated by a map of the further factors. -/
theorem tensorMap_pair {x y R R' : A} (φ : (freeModule a).obj (x ⊗ y) ⟶ (freeModule a).obj (x ⊗ y))
    (F : (freeModule a).obj (x ⊗ y ⊗ R) ⟶ (freeModule a).obj (x ⊗ y ⊗ R))
    (hF : F = (freeModule a).map (α_ x y R).inv ≫ freeModuleTensorMap a φ R ≫
      (freeModule a).map (α_ x y R).hom) (w : R ⟶ R') :
    F ≫ (freeModule a).map ((α_ x y R).inv ≫ (x ⊗ y) ◁ w) =
      (freeModule a).map ((α_ x y R).inv ≫ (x ⊗ y) ◁ w) ≫ freeModuleTensorMap a φ R' := by
  rw [hF]
  simp only [Functor.map_comp, Category.assoc, Iso.map_hom_inv_id_assoc]
  rw [freeModuleTensorMap_naturality]

omit [BraidedCategory A] in
/-- A map tensored with two further factors, rebracketed. -/
theorem tensorMap_two {x' y R : A} (φ : (freeModule a).obj x' ⟶ (freeModule a).obj x') :
    freeModuleTensorMap a φ (y ⊗ R) = (freeModule a).map (α_ x' y R).inv ≫
      freeModuleTensorMap a (freeModuleTensorMap a φ y) R ≫
        (freeModule a).map (α_ x' y R).hom := by
  rw [freeModuleTensorMap_tensor, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    (freeModule a).map_id, Category.id_comp]

variable {K : Type t} [LinearOrder K] {K' : Type t'} [LinearOrder K'] {k l : Fin (r + 1) → K}
  {k' m l' t : Fin (r + 2) → K'}

section Pair

variable (hΦ : IsMultiplicativeJump Φ) (hk' : Function.Injective k') (hm : Function.Injective m)
  (hl' : Function.Injective l') (ht : Function.Injective t)
  (hk : keyList k' = (keyList k).flatMap (DiscTuple.mergeBlocks r))
  (hl : keyList l' = (keyList l).flatMap (DiscTuple.mergeBlocks r))

omit [BraidedCategory A] [MonoidalCategory A] in
theorem perm_merge (k : Fin (r + 1) → K) (t : Fin (r + 2) → K') :
    ((0 :: restList k 0).flatMap (DiscTuple.mergeBlocks r)).Perm (keyList t) :=
  (List.perm_ext_iff_of_nodup (DiscTuple.nodup_flatMap_mergeBlocks (nodup_cons_restList k 0))
    (nodup_keyList t)).2 fun x => iff_of_true (List.mem_flatMap.2 (by
      induction x using Fin.cases with
      | zero => exact ⟨0, by simp, by simp [DiscTuple.mergeBlocks]⟩
      | succ x =>
        induction x using Fin.cases with
        | zero => exact ⟨0, by simp, by simp [DiscTuple.mergeBlocks]⟩
        | succ i =>
          exact ⟨i.succ, (cons_restList_perm k 0).mem_iff.2 (mem_keyList k _),
            by simp [DiscTuple.mergeBlocks]⟩)) (mem_keyList t x)

include hl' ht hk hl in
/-- What is left after the pair has been brought to the front and has jumped. -/
theorem step_merge_eq
    (hlt : ∀ x y, l' x < l' y → t y < t x → x = 0 ∧ y = 1)
    {p : value a ((0 :: restList k 0).flatMap (DiscTuple.mergeBlocks r)) ≅
      value a ((0 :: restList k 0).flatMap (DiscTuple.mergeBlocks r))}
    (hp : p ≪≫ blockValueIso a (DiscTuple.mergeBlockIso A) rfl =
      blockValueIso a (DiscTuple.mergeBlockIso A) rfl ≪≫
        Functor.isoWhiskerLeft _ (jumpHead Φ 0 (restList k 0))) :
    (listMap a (perm_merge k k')).symm ≪≫ p ≪≫ listMap a (perm_merge k t) =
      blockValueIso a (DiscTuple.mergeBlockIso A) hk ≪≫
        Functor.isoWhiskerLeft _ (step Φ k l 0) ≪≫
        (blockValueIso a (DiscTuple.mergeBlockIso A) hl).symm ≪≫ braid a l' t := by
  have hn := nodup_cons_restList k 0
  have hn' := DiscTuple.nodup_flatMap_mergeBlocks hn
  have h₁ := listMap_blockValueIso (a := a) (DiscTuple.mergeBlockIso A) hn hn' rfl hk
    ((cons_restList_perm k 0).trans (keyList_perm k k)) (perm_merge k k')
  have h₂ := listMap_blockValueIso (a := a) (DiscTuple.mergeBlockIso A) hn hn' rfl hl
    ((cons_restList_perm k 0).trans (keyList_perm k l)) (perm_merge k l')
  have h₃ : listMap a (perm_merge k l') ≪≫ braid a l' t = listMap a (perm_merge k t) :=
    listMap_trans _ _ hn' fun x y hxy hyx => by
      rw [idxOf_lt_idxOf_iff hl'] at hyx
      rw [idxOf_lt_idxOf_iff ht]
      refine (lt_trichotomy (t y) (t x)).resolve_right fun h => ?_
      rcases h with h | h
      · exact hyx.ne (congrArg l' (ht h))
      · obtain ⟨rfl, rfl⟩ := hlt y x hyx h
        change List.idxOf 1 (0 :: 1 :: _) < List.idxOf 0 (0 :: 1 :: _) at hxy
        simp at hxy
  apply Iso.ext
  have e₁ := congrArg Iso.hom h₁
  have e₂ := congrArg Iso.hom h₂
  have e₃ := congrArg Iso.hom h₃
  have ep := congrArg Iso.hom hp
  simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom] at e₁ e₂ e₃ ep
  simp only [step, Iso.trans_hom, Iso.symm_hom, Category.assoc, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_comp]
  rw [Iso.inv_comp_eq, reassoc_of% e₁, ← Functor.whiskerLeft_comp_assoc]
  erw [Iso.hom_inv_id]
  rw [Functor.whiskerLeft_id', Category.id_comp, ← reassoc_of% ep]
  congr 1
  erw [← reassoc_of% e₂]
  rw [Iso.hom_inv_id_assoc, e₃]

include hΦ hk' hm hl' ht hk hl

/-- The two jumps of a split disc, the second one first, are the jump of the product. -/
theorem step_step_merge (hkp : k' 0 < k' 1)
    (h₁ : ∀ x y, x ≠ 1 → y ≠ 1 → k' x < k' y → m x < m y)
    (h₂ : ∀ x y, x ≠ 0 → y ≠ 0 → m x < m y → t x < t y) (hm₁ : m 0 < m 1)
    (hlt : ∀ x y, l' x < l' y → t y < t x → x = 0 ∧ y = 1) :
    step Φ k' m 1 ≪≫ step Φ m t 0 = blockValueIso a (DiscTuple.mergeBlockIso A) hk ≪≫
      Functor.isoWhiskerLeft _ (step Φ k l 0) ≪≫
        (blockValueIso a (DiscTuple.mergeBlockIso A) hl).symm ≪≫ braid a l' t := by
  let R := (restList k 0).flatMap (DiscTuple.mergeBlocks r)
  have q (s : Fin (r + 2) → K') : (0 :: 1 :: R).Perm (keyList s) := perm_merge k s
  have q' (s : Fin (r + 2) → K') : (1 :: 0 :: R).Perm (keyList s) :=
    (List.Perm.swap 0 1 R).trans (q s)
  have p₀ : (0 :: R).Perm (restList k' 1) :=
    (List.perm_cons (1 : Fin (r + 2))).1 ((q' k').trans (cons_restList_perm k' 1).symm)
  have p₁ : (1 :: R).Perm (restList m 0) :=
    (List.perm_cons (0 : Fin (r + 2))).1 ((q m).trans (cons_restList_perm m 0).symm)
  rw [step_eq Φ hk' hm p₀ h₁, step_eq Φ hm ht p₁ h₂]
  let s : value a (1 :: 0 :: R) ≅ value a (0 :: 1 :: R) := listMap a (List.Perm.swap 0 1 R)
  rw [← step_merge_eq hl' ht hk hl hlt (p := s.symm ≪≫ jumpHead Φ 1 (0 :: R) ≪≫ s ≪≫
    jumpHead Φ 0 (1 :: R)) ?_]
  · ext X : 3
    have hs {v : Fin (r + 2) → K'} (hv : Function.Injective v) (h : v 0 < v 1) :
        (listMap a (q' v)).hom.app X ≫ (listMap a (q v)).inv.app X = s.hom.app X := by
      have hn : (1 :: 0 :: R).Nodup := (q' v).nodup_iff.2 (nodup_keyList v)
      refine (listMap_exchange hv (by simp) (q' v) (q v) X).trans ?_
      refine congrArg (freeModule a).map (Eq.trans ?_
        (positiveBraid_swap_front (f := X) 1 0 R hn _).symm)
      simp [exchangePast, passToFront, h.not_gt, braidingFront]
    have hs' : (listMap a (q' k')).inv.app X = (listMap a (q k')).inv.app X ≫ s.inv.app X := by
      rw [← cancel_mono (s.hom.app X), Category.assoc, Iso.inv_hom_id_app, Category.comp_id,
        ← hs hk' hkp, Iso.inv_hom_id_app_assoc]
    exact conj_swap _ _ _ (s.app X) (hs hm hm₁) hs'
  · ext X : 3
    have hn : (1 :: 0 :: R).Nodup := (q' m).nodup_iff.2 (nodup_keyList m)
    show _ ≫ (blockValueIso a _ rfl).hom.app X = (blockValueIso a _ rfl).hom.app X ≫ _
    rw [blockValueIso_app]
    have hsw : s.app X = (freeModule a).mapIso
        (braidingFront (X 1) (X 0) (tensorList X R)) := Iso.ext
      (congrArg (freeModule a).map (positiveBraid_swap_front (f := X) 1 0 R hn _))
    have key {x y R R' : A} {S : (freeModule a).obj (y ⊗ x ⊗ R) ⟶ (freeModule a).obj (x ⊗ y ⊗ R)}
        {S' : (freeModule a).obj (x ⊗ y ⊗ R) ⟶ (freeModule a).obj (y ⊗ x ⊗ R)}
        {E : x ⊗ y ⊗ R ⟶ (x ⊗ y) ⊗ R'} (w : R ⟶ R')
        (hS : S = (freeModule a).map (braidingFront y x R).hom)
        (hS' : S' = (freeModule a).map (braidingFront y x R).inv)
        (hE : E = (α_ x y R).inv ≫ (x ⊗ y) ◁ w) :
        (S' ≫ freeModuleTensorMap a (Φ.hom.app y) (x ⊗ R) ≫ S ≫
            freeModuleTensorMap a (Φ.hom.app x) (y ⊗ R)) ≫ (freeModule a).map (𝟙 _ ≫ E) =
          (freeModule a).map (𝟙 _ ≫ E) ≫ freeModuleTensorMap a (Φ.hom.app (x ⊗ y)) R' := by
      subst hS hS' hE
      rw [Category.id_comp, ← tensorMap_pair _ _ rfl w, hΦ.app_tensor x y,
        tensorMap_two, tensorMap_two]
      simp [braidingFront, freeModuleTensorMap_comp, freeModuleTensorMap_map]
    exact key _ (congrArg Iso.hom hsw) (congrArg Iso.inv hsw)
      (DiscTuple.mergeListIso_zero_cons (restList k 0) X)

end Pair

section Unit

variable {u' : Fin r → K'}

/-- The unit does not jump. -/
theorem step_addUnit (hΦ : Φ.hom.app (𝟙_ A) = 𝟙 _)
    (hk : keyList u' = (keyList k).flatMap (DiscTuple.addUnitBlocks r))
    (hl : keyList u' = (keyList l).flatMap (DiscTuple.addUnitBlocks r)) :
    blockValueIso a (DiscTuple.addUnitBlockIso A) hk ≪≫
        Functor.isoWhiskerLeft _ (step Φ k l 0) =
      blockValueIso a (DiscTuple.addUnitBlockIso A) hl := by
  have hR : keyList u' = (0 :: restList k 0).flatMap (DiscTuple.addUnitBlocks r) := by
    rw [hk, List.flatMap_cons, restList]
    generalize keyList k = L
    induction L with
    | nil => rfl
    | cons c L ih =>
      rcases eq_or_ne c 0 with rfl | hc
      · simpa [DiscTuple.addUnitBlocks] using ih
      · rw [List.filter_cons_of_pos (by simpa using hc), List.flatMap_cons, List.flatMap_cons, ih]
        rfl
  have h₁ : listMap a (List.Perm.refl (keyList u')) ≪≫
      blockValueIso a (DiscTuple.addUnitBlockIso A) hk =
      blockValueIso a (DiscTuple.addUnitBlockIso A) hR ≪≫
        Functor.isoWhiskerLeft _ (unfront a k k 0) :=
    listMap_blockValueIso _ (nodup_cons_restList k 0) (nodup_keyList u') hR hk _ _
  have h₂ : listMap a (List.Perm.refl (keyList u')) ≪≫
      blockValueIso a (DiscTuple.addUnitBlockIso A) hl =
      blockValueIso a (DiscTuple.addUnitBlockIso A) hR ≪≫
        Functor.isoWhiskerLeft _ (unfront a k l 0) :=
    listMap_blockValueIso _ (nodup_cons_restList k 0) (nodup_keyList u') hR hl _ _
  rw [listMap_refl (nodup_keyList u'), Iso.refl_trans] at h₁ h₂
  have hJ : Functor.isoWhiskerLeft (DiscTuple.addUnit A r) (jumpHead Φ 0 (restList k 0)) =
      Iso.refl _ := by
    ext X : 3
    show freeModuleTensorMap a (Φ.hom.app (𝟙_ A)) _ = 𝟙 _
    rw [hΦ]
    exact freeModuleTensorMap_id a _ _
  rw [h₁, h₂, Iso.trans_assoc]
  congr 1
  apply Iso.ext
  have eJ := congrArg Iso.hom hJ
  simp only [Functor.isoWhiskerLeft_hom, Iso.refl_hom] at eJ
  simp only [step, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_comp]
  rw [eJ, Category.id_comp, ← Functor.whiskerLeft_comp_assoc, Iso.hom_inv_id,
    Functor.whiskerLeft_id', Category.id_comp]

end Unit

end ListedMove

end Canon

end
