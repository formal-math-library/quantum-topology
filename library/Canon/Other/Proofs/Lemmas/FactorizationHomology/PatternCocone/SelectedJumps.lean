import Canon.Other.Proofs.Lemmas.Category.Braided.Balanced
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.BlockChain
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.JumpPair

/-!
# Jumps and turns when discs are renumbered or left out

When each selected index is the block of one index and every other block is empty, chains of jumps
commute with the identification of the blocks, provided that an index with an empty block does
nothing. Both renumbering and leaving out the first index are of this kind.

## Main definitions

* `Canon.ListedMove.SelectsBlocks`: blocks which select some of the indices.

## Main results

* `Canon.ListedMove.SelectsBlocks.chain_blockValueIso`: chains of jumps;
* `Canon.ListedMove.selectsBlocks_relabel`, `Canon.ListedMove.selectsBlocks_addUnit`.
-/

open CategoryTheory MonoidalCategory Function

noncomputable section

namespace Canon

universe v u t w

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]

/-- Whole turns of the unit object do nothing. -/
theorem twistPower_unit [BraidedCategory A] [BalancedBraided A] (m : ℤ) :
    twistPower m (𝟙_ A) = Iso.refl _ := by
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [twistPower_add, ih, twistPower_one, BalancedBraided.twist_tensorUnit]
    exact Iso.refl_trans _
  | pred i ih =>
    have h := twistPower_add (-(i : ℤ) - 1) 1 (𝟙_ A)
    rw [sub_add_cancel, ih, twistPower_one, BalancedBraided.twist_tensorUnit, Iso.trans_refl] at h
    exact h.symm

namespace ListedMove

variable [BraidedCategory A] [BalancedBraided A] {a : Mon A} {r r' : ℕ} {ι : Type w}

/-- Blocks of at most one index, the empty ones being of indices whose jumps and turns do
nothing. -/
structure SelectsBlocks {B : Fin r → List (Fin r')} {G : (Fin r' → A) ⥤ (Fin r → A)}
    (S : Fin r' → Fin r) (e : ∀ b, tensorListFunctor A (B b) ≅ G ⋙ Pi.eval (fun _ => A) b)
    (J : ι → (freeModule a ≅ freeModule a)) (K : Type t) [LinearOrder K] : Prop where
  /-- No index is selected twice. -/
  injective : Injective S
  /-- The block of a selected index is the index which selects it. -/
  block : ∀ i, B (S i) = [i]
  /-- The other blocks are empty. -/
  empty : ∀ b, (∀ i, S i ≠ b) → B b = []
  /-- The selected keys list the blocks. -/
  keyList_comp : ∀ {k : Fin r → K}, Injective k → keyList (k ∘ S) = (keyList k).flatMap B
  /-- An index with an empty block does not jump. -/
  step_empty : ∀ p b, (∀ i, S i ≠ b) → ∀ {k l : Fin r → K} {u : Fin r' → K}
    (hk : keyList u = (keyList k).flatMap B) (hl : keyList u = (keyList l).flatMap B),
    blockValueIso a e hk ≪≫ Functor.isoWhiskerLeft G (step (J p) k l b) = blockValueIso a e hl
  /-- Turns of the tuple of the blocks are those of the selected indices. -/
  map_twistPower : ∀ (m : Fin r → ℤ) (X : Fin r' → A) b,
    G.map (X := X) (Y := X) (fun i => (twistPower (m (S i)) (X i)).hom) b =
      (twistPower (m b) (G.obj X b)).hom

/-- The jumps of the selected indices. -/
def selectedList (B : Fin r → List (Fin r')) (l : List (Fin r × ι)) : List (Fin r' × ι) :=
  l.flatMap fun x => (B x.1).map fun i => (i, x.2)

namespace SelectsBlocks

variable {B : Fin r → List (Fin r')} {G : (Fin r' → A) ⥤ (Fin r → A)} {S : Fin r' → Fin r}
  {e : ∀ b, tensorListFunctor A (B b) ≅ G ⋙ Pi.eval (fun _ => A) b}
  {J : ι → (freeModule a ≅ freeModule a)} {K : Type t} [LinearOrder K]

/-- A selected index is in no other block. -/
theorem notMem (h : SelectsBlocks S e J K) (i : Fin r') (c : Fin r) (hc : c ≠ S i) : i ∉ B c := by
  by_cases hS : ∃ j, S j = c
  · obtain ⟨j, rfl⟩ := hS
    rw [h.block, List.mem_singleton]
    exact fun hij => hc (congrArg S hij.symm)
  · simp [h.empty c (not_exists.1 hS)]

/-- The selected indices of given jumps. -/
theorem selectedList_jumpList_perm (h : SelectsBlocks S e J K) (f : Fin r → Option ι) :
    (selectedList B (jumpList f)).Perm (jumpList (f ∘ S)) ∧
      ((selectedList B (jumpList f)).map Prod.fst).Nodup := by
  have hmem : ∀ x, x ∈ selectedList B (jumpList f) ↔ f (S x.1) = some x.2 := fun x => by
    simp only [selectedList, List.mem_flatMap, List.mem_map]
    refine ⟨fun ⟨y, hy, i, hi, hx⟩ => ?_, fun hx => ⟨(S x.1, x.2), mem_jumpList.2 hx, x.1,
      by simp [h.block], rfl⟩⟩
    subst hx
    have : S i = y.1 := by
      by_contra hne
      exact h.notMem i y.1 (Ne.symm hne) hi
    exact this ▸ mem_jumpList.1 hy
  have hn : ((selectedList B (jumpList f)).map Prod.fst).Nodup := by
    have e : (selectedList B (jumpList f)).map Prod.fst =
        ((jumpList f).map Prod.fst).flatMap B := by
      simp [selectedList, List.map_flatMap, List.flatMap_map, Function.comp_def]
    rw [e]
    refine List.nodup_flatMap.2 ⟨fun b _ => ?_, (nodup_map_fst_jumpList f).imp fun {x y} hxy => ?_⟩
    · by_cases hb : ∃ i, S i = b
      · obtain ⟨i, rfl⟩ := hb
        simp [h.block]
      · simp [h.empty b (not_exists.1 hb)]
    · intro i hi hi'
      have : ∀ {c}, i ∈ B c → S i = c := fun {c} hc => by
        by_contra hne
        exact h.notMem i c (Ne.symm hne) hc
      exact hxy ((this hi).symm.trans (this hi'))
  refine ⟨(List.perm_ext_iff_of_nodup (hn.of_map _) ((nodup_map_fst_jumpList _).of_map _)).2
    fun x => ?_, hn⟩
  rw [hmem, mem_jumpList]
  rfl

variable (place : Fin r → Option ι → K) (ok : Fin r → Option ι → Prop)
  (hinj : ∀ o, (∀ i, ok i (o i)) → Injective (keysOf place o))
include hinj

/-- At every stage the keys of the selected indices list the blocks. -/
theorem keyList_keysOf (h : SelectsBlocks S e J K) (o : Fin r → Option ι) (ho : ∀ i, ok i (o i))
    (o' : Fin r' → Option ι) (eo : o' = o ∘ S) :
    keyList (keysOf (fun i => place (S i)) o') = (keyList (keysOf place o)).flatMap B := by
  subst eo
  have e' : keysOf (fun i => place (S i)) (o ∘ S) = keysOf place o ∘ S := rfl
  rw [e', h.keyList_comp (hinj o ho)]

/-- A chain of jumps commutes with the identification. -/
theorem chain_blockValueIso (h : SelectsBlocks S e J K) {t : Fin r → K} (ht : Injective t) :
    ∀ (l : List (Fin r × ι)) (o : Fin r → Option ι) (ho : ∀ i, ok i (o i))
      (_ : ∀ x ∈ l, ok x.1 (some x.2)) (o' : Fin r' → Option ι) (eo : o' = o ∘ S),
      chain J (fun i => place (S i)) (selectedList B l) o' (t ∘ S) ≪≫
          blockValueIso a e (h.keyList_comp ht) =
        blockValueIso a e (keyList_keysOf place ok hinj h o ho o' eo) ≪≫
          Functor.isoWhiskerLeft G (chain J place l o t)
  | [], o, ho, _, o', eo => by
    subst eo
    exact braid_blockValueIso e (keyList_keysOf place ok hinj h o ho _ rfl) (h.keyList_comp ht)
  | (j, p) :: l, o, ho, hl, o', eo => by
    subst eo
    have ho' : ∀ i, ok i (update o j (some p) i) := fun i => by
      by_cases e : i = j
      · subst e; rw [update_self]; exact hl _ List.mem_cons_self
      · rw [update_of_ne e]; exact ho i
    have hl' := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    by_cases hS : ∃ i, S i = j
    · obtain ⟨i, rfl⟩ := hS
      have e₁ : selectedList B ((S i, p) :: l) = (i, p) :: selectedList B l := by
        simp [selectedList, h.block]
      have e₂ : update (o ∘ S) i (some p) = update o (S i) (some p) ∘ S :=
        (update_comp_eq_of_injective o h.injective i (some p)).symm
      have hs := step_blockValueIso (a := a) e (J p) (h.block i) (h.notMem i)
        (keyList_keysOf place ok hinj h o ho _ rfl) (keyList_keysOf place ok hinj h _ ho' _ e₂)
      simp only [e₁, chain]
      rw [Iso.trans_assoc, chain_blockValueIso h ht l _ ho' hl' _ e₂, ← Iso.trans_assoc, hs,
        Iso.trans_assoc]
      congr 1
    · have e₁ : selectedList B ((j, p) :: l) = selectedList B l := by
        simp [selectedList, h.empty j (not_exists.1 hS)]
      have e₂ : o ∘ S = update o j (some p) ∘ S :=
        (update_comp_eq_of_forall_ne o _ (not_exists.1 hS)).symm
      have hs := h.step_empty p j (not_exists.1 hS) 
        (keyList_keysOf place ok hinj h o ho _ rfl) (keyList_keysOf place ok hinj h _ ho' _ e₂)
      simp only [e₁, chain]
      rw [chain_blockValueIso h ht l _ ho' hl' _ e₂, ← hs, Iso.trans_assoc]
      congr 1

end SelectsBlocks

variable (J : ι → (freeModule a ≅ freeModule a)) (K : Type t) [LinearOrder K]

/-- Renumbering selects every index. -/
theorem selectsBlocks_relabel (τ : Equiv.Perm (Fin r)) :
    SelectsBlocks τ.symm (DiscTuple.relabelBlockIso A τ) J K where
  injective := τ.symm.injective
  block i := congrArg (fun b => [b]) (τ.apply_symm_apply i)
  empty b hb := absurd (τ.symm_apply_apply b) (hb (τ b))
  keyList_comp {k} hk := by
    have := keyList_relabel (hk.comp τ.symm.injective) τ
    rwa [show (k ∘ τ.symm) ∘ τ = k from funext fun i => congrArg k (τ.symm_apply_apply i)] at this
  step_empty p b hb := absurd (τ.symm_apply_apply b) (hb (τ b))
  map_twistPower m X b := by
    show (twistPower (m (τ.symm (τ b))) (X (τ b))).hom = _
    rw [τ.symm_apply_apply]
    rfl

/-- Leaving out the first index selects the others, when the unit does not jump. -/
theorem selectsBlocks_addUnit (hJ : ∀ p, (J p).hom.app (𝟙_ A) = 𝟙 _) :
    SelectsBlocks Fin.succ (DiscTuple.addUnitBlockIso A (r := r)) J K where
  injective := Fin.succ_injective r
  block _ := rfl
  empty := Fin.cases (fun _ => rfl) fun i hi => absurd rfl (hi i)
  keyList_comp hk := keyList_comp_succ hk
  step_empty p := Fin.cases (fun _ {_ _ _} hk hl => step_addUnit (hJ p) hk hl)
    fun i hi => absurd rfl (hi i)
  map_twistPower m X := Fin.cases
    (by
      show 𝟙 (𝟙_ A) = _
      exact (congrArg Iso.hom (twistPower_unit (m 0))).symm)
    fun i => rfl

end ListedMove

end Canon

end
