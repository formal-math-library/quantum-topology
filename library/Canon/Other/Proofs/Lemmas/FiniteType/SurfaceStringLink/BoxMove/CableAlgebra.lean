import Canon.Other.Proofs.Lemmas.FiniteType.BandCalculus.SlotDoubling
import Canon.Other.Proofs.Lemmas.FiniteType.Tree.Word

/-!
# Cables of obstacles

When some obstacles of a box are replaced by parallel strands, the obstacle leftmost and the others
off the obstacles, a product of trees of weight `k` becomes its copy on the old slots times a
product of trees of weight `k + 1`.

## Main definitions

* `Canon.BraidGroup.heavySlots`: the sets of slots on which trees have a given weight at least;
* `Canon.BraidGroup.IsCableLayout`: the positions after cabling obstacles;
* `Canon.BraidGroup.IsCabling`: words with the obstacles cabled one after the other.

## Main results

* `Canon.BraidGroup.exists_cableWord_two_eq`: doubling any position;
* `Canon.BraidGroup.exists_isCabling_eq`: cabled obstacles give heavier trees.
-/

noncomputable section

namespace Canon

namespace SlicedTangle

open BraidGroup (ofWord toPerm left right)

variable {N : ℕ}

/-- A doubled strand keeps the other positions in their order. -/
theorem toPerm_cableWord_two (h : N + 2 + 1 = N + 1 + 2) (p : Fin (N + 1))
    (w : BraidWord (N + 1)) :
    toPerm (ofWord (cableWord h p w)) p.succ = (toPerm (ofWord w) p).succ ∧
      ∀ q, toPerm (ofWord (cableWord h p w)) (p.succ.succAbove q) =
        (toPerm (ofWord w) p).succ.succAbove (toPerm (ofWord w) q) := by
  refine ⟨Fin.ext ?_, ?_⟩
  · exact (cableWord_cableWord (L := N + 2) (c := 1) h (by omega) le_rfl rfl w).2
  induction w with
  | nil => intro q; simp [cableWord, BraidGroup.ofWord]
  | cons l w ih =>
    intro q
    obtain ⟨i, o⟩ := l
    rw [cableWord, BraidGroup.ofWord_append, map_mul, Equiv.Perm.mul_apply, ih,
      show ((i, o) :: w : BraidWord (N + 1)) = [(i, o)] ++ w from rfl, BraidGroup.ofWord_append,
      map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, toPerm_ofWord_letter]
    generalize toPerm (ofWord w) p = a, toPerm (ofWord w) q = b
    refine Fin.ext ?_
    have h₂ : ∀ x y : Fin (N + 2 - 1) × Bool,
        toPerm (ofWord [x, y]) = toPerm (ofWord [x]) * toPerm (ofWord [y]) := fun x y => by
      rw [← map_mul, ← BraidGroup.ofWord_append]
      rfl
    unfold cableLetter blockWord
    dsimp only
    split_ifs
    all_goals
      simp only [List.ofFn_succ, List.ofFn_zero, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, h₂, toPerm_ofWord_letter, Equiv.Perm.mul_apply]
      simp only [Fin.succAbove, Fin.lt_def, apply_ite Fin.val, Equiv.swap_apply_def, left, right,
        Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_zero, zero_add, add_zero]
      split_ifs <;> omega

end SlicedTangle

namespace BraidGroup

open BraidWord (IsTreeWord)
open SlicedTangle (cableWord)

variable {N M n : ℕ}

/-- Straight strands keep products of trees. -/
theorem inclusion_mem_slotSubgroup (h : N ≤ M) {A : Set (Finset (Fin N))}
    {B : Set (Finset (Fin M))} (hAB : ∀ S ∈ A, S.map (Fin.castLEEmb h) ∈ B) {g : BraidGroup N}
    (hg : g ∈ slotSubgroup A) : inclusion h g ∈ slotSubgroup B := by
  suffices hle : slotSubgroup A ≤ (slotSubgroup B).comap (inclusion h) from hle hg
  exact (Subgroup.closure_le _).2 fun g ⟨S, hS, hg⟩ =>
    (hg.inclusion_castLE h).mem_slotSubgroup (hAB S hS)

/-- The sets from doubling the position `p`, the new position next to it on the right. -/
def doubledSupportsAt (p : Fin (N + 1)) (S : Finset (Fin (N + 1))) : Set (Finset (Fin (N + 2))) :=
  {T | T = insert p.succ (S.map p.succ.succAboveEmb) ∨
    p ∈ S ∧ T = insert p.succ ((S.erase p).map p.succ.succAboveEmb)}

/-- **Doubling any position.** A doubled product of trees is the product, moved to the old
positions, times trees on the doubled sets. -/
theorem exists_cableWord_two_eq (h : N + 2 + 1 = N + 1 + 2) (p : Fin (N + 1))
    {A : Set (Finset (Fin (N + 1)))} {w : BraidWord (N + 1)}
    (hw : ofWord w ∈ slotSubgroup A) :
    ∃ e u : BraidGroup (N + 2),
      ofWord (cableWord h p w) = e * (u * inclusion (N + 1).le_succ (ofWord w) * u⁻¹) ∧
      e ∈ slotSubgroup (⋃ S ∈ A, doubledSupportsAt p S) ∧
      ∀ q : Fin (N + 1), toPerm u q.castSucc = p.succ.succAbove q := by
  obtain ⟨b, -, hb⟩ := exists_upper_toPerm_eq (d := 0) (Equiv.swap p (Fin.last N)) (by simp)
  obtain ⟨v, rfl⟩ := ofWord_surjective b
  obtain ⟨w', hw'⟩ := ofWord_surjective (ofWord v * ofWord w * (ofWord v)⁻¹)
  set C := ofWord (cableWord h p v)
  have hwp : toPerm (ofWord w) = 1 := toPerm_of_mem_slotSubgroup hw
  have hvp : toPerm (ofWord v) p = Fin.last N := by rw [hb, Equiv.swap_apply_left]
  have key : C * ofWord (cableWord h p w) = doubleLast N (ofWord w') * C := by
    have e := SlicedTangle.ofWord_cableWord_congr h one_le_two p
      (v := v ++ w) (w := w' ++ v) (by rw [ofWord_append, ofWord_append, hw']; group)
    rw [SlicedTangle.cableWord_append, SlicedTangle.cableWord_append, ofWord_append,
      ofWord_append, hvp, hwp, Equiv.Perm.one_apply] at e
    rw [doubleLast_ofWord]
    exact e
  obtain ⟨hC₁, hC₂⟩ := SlicedTangle.toPerm_cableWord_two h p v
  rw [hvp, Fin.succ_last] at hC₁ hC₂
  have hCinv₁ : toPerm C⁻¹ (Fin.last (N + 1)) = p.succ := by
    rw [map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq, hC₁]
  have hCinv₂ : ∀ q, toPerm C⁻¹ (toPerm (ofWord v) q).castSucc = p.succ.succAbove q := fun q => by
    rw [map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq, hC₂, Fin.succAbove_last]
  refine ⟨C⁻¹ * doublingExcess N (ofWord w') * C⁻¹⁻¹,
    C⁻¹ * inclusion (N + 1).le_succ (ofWord v), ?_, ?_, fun q => ?_⟩
  · rw [← mul_right_inj C, key, doublingExcess, hw']
    simp only [map_mul, map_inv]
    group
  · have hx : ofWord w' ∈ slotSubgroup
        ((fun S => S.image (toPerm (ofWord v))) '' A) :=
      hw' ▸ conj_mem_slotSubgroup _ (fun S hS => Set.mem_image_of_mem _ hS) hw
    refine conj_mem_slotSubgroup C⁻¹ (fun T hT => ?_) (doublingExcess_mem_slotSubgroup hx)
    simp only [Set.mem_iUnion, Set.mem_image] at hT ⊢
    obtain ⟨_, ⟨S, hS, rfl⟩, hT⟩ := hT
    have key : ∀ R : Finset (Fin (N + 1)), (insertLast (R.image (toPerm (ofWord v)))).image
        (toPerm C⁻¹) = insert p.succ (R.map p.succ.succAboveEmb) := fun R => by
      rw [insertLast, Finset.image_insert, hCinv₁, Finset.map_eq_image, Finset.image_image,
        Finset.image_image, Finset.map_eq_image]
      congr 1
      exact Finset.image_congr fun q _ => hCinv₂ q
    refine ⟨S, hS, ?_⟩
    rcases hT with rfl | ⟨hlast, rfl⟩
    · exact .inl (key S)
    · refine .inr ⟨?_, ?_⟩
      · obtain ⟨q, hq, e⟩ := Finset.mem_image.1 hlast
        rwa [← (toPerm (ofWord v)).injective (e.trans hvp.symm)]
      · rw [← hvp, ← Finset.image_erase (toPerm (ofWord v)).injective]
        exact key _
  · rw [map_mul, Equiv.Perm.mul_apply, toPerm_inclusion_castSucc]
    exact hCinv₂ q

/-- The sets of slots, not all obstacles, on which trees have weight at least `k` against the
obstacles `O`. -/
def heavySlots (O : Finset (Fin M)) (k : ℕ) : Set (Finset (Fin M)) :=
  {S | k + 2 ≤ S.card + (S \ O).card ∧ (S \ O).Nonempty}

theorem heavySlots_anti (O : Finset (Fin M)) {k l : ℕ} (h : k ≤ l) :
    heavySlots O l ⊆ heavySlots O k :=
  fun _ hS => ⟨le_trans (Nat.add_le_add_right h 2) hS.1, hS.2⟩

/-- Moved slots keep the weight. -/
theorem image_mem_heavySlots {O : Finset (Fin N)} {k : ℕ} {f : Fin N → Fin M}
    (hf : Function.Injective f) {S : Finset (Fin N)} (hS : S ∈ heavySlots O k) :
    S.image f ∈ heavySlots (O.image f) k := by
  simp only [heavySlots, Set.mem_ofPred_eq] at hS ⊢
  rw [← Finset.image_sdiff _ _ hf, Finset.card_image_of_injective _ hf,
    Finset.card_image_of_injective _ hf, Finset.image_nonempty]
  exact hS

/-- Doubling an obstacle raises the weight. -/
theorem doubledSupportsAt_subset {O : Finset (Fin (N + 1))} {p : Fin (N + 1)} (hp : p ∈ O)
    {k : ℕ} {S : Finset (Fin (N + 1))} (hS : S ∈ heavySlots O k) :
    doubledSupportsAt p S ⊆ heavySlots (O.map p.succ.succAboveEmb) (k + 1) := by
  have key : ∀ R : Finset (Fin (N + 1)),
      (insert p.succ (R.map p.succ.succAboveEmb)).card = R.card + 1 ∧
      (insert p.succ (R.map p.succ.succAboveEmb) \ O.map p.succ.succAboveEmb).card =
        (R \ O).card + 1 := fun R => by
    have h : ∀ R : Finset (Fin (N + 1)), p.succ ∉ R.map p.succ.succAboveEmb := fun R => by
      simp [Fin.succAbove_ne]
    rw [Finset.card_insert_of_notMem (h R), Finset.card_map, Finset.insert_sdiff_of_notMem _ (h O),
      Finset.card_insert_of_notMem (fun e => h R (Finset.mem_sdiff.1 e).1), Finset.map_eq_image,
      Finset.map_eq_image, ← Finset.image_sdiff _ _ p.succ.succAboveEmb.injective,
      Finset.card_image_of_injective _ p.succ.succAboveEmb.injective]
    exact ⟨rfl, rfl⟩
  simp only [heavySlots, Set.mem_ofPred_eq, ← Finset.card_pos] at hS
  rintro T (rfl | ⟨hpS, rfl⟩) <;> simp only [heavySlots, Set.mem_ofPred_eq, ← Finset.card_pos]
  · obtain ⟨h₁, h₂⟩ := key S
    omega
  · obtain ⟨h₁, h₂⟩ := key (S.erase p)
    rw [Finset.card_erase_of_mem hpS,
      show S.erase p \ O = S \ O from Finset.ext fun x => by
        simp only [Finset.mem_sdiff, Finset.mem_erase]
        exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun e => h.2 (e ▸ hp), h.1⟩, h.2⟩⟩] at *
    have := Finset.card_pos.2 ⟨p, hpS⟩
    omega

/-- A tree on all slots has its weight. -/
theorem ofWord_treeWord_mem_slotSubgroup {t : BraidWord (N + 2)}
    (ht : IsTreeWord N t ∨ IsTreeWord N (BraidWord.invWord t)) {obst : Finset (Fin (N + 2))}
    (hne : obst ≠ Finset.univ) :
    ofWord t ∈ slotSubgroup (heavySlots obst (N + (N + 2 - obst.card))) := by
  have hu : Finset.univ ∈ heavySlots obst (N + (N + 2 - obst.card)) := by
    refine ⟨?_, ?_⟩
    · simp only [Finset.card_univ, Fintype.card_fin, Finset.card_univ_sdiff]
      omega
    · exact Finset.sdiff_nonempty.2 fun h => hne (Finset.univ_subset_iff.1 h)
  have key : ∀ x, IsTreeWord N x →
      ofWord x ∈ slotSubgroup (heavySlots obst (N + (N + 2 - obst.card))) := fun x hx =>
    IsSlotTree.mem_slotSubgroup ⟨N, le_rfl, x, 1, hx, by simp,
      by rw [one_mul, inv_one, mul_one, inclusion_le_refl]⟩ hu
  rcases ht with ht | ht
  · exact key t ht
  · have := inv_mem (key _ ht)
    rwa [BraidWord.braid_invWord, inv_inv] at this

/-- The slots `q` of `n` become, in `M`, the fibres of a monotone map, which is injective off the
obstacles; the obstacle is leftmost in its fibre, at `pos q`. -/
structure IsCableLayout (obst : Finset (Fin n)) (π : Fin M → Fin n) (pos : Fin n → Fin M) :
    Prop where
  monotone : Monotone π
  apply_pos : ∀ q, π (pos q) = q
  pos_le : ∀ m, pos (π m) ≤ m
  fibre : ∀ m, π m ∉ obst → pos (π m) = m

theorem IsCableLayout.injective {obst : Finset (Fin n)} {π : Fin M → Fin n} {pos : Fin n → Fin M}
    (h : IsCableLayout obst π pos) : Function.Injective pos :=
  Function.LeftInverse.injective h.apply_pos

theorem IsCableLayout.le {obst : Finset (Fin n)} {π : Fin M → Fin n} {pos : Fin n → Fin M}
    (h : IsCableLayout obst π pos) : n ≤ M := by
  simpa using Fintype.card_le_of_injective pos h.injective

/-- Obstacles are doubled one at a time, each with the new strand next to it, to reach the word
`g` in the layout with the lines at `pos` from the word `w`. -/
inductive IsCabling (obst : Finset (Fin n)) (w : BraidWord n) :
    {M : ℕ} → (Fin M → Fin n) → BraidWord M → Prop
  | refl : IsCabling obst w id w
  | double {K : ℕ} {π : Fin (K + 1) → Fin n} {π' : Fin (K + 2) → Fin n} {g : BraidWord (K + 1)}
      (p : Fin (K + 1)) (h : K + 2 + 1 = K + 1 + 2) : IsCabling obst w π g → π p ∈ obst →
      (∀ m, m < p → π m < π p) → (∀ m, π' (p.succ.succAbove m) = π m) → π' p.succ = π p →
      IsCabling obst w π' (cableWord h p g)

/-- **Cabled obstacles.** Cabling obstacles turns a product of trees of weight `k` into its copy
on the old slots times a product of trees of weight `k + 1`. -/
theorem exists_isCabling_eq {obst : Finset (Fin n)} {k : ℕ} {w : BraidWord n}
    (hw : ofWord w ∈ slotSubgroup (heavySlots obst k)) :
    ∀ {M : ℕ} {π : Fin M → Fin n} {pos : Fin n → Fin M} (hL : IsCableLayout obst π pos),
      ∃ (g : BraidWord M) (κ v : BraidGroup M), IsCabling obst w π g ∧
        ofWord g = κ * (v * inclusion hL.le (ofWord w) * v⁻¹) ∧
        κ ∈ slotSubgroup (heavySlots (obst.image pos) (k + 1)) ∧
        ∀ q, toPerm v (Fin.castLE hL.le q) = pos q := by
  intro M
  induction M with
  | zero =>
    intro π pos hL
    obtain rfl : n = 0 := Nat.le_zero.1 hL.le
    obtain rfl : π = id := funext fun m => m.elim0
    exact ⟨w, 1, 1, .refl, by simp [inclusion_le_refl], one_mem _, fun q => q.elim0⟩
  | succ M ih =>
    intro π pos hL
    by_cases hinj : Function.Injective π
    · obtain rfl : n = M + 1 :=
        le_antisymm hL.le (by simpa using Fintype.card_le_of_injective π hinj)
      have hid : π = id := (hL.monotone.strictMono_of_injective hinj).range_inj strictMono_id |>.1
        (by rw [Set.range_id, Function.Surjective.range_eq fun q => ⟨_, hL.apply_pos q⟩])
      subst hid
      refine ⟨w, 1, 1, .refl, by simp [inclusion_le_refl], one_mem _, fun q => ?_⟩
      simp only [map_one, Equiv.Perm.one_apply, Fin.castLE_rfl, id]
      exact (hL.apply_pos q).symm
    · obtain ⟨m, hm⟩ : ∃ m, pos (π m) ≠ m := by
        by_contra h
        push Not at h
        exact hinj (Function.LeftInverse.injective h)
      obtain ⟨p, hp⟩ : ∃ p : Fin M, pos (π m) = p.castSucc := by
        have h1 := lt_of_le_of_ne (hL.pos_le m) hm
        exact Fin.exists_castSucc_eq.2 (h1.trans_le (Fin.le_last m)).ne |>.imp fun _ e => e.symm
      have hπp : π p.castSucc = π m := by rw [← hp, hL.apply_pos]
      have hobst : π m ∈ obst := by_contra fun h => hm (hL.fibre m h)
      have hπs : π p.succ = π m := by
        refine le_antisymm ?_ (hπp ▸ hL.monotone (Fin.castSucc_le_succ p))
        refine hL.monotone (Fin.castSucc_lt_iff_succ_le.1 ?_)
        exact hp ▸ lt_of_le_of_ne (hL.pos_le m) hm
      obtain ⟨K, rfl⟩ : ∃ K, M = K + 1 := ⟨M - 1, by have := p.isLt; omega⟩
      have hlow : ∀ q, pos q ≠ p.succ := fun q e => by
        have h1 : π m = q := by rw [← hπs, ← e, hL.apply_pos]
        exact Fin.castSucc_lt_succ.ne (hp.symm.trans (h1 ▸ e))
      choose pos' hpos' using fun q => Fin.exists_succAbove_eq (hlow q)
      set π' := π ∘ p.succ.succAbove with hπ'
      have hL' : IsCableLayout obst π' pos' := by
        refine ⟨hL.monotone.comp (Fin.strictMono_succAbove _).monotone, fun q => ?_, fun a => ?_,
          fun a ha => Fin.succAbove_right_injective ((hpos' _).trans (hL.fibre _ ha))⟩
        · simp only [π', Function.comp_apply, hpos', hL.apply_pos]
        · rw [← (Fin.strictMono_succAbove p.succ).le_iff_le, hpos']
          exact hL.pos_le _
      have hp' : p.succ.succAbove p = p.castSucc := Fin.succAbove_succ_self p
      have hpp : pos' (π m) = p := Fin.succAbove_right_injective
        ((hpos' _).trans (hp.trans hp'.symm))
      obtain ⟨g, κ, v, hg, e, hκ, hv⟩ := ih hL'
      set O := obst.image pos' with hO
      have hπ'p : π' p = π m := by simp only [π', Function.comp_apply, hp', hπp]
      have hmap : obst.image pos = O.map p.succ.succAboveEmb := by
        rw [hO, Finset.map_eq_image, Finset.image_image]
        exact Finset.image_congr fun q _ => (hpos' q).symm
      have hT : v * inclusion hL'.le (ofWord w) * v⁻¹ ∈ slotSubgroup (heavySlots O k) := by
        refine conj_mem_slotSubgroup v (A := heavySlots (obst.map (Fin.castLEEmb hL'.le)) k)
          (fun S hS => ?_) (inclusion_mem_slotSubgroup _ (fun S hS => ?_) hw)
        · have := image_mem_heavySlots (toPerm v).injective hS
          rwa [Finset.map_eq_image, Finset.image_image,
            show toPerm v ∘ Fin.castLEEmb hL'.le = pos' from funext hv] at this
        · rw [Finset.map_eq_image, Finset.map_eq_image]
          exact image_mem_heavySlots (Fin.castLEEmb hL'.le).injective hS
      have hgO : ofWord g ∈ slotSubgroup (heavySlots O k) := by
        rw [e]
        exact mul_mem (slotSubgroup_mono (heavySlots_anti O (Nat.le_succ k)) hκ) hT
      obtain ⟨e₂, u, hu, he₂, hup⟩ := exists_cableWord_two_eq (by omega) p hgO
      refine ⟨cableWord (by omega) p g,
        e₂ * (u * inclusion (K + 1).le_succ κ * u⁻¹),
        u * inclusion (K + 1).le_succ v,
        .double p _ hg (hπ'p ▸ hobst) (fun a ha => ?_) (fun _ => rfl) (by rw [hπs, hπ'p]), ?_,
        mul_mem ?_ ?_, fun q => ?_⟩
      · rw [hπ'p]
        refine lt_of_le_of_ne (hπ'p ▸ hL'.monotone ha.le) fun e => ?_
        exact ((hL'.pos_le a).trans_lt ha).ne (by rw [e, hpp])
      · rw [hu, e, map_mul, map_mul, map_mul, map_inv, inclusion_inclusion]
        group
      · refine slotSubgroup_mono (Set.iUnion₂_subset fun S hS => ?_) he₂
        rw [hmap]
        exact doubledSupportsAt_subset (Finset.mem_image.2 ⟨_, hobst, hpp⟩) hS
      · refine conj_mem_slotSubgroup u
          (A := heavySlots (O.map Fin.castSuccEmb) (k + 1)) (fun S hS => ?_)
          (inclusion_mem_slotSubgroup _ (fun S hS => ?_) hκ)
        · have := image_mem_heavySlots (toPerm u).injective hS
          rw [Finset.map_eq_image, Finset.image_image,
            show toPerm u ∘ Fin.castSuccEmb = p.succ.succAbove from funext hup] at this
          rwa [hmap, Finset.map_eq_image]
        · rw [Finset.map_eq_image, Finset.map_eq_image]
          exact image_mem_heavySlots Fin.castSuccEmb.injective hS
      · rw [map_mul, Equiv.Perm.mul_apply,
          show Fin.castLE hL.le q = (Fin.castLE hL'.le q).castSucc from rfl,
          toPerm_inclusion_castSucc, hv, hup, hpos']

end BraidGroup

end Canon
