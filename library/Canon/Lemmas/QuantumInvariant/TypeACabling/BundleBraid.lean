/-
The letters of a cabled braid as crossings of bundles.
-/
import Canon.Lemmas.Braid.Cable.Holonomy
import Canon.Lemmas.Braid.BlockCrossing

/-!
# The crossing of two bundles of strands

When `a` strands from the place `o` on change places with the following `b`, the positive
permutation braid is the product of the descending runs `blockProd (shift o σ) b a`
(`QuantumInvariant.positivePermBraid_eq_blockProd`), so a letter of `Braid.cableBraid` is such a
crossing (`QuantumInvariant.cableStep_true`, `QuantumInvariant.cableStep_false`).
-/

namespace QuantumInvariant

open Braid ArtinFamily Garside.Perm

variable {M : ℕ}

/-- The permutation that moves the places `o + b, …, o + b + a - 1` to `o, …, o + a - 1` and
the `b` places from `o` on behind them. -/
def blockPerm (o a b : ℕ) (h : o + a + b ≤ M) : Equiv.Perm (Fin M) where
  toFun l := ⟨if l.val < o then l.val else if l.val < o + b then l.val + a
    else if l.val < o + b + a then l.val - b else l.val, by split_ifs <;> omega⟩
  invFun l := ⟨if l.val < o then l.val else if l.val < o + a then l.val + b
    else if l.val < o + a + b then l.val - a else l.val, by split_ifs <;> omega⟩
  left_inv l := by
    ext
    simp only
    split_ifs <;> omega
  right_inv l := by
    ext
    simp only
    split_ifs <;> omega

/-- The value of `blockPerm`. -/
theorem val_blockPerm (o a b : ℕ) (h : o + a + b ≤ M) (l : Fin M) :
    (blockPerm o a b h l : ℕ) = if l.val < o then l.val else if l.val < o + b then l.val + a
      else if l.val < o + b + a then l.val - b else l.val :=
  rfl

/-- A permutation followed by a descending run of exchanges that each raise the number of
inversions. -/
theorem permBraid_descend {m : ℕ} (v : Equiv.Perm (Fin (m + 1))) :
    ∀ (k j : ℕ) (hjk : j + k ≤ m) (w : Equiv.Perm (Fin (m + 1))),
      (∀ l : Fin (m + 1), j ≤ l.val → l.val < j + k → v l < v ⟨j + k, by omega⟩) →
      (∀ l : Fin (m + 1), w l = v ⟨if l.val = j then j + k
        else if j < l.val ∧ l.val ≤ j + k then l.val - 1 else l.val, by split_ifs <;> omega⟩) →
      permBraid (fun i : Fin m => BraidGroup.σ (n := m + 1) i) w =
        permBraid (fun i : Fin m => BraidGroup.σ (n := m + 1) i) v *
          descProd (shift j (BraidGroup.σNat (m + 1))) k
  | 0, j, _, w, _, hw => by
    rw [descProd_zero, mul_one, show w = v from Equiv.ext fun l => (hw l).trans
      (congrArg v (Fin.ext (by dsimp only; split_ifs <;> omega)))]
  | k + 1, j, hjk, w, hv, hw => by
    let i : Fin m := ⟨j, by omega⟩
    have hw' : ∀ l : Fin (m + 1), (w * adjSwap i) l = v ⟨if l.val = j + 1 then j + 1 + k
        else if j + 1 < l.val ∧ l.val ≤ j + 1 + k then l.val - 1 else l.val,
          by split_ifs <;> omega⟩ := by
      intro l
      rw [Equiv.Perm.mul_apply, hw]
      refine congrArg v (Fin.ext ?_)
      simp only [adjSwap_apply, Fin.ext_iff, i, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> simp_all <;> omega
    have ih := permBraid_descend v k (j + 1) (by omega) (w * adjSwap i)
      (fun l h1 h2 => by
        have := hv l (by omega) (by omega)
        simpa only [show j + (k + 1) = j + 1 + k by omega] using this) hw'
    have hlt : (w * adjSwap i) i.castSucc < (w * adjSwap i) i.succ := by
      rw [hw', hw']
      have h1 := hv i.castSucc le_rfl (by simp [i])
      refine lt_of_eq_of_lt (congrArg v (Fin.ext ?_)) (lt_of_lt_of_eq h1 (congrArg v (Fin.ext ?_)))
      · simp [i]
      · simp [i]
        omega
    have hmul : w = w * adjSwap i * adjSwap i := by rw [mul_assoc, adjSwap_mul_self, mul_one]
    rw [hmul, permBraid_mul (braidRel_σ m)
      (by rw [invCount_mul_adjSwap_of_lt hlt, invCount_adjSwap]),
      permBraid_adjSwap (braidRel_σ m), ih, descProd_succ_eq, shift_shift, mul_assoc]
    congr 2
    show _ = BraidGroup.σNat (m + 1) j
    exact (BraidGroup.σNat_of_lt (show j < m + 1 - 1 by omega)).symm

/-- **The positive braid of a block exchange.** -/
theorem positivePermBraid_eq_blockProd {o a : ℕ} : ∀ {b : ℕ} (h : o + a + b ≤ M),
    Hecke.positivePermBraid (blockPerm o a b h) =
      blockProd (shift o (BraidGroup.σNat M)) b a := by
  cases M with
  | zero =>
    intro b h
    obtain rfl : b = 0 := by omega
    rfl
  | succ m =>
    intro b
    induction b with
    | zero =>
      intro h
      rw [blockProd_zero_left, show blockPerm o a 0 h = 1 from Equiv.ext fun l => Fin.ext (by
        rw [val_blockPerm, Equiv.Perm.one_apply]; split_ifs <;> omega)]
      exact permBraid_one (braidRel_σ m)
    | succ b ih =>
      intro h
      rw [blockProd_succ_left, ← ih (by omega), shift_shift]
      show permBraid _ _ = permBraid _ _ * _
      refine permBraid_descend _ a (o + b) (by omega) _ (fun l h1 h2 => ?_) fun l => Fin.ext ?_
      · rw [Fin.lt_def, val_blockPerm, val_blockPerm]
        dsimp only
        split_ifs <;> omega
      · rw [val_blockPerm, val_blockPerm]
        dsimp only
        split_ifs <;> omega

/-! ### The offsets of bundles -/

variable {L : Type*} (m : L → ℕ) {n : ℕ}

/-- The number of the strands of the bundles before the `j`-th one. -/
def bundleOffset (κ : Fin n → L) (j : ℕ) : ℕ :=
  ∑ i : Fin n, if (i : ℕ) < j then m (κ i) else 0

/-- The next bundle begins where the last ends. -/
theorem bundleOffset_succ (κ : Fin n → L) (j : Fin n) :
    bundleOffset m κ ((j : ℕ) + 1) = bundleOffset m κ j + m (κ j) := by
  rw [bundleOffset, bundleOffset, ← Finset.sum_eq_single j (f := fun i : Fin n =>
      if (i : ℕ) = j then m (κ i) else 0) (fun b _ hb => if_neg fun e => hb (Fin.ext e))
      (fun h => absurd (Finset.mem_univ j) h) |>.trans (if_pos rfl), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> omega

/-- The offsets increase. -/
theorem bundleOffset_mono (κ : Fin n → L) {j l : ℕ} (h : j ≤ l) :
    bundleOffset m κ j ≤ bundleOffset m κ l := by
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs <;> omega

/-- A bundle ends before the following ones begin. -/
theorem bundleOffset_add_le (κ : Fin n → L) {j : Fin n} {l : ℕ} (h : (j : ℕ) < l) :
    bundleOffset m κ j + m (κ j) ≤ bundleOffset m κ l :=
  (bundleOffset_succ m κ j).symm.trans_le (bundleOffset_mono m κ h)

/-- A bundle ends within the strands. -/
theorem bundleOffset_add_le_sum (κ : Fin n → L) (j : Fin n) :
    bundleOffset m κ j + m (κ j) ≤ ∑ i, m (κ i) := by
  refine (bundleOffset_add_le m κ j.isLt).trans (Finset.sum_le_sum fun i _ => ?_)
  split_ifs <;> omega

/-- Exchanging two neighbouring labels keeps the offsets of the bundles outside them. -/
theorem bundleOffset_comp_slotSwap (κ : Fin n → L) (i : Fin (n - 1)) {j : ℕ}
    (hj : j ≠ i.val + 1) :
    bundleOffset m (κ ∘ slotSwap i) j = bundleOffset m κ j := by
  refine Fintype.sum_equiv (slotSwap i) _ _ fun l => ?_
  simp only [Function.comp_apply]
  refine if_congr ?_ rfl rfl
  simp only [slotSwap, Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1]
    show i.val < j ↔ i.val + 1 < j
    omega
  · rw [h2]
    show i.val + 1 < j ↔ i.val < j
    omega
  · exact Iff.rfl

/-- The first slot of a cable is the offset of its bundle. -/
theorem bundleOffset_eq_cableOffset (κ : Fin n → L) (e : Fin n ≃ Fin n) (a : Fin n) :
    bundleOffset m (κ ∘ e.symm) (e a) = cableOffset (fun a => m (κ a)) e a := by
  rw [bundleOffset, ← Finset.sum_filter]
  exact (Finset.sum_nbij (fun l => Fin.castLE (e a).isLt.le l)
    (fun l _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, l.isLt⟩)
    (fun a _ b _ h => Fin.castLE_injective _ h)
    (fun l hl => ⟨⟨l.val, (Finset.mem_filter.1 hl).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    fun l _ => rfl).symm

/-- The slot of a strand of a cable is the offset of the cable plus the place in it. -/
theorem val_cableSlot (κ : Fin n → L) {N : ℕ} (hN : ∑ a, m (κ a) = N) (e : Fin n ≃ Fin n)
    (x : Σ a, Fin (m (κ a))) :
    (cableSlot (fun a => m (κ a)) hN e x : ℕ) =
      bundleOffset m (κ ∘ e.symm) (e x.1) + x.2 := by
  rw [bundleOffset_eq_cableOffset]
  exact cableSlot_val hN e x.1 x.2

/-- The crossing of the bundles in the slots `i` and `i + 1`. -/
def bundleBraid (κ : Fin n → L) (M : ℕ) (i : Fin (n - 1)) : BraidGroup M :=
  blockProd (shift (bundleOffset m κ i.val) (BraidGroup.σNat M))
    (m (κ ⟨i.val + 1, by omega⟩)) (m (κ ⟨i.val, by omega⟩))

/-- **A positive letter of a cabled braid is the crossing of two bundles.** -/
theorem cableStep_true (κ : Fin n → L) {N : ℕ} (hN : ∑ a, m (κ a) = N) (e : Fin n ≃ Fin n)
    (i : Fin (n - 1)) :
    cableStep (fun a => m (κ a)) hN e (i, true) = bundleBraid m (κ ∘ e.symm) N i := by
  set κ' := κ ∘ e.symm with hκ'
  set p : Fin n := ⟨i.val, by omega⟩ with hp
  set q : Fin n := ⟨i.val + 1, by omega⟩ with hq
  have hN' : ∑ a, m (κ' a) = N := (Equiv.sum_comp e.symm fun a => m (κ a)).trans hN
  have hsucc : bundleOffset m κ' q = bundleOffset m κ' p + m (κ' p) := bundleOffset_succ m κ' p
  have hle : bundleOffset m κ' p + m (κ' p) + m (κ' q) ≤ N :=
    hN' ▸ hsucc ▸ bundleOffset_add_le_sum m κ' q
  rw [bundleBraid, ← positivePermBraid_eq_blockProd hle]
  refine congrArg Hecke.positivePermBraid (Equiv.ext fun l => ?_)
  obtain ⟨⟨a, j⟩, rfl⟩ := (cableSlot (fun a => m (κ a)) hN (e.trans (slotSwap i))).surjective l
  refine Fin.ext ?_
  rw [Equiv.trans_apply, Equiv.symm_apply_apply, val_blockPerm, val_cableSlot, val_cableSlot]
  have he' : κ ∘ (e.trans (slotSwap i)).symm = κ' ∘ slotSwap i := funext fun x => by
    simp [hκ', slotSwap]
  rw [he', ← hκ', Equiv.trans_apply]
  dsimp only
  have hqq : bundleOffset m (κ' ∘ slotSwap i) q =
      bundleOffset m κ' p + m (κ' q) := by
    rw [show bundleOffset m (κ' ∘ slotSwap i) q = bundleOffset m (κ' ∘ slotSwap i) p +
        m ((κ' ∘ slotSwap i) p) from bundleOffset_succ m _ p,
      bundleOffset_comp_slotSwap m κ' i (show p.val ≠ i.val + 1 by simp [hp])]
    exact congrArg (fun x => _ + m (κ' x)) (Equiv.swap_apply_left _ _)
  have hm : m (κ a) = m (κ' (e a)) := by simp [hκ']
  have hj : j.val < m (κ' (e a)) := lt_of_lt_of_eq j.isLt hm
  rcases eq_or_ne (e a) p with h1 | h1
  · rw [h1] at hj ⊢
    rw [show slotSwap i p = q from Equiv.swap_apply_left _ _, hqq]
    split_ifs <;> omega
  rcases eq_or_ne (e a) q with h2 | h2
  · rw [h2] at hj ⊢
    rw [show slotSwap i q = p from Equiv.swap_apply_right _ _,
      bundleOffset_comp_slotSwap m κ' i (show p.val ≠ i.val + 1 by simp [hp]), hsucc]
    split_ifs <;> omega
  · rw [show slotSwap i (e a) = e a from Equiv.swap_apply_of_ne_of_ne h1 h2,
      bundleOffset_comp_slotSwap m κ' i (fun h => h2 (Fin.ext h))]
    have hne : (e a).val ≠ i.val := fun h => h1 (Fin.ext h)
    rcases lt_or_gt_of_ne hne with h | h
    · have := bundleOffset_add_le m κ' (j := e a) (l := p.val) h
      split_ifs <;> omega
    · have := bundleOffset_add_le m κ' (j := q) (l := (e a).val)
        (show i.val + 1 < (e a).val by
          have : (e a).val ≠ i.val + 1 := fun h => h2 (Fin.ext h)
          omega)
      rw [hsucc] at this
      split_ifs <;> omega

/-- **A negative letter of a cabled braid is the inverse of a crossing of two bundles.** -/
theorem cableStep_false (κ : Fin n → L) {N : ℕ} (hN : ∑ a, m (κ a) = N) (e : Fin n ≃ Fin n)
    (i : Fin (n - 1)) :
    cableStep (fun a => m (κ a)) hN e (i, false) =
      (bundleBraid m (κ ∘ e.symm ∘ slotSwap i) N i)⁻¹ := by
  have h := cableStep_true m κ hN (e.trans (slotSwap i)) i
  have he : (e.trans (slotSwap i)).trans (slotSwap i) = e := Equiv.ext fun x => by
    simp [slotSwap]
  have he' : κ ∘ (e.trans (slotSwap i)).symm = κ ∘ e.symm ∘ slotSwap i := funext fun x => by
    simp [slotSwap]
  rw [he'] at h
  rw [← h, cableStep, cableStep, cond_false, cond_true, he]

end QuantumInvariant
