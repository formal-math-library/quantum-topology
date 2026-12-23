import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Words
import Canon.Other.Proofs.Lemmas.Braid.Word.ShiftPerm
import Canon.Other.Proofs.Lemmas.Knot.Tangle.BraidSlices

/-!
# Motions in blocks of three neighbouring positions

Points at the standard positions are divided into blocks of three from a position `n` on. Each
block moves by itself in an interval of time of its own, staying between the two positions beside
it. The word made of pure words shifted into the blocks is drawn so.

## Main definitions

* `Canon.StrandSystem.blockPoint`: the motion.
* `Canon.StrandSystem.IsBlockMotion`: the conditions on the motions of the blocks.
* `Canon.StrandSystem.blockTrack`: the track.
* `Canon.BraidWord.blocksWord`: words shifted into the blocks.

## Main results

* `Canon.BraidWord.track_blocksWord_point`: its track is such a motion.
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon

namespace StrandSystem

variable {N d n : ℕ}

/-- The position `q` of the block `k`. -/
def blockPlace (hN : n + 3 * d ≤ N) (k : Fin d) (q : Fin 3) : Fin N :=
  ⟨n + 3 * k + q, by omega⟩

/-- A point of the plane carried from the first three positions to those after the position
`o`. -/
def toBlock (o : ℕ) (v : ℝ × ℝ) : ℝ × ℝ :=
  ((o : ℝ) + v.1, v.2)

/-- The blocks of three positions from `n` on move by `F`, the block `k` from the time `s k`, and
the other points rest. -/
def blockPoint (n : ℕ) (s : Fin d → ℝ) (F : Fin d → Fin 3 → ℝ → ℝ × ℝ) (p : Fin N) (t : ℝ) :
    ℝ × ℝ :=
  if h : n ≤ p ∧ ((p : ℕ) - n) / 3 < d then
    toBlock (n + 3 * (((p : ℕ) - n) / 3))
      (F ⟨_, h.2⟩ ⟨((p : ℕ) - n) % 3, Nat.mod_lt _ (by norm_num)⟩ (t - s ⟨_, h.2⟩))
  else base p

theorem blockPoint_blockPlace (hN : n + 3 * d ≤ N) (s : Fin d → ℝ)
    (F : Fin d → Fin 3 → ℝ → ℝ × ℝ) (k : Fin d) (q : Fin 3) (t : ℝ) :
    blockPoint n s F (blockPlace hN k q) t = toBlock (n + 3 * k) (F k q (t - s k)) := by
  have hk : ((blockPlace hN k q : ℕ) - n) / 3 = k := by simp only [blockPlace]; omega
  have hq : ((blockPlace hN k q : ℕ) - n) % 3 = q := by simp only [blockPlace]; omega
  rw [blockPoint, dif_pos ⟨by simp only [blockPlace]; omega, hk.trans_lt k.isLt⟩]
  simp only [hk, hq]

theorem blockPoint_of_not (hN : n + 3 * d ≤ N) (s : Fin d → ℝ) (F : Fin d → Fin 3 → ℝ → ℝ × ℝ)
    {p : Fin N} (hp : ∀ k q, p ≠ blockPlace hN k q) (t : ℝ) : blockPoint n s F p t = base p := by
  refine dif_neg fun h => hp ⟨_, h.2⟩ ⟨((p : ℕ) - n) % 3, Nat.mod_lt _ (by norm_num)⟩ (Fin.ext ?_)
  simp only [blockPlace]
  omega

theorem toBlock_base (hN : n + 3 * d ≤ N) (k : Fin d) (q : Fin 3) :
    toBlock (n + 3 * k) (base q) = base (blockPlace hN k q) := by
  simp [toBlock, base, blockPlace, Prod.ext_iff]
  ring

/-- The block `k` moves from the time `s k` for at most the time `ℓ k`, by a motion of three
distinct points between the first coordinates `0` and `4`; the intervals follow one another
between `0` and `E`. -/
structure IsBlockMotion (s ℓ : Fin d → ℝ) (F : Fin d → Fin 3 → ℝ → ℝ × ℝ) (E : ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ s k ∧ 0 ≤ ℓ k ∧ s k + ℓ k ≤ E
  ordered : ∀ j k, j < k → s j + ℓ j ≤ s k
  contDiff : ∀ k q, ContDiff ℝ ∞ (F k q)
  before : ∀ k q t, t ≤ 0 → F k q t = base q
  after : ∀ k q t, ℓ k ≤ t → F k q t = base q
  injective : ∀ k t, Injective fun q => F k q t
  mem : ∀ k q t, 0 < t → t < ℓ k → (F k q t).1 ∈ Ioo (0 : ℝ) 4

variable {s ℓ : Fin d → ℝ} {F : Fin d → Fin 3 → ℝ → ℝ × ℝ} {E : ℝ}

theorem blockPoint_eq_base (hN : n + 3 * d ≤ N) (h : IsBlockMotion s ℓ F E) {k : Fin d}
    {t : ℝ} (ht : t ≤ s k ∨ s k + ℓ k ≤ t) (q : Fin 3) :
    blockPoint n s F (blockPlace hN k q) t = base (blockPlace hN k q) := by
  rw [blockPoint_blockPlace, ← toBlock_base hN]
  congr 1
  rcases ht with ht | ht
  · exact h.before k q _ (by linarith)
  · exact h.after k q _ (by linarith)

theorem blockPoint_injective (hN : n + 3 * d ≤ N) (h : IsBlockMotion s ℓ F E) (t : ℝ) :
    Injective fun p : Fin N => blockPoint n s F p t := by
  -- a point either rests or belongs to the block that moves
  have key : ∀ p : Fin N, blockPoint n s F p t = base p ∨
      ∃ k q, p = blockPlace hN k q ∧ s k < t ∧ t < s k + ℓ k := fun p => by
    by_cases hp : ∃ k q, p = blockPlace hN k q
    · obtain ⟨k, q, rfl⟩ := hp
      by_cases ht : t ≤ s k ∨ s k + ℓ k ≤ t
      · exact .inl (blockPoint_eq_base hN h ht q)
      · simp only [not_or, not_le] at ht
        exact .inr ⟨k, q, rfl, ht⟩
    · exact .inl (blockPoint_of_not hN s F (fun k q e => hp ⟨k, q, e⟩) t)
  have apart : ∀ {p : Fin N} {k q}, blockPoint n s F p t = blockPoint n s F (blockPlace hN k q) t →
      blockPoint n s F p t = base p → s k < t → t < s k + ℓ k →
      ∃ q', p = blockPlace hN k q' := fun {p k q} e hp h₁ h₂ => by
    have hm := h.mem k q (t - s k) (by linarith) (by linarith)
    rw [hp, blockPoint_blockPlace] at e
    have e₁ := congrArg Prod.fst e
    simp [toBlock, base] at e₁
    have l : ((n + 3 * k : ℕ) : ℝ) < ((p : ℕ) + 1 : ℕ) := by push_cast; linarith [hm.1]
    have u : (((p : ℕ) + 1 : ℕ) : ℝ) < ((n + 3 * k + 4 : ℕ) : ℝ) := by push_cast; linarith [hm.2]
    rw [Nat.cast_lt] at l u
    exact ⟨⟨p - (n + 3 * k), by omega⟩, Fin.ext (by simp only [blockPlace]; omega)⟩
  intro p p' e
  simp only at e
  rcases key p with hp | ⟨k, q, rfl, h₁, h₂⟩ <;> rcases key p' with hp' | ⟨k', q', rfl, h₁', h₂'⟩
  · exact base_injective (hp.symm.trans (e.trans hp'))
  · obtain ⟨r, rfl⟩ := apart e hp h₁' h₂'
    rw [blockPoint_blockPlace, blockPoint_blockPlace] at e
    rw [h.injective k' (t - s k') (a₁ := r) (a₂ := q')
      (by simpa [toBlock, Prod.ext_iff] using e)]
  · obtain ⟨r, rfl⟩ := apart e.symm hp' h₁ h₂
    rw [blockPoint_blockPlace, blockPoint_blockPlace] at e
    rw [h.injective k (t - s k) (a₁ := q) (a₂ := r)
      (by simpa [toBlock, Prod.ext_iff] using e)]
  · obtain rfl : k = k' := by
      rcases lt_trichotomy k k' with hk | hk | hk
      · linarith [h.ordered k k' hk]
      · exact hk
      · linarith [h.ordered k' k hk]
    rw [blockPoint_blockPlace, blockPoint_blockPlace] at e
    rw [h.injective k (t - s k) (a₁ := q) (a₂ := q') (by simpa [toBlock, Prod.ext_iff] using e)]

/-- A smooth family of motions of blocks gives a smooth family. -/
theorem contDiff_blockPoint {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hN : n + 3 * d ≤ N) {s : X → Fin d → ℝ} {F : X → Fin d → Fin 3 → ℝ → ℝ × ℝ}
    (hs : ∀ k, ContDiff ℝ ∞ fun x => s x k)
    (hF : ∀ k q, ContDiff ℝ ∞ fun x : X × ℝ => F x.1 k q x.2) (p : Fin N) :
    ContDiff ℝ ∞ fun x : X × ℝ => blockPoint n (s x.1) (F x.1) p x.2 := by
  by_cases hp : ∃ k q, p = blockPlace hN k q
  · obtain ⟨k, q, rfl⟩ := hp
    simp only [blockPoint_blockPlace, toBlock]
    have h := (hF k q).comp (contDiff_fst.prodMk (contDiff_snd.sub ((hs k).comp contDiff_fst)))
    exact (contDiff_const.add h.fst).prodMk h.snd
  · simp only [blockPoint_of_not hN _ _ fun k q e => hp ⟨k, q, e⟩]
    exact contDiff_const

theorem blockPoint_eq_base_of_outside (hN : n + 3 * d ≤ N) (h : IsBlockMotion s ℓ F E) {t : ℝ}
    (ht : t ≤ 0 ∨ E ≤ t) (p : Fin N) : blockPoint n s F p t = base p := by
  by_cases hp : ∃ k q, p = blockPlace hN k q
  · obtain ⟨k, q, rfl⟩ := hp
    refine blockPoint_eq_base hN h ?_ q
    obtain ⟨h₀, h₁, h₂⟩ := h.nonneg k
    rcases ht with ht | ht
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  · exact blockPoint_of_not hN s F (fun k q e => hp ⟨k, q, e⟩) t

/-- The track of a motion of blocks. -/
def blockTrack (hN : n + 3 * d ≤ N) (h : IsBlockMotion s ℓ F E) (hE : 0 ≤ E) : Track N where
  perm := 1
  len := E
  point := blockPoint n s F
  len_nonneg := hE
  contDiff p := (contDiff_blockPoint (X := ℝ) hN (s := fun _ => s) (F := fun _ => F)
    (fun _ => contDiff_const) (fun k q => (h.contDiff k q).comp contDiff_snd) p).comp
      (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun t : ℝ => ((0 : ℝ), t))
  injective t := blockPoint_injective hN h t
  before p _ ht := blockPoint_eq_base_of_outside hN h (.inl ht) p
  after p _ ht := by simpa using blockPoint_eq_base_of_outside hN h (.inr ht) p

end StrandSystem

namespace BraidWord

open StrandSystem BraidGroup
open SlicedTangle (shiftWord ofWord_shiftWord)

variable {N d n m : ℕ}

/-- Among straight strands a word draws its strands, moved to the right, on its positions. -/
theorem track_shiftWord_point (o : ℕ) (h : o + m ≤ N) (w : BraidWord m) (p : Fin N) (t : ℝ) :
    (track (shiftWord o h w)).point p t =
      if hp : o ≤ p ∧ (p : ℕ) < o + m then toBlock o ((track w).point ⟨p - o, by omega⟩ t)
      else base p := by
  induction w generalizing p t with
  | nil =>
    split_ifs with hp
    · simp [track, shiftWord, strandX, strandY, toBlock, Nat.cast_sub hp.1, Prod.ext_iff]
      ring
    · simp [track, shiftWord, strandX, strandY, base]
  | cons l w ih =>
    set L : Fin (N - 1) × Bool := (⟨o + l.1, by omega⟩, l.2) with hL
    have hw : shiftWord o h (l :: w) = L :: shiftWord o h w := rfl
    have hi := Equiv.swap_apply_def (left L.1) (right L.1) p
    by_cases hp : o ≤ (p : ℕ) ∧ (p : ℕ) < o + m
    · rw [dif_pos hp]
      set p' : Fin m := ⟨p - o, by omega⟩ with hp'
      have hswap : ((Equiv.swap (left L.1) (right L.1) p : Fin N) : ℕ) =
          o + (Equiv.swap (left l.1) (right l.1) p' : Fin m) := by
        simp only [Equiv.swap_apply_def, hL, hp', left, right, Fin.ext_iff]
        split_ifs <;> simp only [] <;> omega
      have hq : o ≤ ((Equiv.swap (left L.1) (right L.1) p : Fin N) : ℕ) ∧
          ((Equiv.swap (left L.1) (right L.1) p : Fin N) : ℕ) < o + m := by
        rw [hswap]; omega
      have e := ih (Equiv.swap (left L.1) (right L.1) p) (t - 1)
      rw [dif_pos hq, show (⟨_, _⟩ : Fin m) = Equiv.swap (left l.1) (right l.1) p' from
        Fin.ext (show _ - o = _ by omega)] at e
      simp only [track, toBlock, Prod.ext_iff] at e
      have hpc : (p : ℝ) = o + (p' : ℕ) := by simp [hp', Nat.cast_sub hp.1]
      have hl : (p = left L.1 ↔ p' = left l.1) ∧ (p = right L.1 ↔ p' = right l.1) := by
        simp only [hL, hp', left, right, Fin.ext_iff]; omega
      rw [hw]
      simp only [track, strandX, strandY, toBlock, Prod.ext_iff, hL]
      simp only [hL] at e hswap hl
      simp only [hl.1, hl.2]
      constructor
      · rw [e.1, hswap, hpc]
        push_cast
        ring
      · linarith [e.2]
    · rw [dif_neg hp]
      have hne : p ≠ left L.1 ∧ p ≠ right L.1 := by
        simp only [hL, left, right, ne_eq, Fin.ext_iff]
        constructor <;> intro e <;> exact hp ⟨by omega, by omega⟩
      have hs : Equiv.swap (left L.1) (right L.1) p = p := Equiv.swap_apply_of_ne_of_ne hne.1 hne.2
      have e := ih p (t - 1)
      rw [dif_neg hp] at e
      simp only [track, base, Prod.ext_iff] at e
      rw [hw]
      simp [track, strandX, strandY, base, hs, hne.1, hne.2, e.1, Prod.ext_iff]
      linarith [e.2]

/-- Words shifted into the blocks of three positions from `n` on, one after another. -/
def blocksWord : ∀ {d : ℕ} (n : ℕ), n + 3 * d ≤ N → (Fin d → BraidWord 3) → BraidWord N
  | 0, _, _, _ => []
  | _ + 1, n, h, W => shiftWord n (by omega) (W 0) ++
      blocksWord (n + 3) (by omega) fun k => W k.succ

/-- The times at which the words begin. -/
def blockTime : ∀ {d : ℕ}, (Fin d → BraidWord 3) → Fin d → ℝ
  | 0, _, k => k.elim0
  | _ + 1, W, k => Fin.cases 0 (fun j => (W 0).length + blockTime (fun i => W i.succ) j) k

theorem toPerm_shift_eq_one (o : ℕ) (h : o + m ≤ N) {g : BraidGroup m} (hg : toPerm g = 1) :
    toPerm (shift o h g) = 1 :=
  MonoidHom.mem_ker.1 (shift_mem_pureBraidGroup h (MonoidHom.mem_ker.2 hg))

/-- Pure words in blocks are drawn as the motion of the blocks by their tracks. -/
theorem track_blocksWord_point {d : ℕ} {n : ℕ} (h : n + 3 * d ≤ N) (W : Fin d → BraidWord 3)
    (hW : ∀ k, toPerm (ofWord (W k)) = 1) (p : Fin N) (t : ℝ) :
    (track (blocksWord n h W)).point p t =
      blockPoint n (blockTime W) (fun k => (track (W k)).point) p t := by
  induction d generalizing n p t with
  | zero => simp [blocksWord, track, blockPoint, strandX, strandY, base]
  | succ d ih =>
    set W' : Fin d → BraidWord 3 := fun k => W k.succ
    set v := shiftWord n (show n + 3 ≤ N by omega) (W 0) with hv
    have hperm : (track v).perm = 1 := by
      simp [track, v, ofWord_shiftWord, toPerm_shift_eq_one _ _ (hW 0)]
    have hlen : (v.length : ℝ) = (W 0).length := by simp [v, shiftWord]
    rw [show blocksWord n h W = v ++ blocksWord (n + 3) (by omega) W' from rfl, track_append_point]
    simp only [Track.appendAt]
    rw [hperm, hlen]
    simp only [Equiv.Perm.one_apply]
    rw [ih (n := n + 3) (by omega) W' (fun k => hW _) p, hv, track_shiftWord_point]
    by_cases hp : ∃ k q, p = blockPlace h k q
    · obtain ⟨k, q, rfl⟩ := hp
      induction k using Fin.cases with
      | zero =>
        have hin : n ≤ (blockPlace h 0 q : ℕ) ∧ (blockPlace h 0 q : ℕ) < n + 3 := by
          simp [blockPlace]
        rw [dif_pos hin, blockPoint_of_not (show n + 3 + 3 * d ≤ N by omega) _ _ (fun k q' e => by
            simp [blockPlace, Fin.ext_iff] at e; omega),
          blockPoint_blockPlace, sub_self, add_zero]
        simp [blockTime, show (⟨(blockPlace h 0 q : ℕ) - n, by omega⟩ : Fin 3) = q from
          Fin.ext (by simp [blockPlace])]
      | succ k =>
        have hout : ¬(n ≤ (blockPlace h k.succ q : ℕ) ∧ (blockPlace h k.succ q : ℕ) < n + 3) := by
          simp [blockPlace]; omega
        have he : blockPlace h k.succ q = blockPlace (show n + 3 + 3 * d ≤ N by omega) k q :=
          Fin.ext (by simp [blockPlace]; omega)
        rw [dif_neg hout, blockPoint_blockPlace, he, blockPoint_blockPlace, add_sub_cancel]
        simp only [blockTime, Fin.cases_succ, Fin.val_succ, W']
        congr 1
        · omega
        · rw [sub_sub]
    · have hout : ¬(n ≤ (p : ℕ) ∧ (p : ℕ) < n + 3) := fun e =>
        hp ⟨0, ⟨p - n, by omega⟩, Fin.ext (by simp [blockPlace]; omega)⟩
      rw [dif_neg hout, blockPoint_of_not h _ _ fun k q e => hp ⟨k, q, e⟩,
        blockPoint_of_not (show n + 3 + 3 * d ≤ N by omega) _ _ fun k q e => hp ⟨k.succ, q, e.trans
          (Fin.ext (by simp [blockPlace]; omega))⟩, sub_self, add_zero]

end BraidWord

end Canon

end
