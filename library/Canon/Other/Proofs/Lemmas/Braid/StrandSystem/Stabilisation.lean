import Canon.Other.Proofs.Braid.Markov
import Canon.Other.Proofs.Lemmas.Braid.Word.InclusionPure
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.InnermostLoop
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Words

/-!
# Stabilised words close to isotopic links

The closed link of a stabilised word is that of the word with an innermost loop.

## Main results

* `Canon.BraidWord.isIsotopic_closedLink_stabilization`: stabilisation keeps the closed link up to
  isotopy.
* `Canon.BraidWord.isIsotopicMatching_closedLink_stabilization`: and the components of the old
  positions.
-/

noncomputable section

open Set Function
open scoped ContDiff
open Real (smoothTransition)

namespace Canon.BraidWord

open BraidGroup StrandSystem

variable {k : ℕ}

/-- A word read on one strand more. -/
def addInnermost (w : BraidWord (k + 1)) : BraidWord (k + 2) :=
  w.map fun l => (⟨(l.1 : ℕ), by omega⟩, l.2)

/-- Reading a word on one strand more adds a straight strand to its braid. -/
lemma ofWord_addInnermost (w : BraidWord (k + 1)) :
    ofWord (addInnermost w) = inclusion (k + 1).le_succ (ofWord w) :=
  ofWord_map_inclusion _ w (fun i => ⟨(i : ℕ), by omega⟩) fun _ => rfl

/-- The drawing of a word read on one strand more: the old strands as before, the new one at
rest innermost. -/
lemma strand_addInnermost (w : BraidWord (k + 1)) (u : ℝ) :
    (∀ p : Fin (k + 1), strandX (addInnermost w) p.castSucc u = strandX w p u ∧
      strandY (addInnermost w) p.castSucc u = strandY w p u) ∧
    strandX (addInnermost w) (Fin.last (k + 1)) u = (k : ℝ) + 2 ∧
      strandY (addInnermost w) (Fin.last (k + 1)) u = 0 := by
  induction w generalizing u with
  | nil =>
    refine ⟨fun p => by simp [addInnermost, strandX, strandY], ?_, rfl⟩
    simp [addInnermost, strandX]
    ring
  | cons l w ih =>
    obtain ⟨i, b⟩ := l
    have hl : left (n := k + 2) ⟨(i : ℕ), by omega⟩ = (left i).castSucc := Fin.ext rfl
    have hr : right (n := k + 2) ⟨(i : ℕ), by omega⟩ = (right i).castSucc := Fin.ext rfl
    have hlast : ∀ p : Fin (k + 1), Fin.last (k + 1) ≠ p.castSucc := fun p =>
      (Fin.castSucc_ne_last p).symm
    obtain ⟨hp, hX, hY⟩ := ih (u - 1)
    simp only [addInnermost, List.map_cons]
    refine ⟨fun p => ?_, ?_, ?_⟩
    · simp only [strandX, strandY, hl, hr, (Fin.castSucc_injective _).swap_apply,
        Fin.castSucc_inj, Fin.val_castSucc]
      exact ⟨by rw [← (hp _).1]; rfl, by rw [← (hp _).2]; rfl⟩
    · simp only [strandX, hl, hr, Equiv.swap_apply_of_ne_of_ne (hlast _) (hlast _), sub_self,
        zero_mul, add_zero]
      exact hX
    · simp only [strandY, hl, hr, Equiv.swap_apply_of_ne_of_ne (hlast _) (hlast _),
        if_neg (hlast _), zero_mul, add_zero]
      exact hY

/-- The permutation of a word read on one strand more fixes the new strand. -/
lemma track_addInnermost_perm (w : BraidWord (k + 1)) :
    (∀ p : Fin (k + 1), (track (addInnermost w)).perm p.castSucc = ((track w).perm p).castSucc) ∧
      (track (addInnermost w)).perm (Fin.last (k + 1)) = Fin.last (k + 1) := by
  have hlen : (track (addInnermost w)).len = (track w).len := by simp [track, addInnermost]
  have h₁ : ∀ r, ((track (addInnermost w)).perm r : ℝ) + 1 =
      ((track (addInnermost w)).point r (track w).len).1 := fun r => by
    rw [(track (addInnermost w)).after r _ hlen.le]; rfl
  refine ⟨fun p => Fin.ext ?_, Fin.ext ?_⟩
  · have h₂ := congrArg Prod.fst ((track w).after p _ le_rfl)
    have := h₁ p.castSucc
    simp only [track, (strand_addInnermost w _).1 p, base] at this h₂ ⊢
    rw [h₂] at this
    exact_mod_cast add_right_cancel this
  · have := h₁ (Fin.last (k + 1))
    simp only [track, (strand_addInnermost w _).2.1] at this ⊢
    have : ((toPerm (ofWord (addInnermost w)))⁻¹ (Fin.last (k + 1)) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this

/-- The letter that crosses the two innermost strands of `k + 2`. -/
abbrev lastLetter (k : ℕ) (b : Bool) : Fin (k + 2 - 1) × Bool := (⟨k, by omega⟩, b)

/-- The drawing of the crossing of the two innermost strands. -/
lemma track_lastLetter (b : Bool) (u : ℝ) :
    (∀ p : Fin (k + 1), p ≠ Fin.last k →
      (track [lastLetter k b]).point p.castSucc u = ((p : ℝ) + 1, 0)) ∧
    (track [lastLetter k b]).point (Fin.last k).castSucc u = ((k : ℝ) + 1 + smoothTransition u,
      -((if b then 1 else -1) * (layerBump u / 2))) ∧
    (track [lastLetter k b]).point (Fin.last (k + 1)) u = ((k : ℝ) + 2 - smoothTransition u,
      (if b then 1 else -1) * (layerBump u / 2)) := by
  have hl : left (n := k + 2) (lastLetter k b).1 = (Fin.last k).castSucc := Fin.ext rfl
  have hr : right (n := k + 2) (lastLetter k b).1 = Fin.last (k + 1) := Fin.ext rfl
  have hne : Fin.last (k + 1) ≠ (Fin.last k).castSucc := (Fin.castSucc_ne_last _).symm
  refine ⟨fun p hp => ?_, ?_, ?_⟩
  · simp [track, strandX, strandY, hl, hr, hp, Equiv.swap_apply_of_ne_of_ne]
  · simp [track, strandX, strandY, hl, hr]
  · simp [track, strandX, strandY, hl, hr, hne]
    refine ⟨by ring, ?_⟩
    split_ifs <;> ring

/-- That crossing exchanges the two innermost positions. -/
lemma track_lastLetter_perm (b : Bool) :
    (track [lastLetter k b]).perm = Equiv.swap (Fin.last k).castSucc (Fin.last (k + 1)) := by
  cases b <;> simp [track] <;> rfl

/-- A repeated track at a time in the first period. -/
lemma close_point_of_mem {n : ℕ} (T : Track n) {L : ℝ} (hTL : T.len ≤ L) (hL : 0 < L) (p : Fin n)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (T.close L hTL hL).point p t = T.point p (t * L) := by
  rcases ht.2.eq_or_lt with rfl | h
  · have e : (T.close L hTL hL).point p 1 = T.point (T.perm p) 0 := by
      simp [Track.close, repeatPoint]
    rw [e, T.before _ 0 le_rfl, one_mul, T.after p L hTL]
  · simp [Track.close, repeatPoint, Int.floor_eq_zero_iff.2 ⟨ht.1, h⟩,
      Int.fract_eq_self.2 ⟨ht.1, h⟩]

/-- A word with the last crossing from the time `m + 1` to `m + 2` of the period `m + 3`, `m` its
length, is the word with an innermost loop. -/
lemma innermostLoop_addInnermost (w : BraidWord (k + 1)) (b : Bool) {m L : ℝ}
    (hm : m = (List.length w : ℝ)) (hLdef : L = m + 3) (hL : 0 < L)
    (hd : (track (addInnermost w)).len ≤ m + 1)
    (hTL : ((track (addInnermost w)).appendAt (track [lastLetter k b]) (m + 1) hd).len ≤ L)
    (hwL : (track w).len ≤ L) :
    InnermostLoop ((track w).close L hwL hL)
      (((track (addInnermost w)).appendAt (track [lastLetter k b]) (m + 1) hd).close L hTL hL)
      (if b then 1 else -1) ((m + 1 / 2) / L) ((m + 1) / L) ((m + 2) / L) := by
  have hm₀ : (0 : ℝ) ≤ m := hm ▸ Nat.cast_nonneg _
  set T := track (addInnermost w) with hT
  set S := track [lastLetter k b] with hS
  set P := (track w).close L hwL hL with hP
  set Q := (T.appendAt S (m + 1) hd).close L hTL hL with hQ
  obtain ⟨hπ, hπl⟩ := track_addInnermost_perm w
  have hσ : loopStart P = (track w).perm.symm (Fin.last k) := rfl
  have hσb : (track w).perm (loopStart P) = Fin.last k := by rw [hσ, Equiv.apply_symm_apply]
  have hSp := track_lastLetter_perm (k := k) b
  have hne : ∀ p, p ≠ loopStart P → (track w).perm p ≠ Fin.last k := fun p hp e =>
    hp (by rw [hσ, ← e, Equiv.symm_apply_apply])
  have hQpt : ∀ r t, t ∈ Icc (0 : ℝ) 1 →
      Q.point r t = (T.appendAt S (m + 1) hd).point r (t * L) :=
    fun r t ht => close_point_of_mem _ _ hL r ht
  have hPpt : ∀ p t, t ∈ Icc (0 : ℝ) 1 → P.point p t = (track w).point p (t * L) :=
    fun p t ht => close_point_of_mem _ _ hL p ht
  have hafter : ∀ p t, t ∈ Icc (0 : ℝ) 1 → m ≤ t * L →
      P.point p t = base ((track w).perm p) := fun p t ht h => by
    rw [hPpt p t ht]; exact (track w).after p _ (show (w.length : ℝ) ≤ _ from hm ▸ h)
  have hdiv : ∀ t x : ℝ, t ≤ x / L → t * L ≤ x := fun t x h => (le_div_iff₀ hL).1 h
  have hdiv' : ∀ t x : ℝ, x / L ≤ t → x ≤ t * L := fun t x h => (div_le_iff₀ hL).1 h
  have hbelow : ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, t * L ≤ m + 1 →
      Q.point p.castSucc t = P.point p t := fun p t ht h => by
    rw [hQpt _ t ht, hPpt p t ht, T.appendAt_point_of_le S _ h]
    simp [hT, track, (strand_addInnermost w _).1 p]
  have habove : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, m + 1 ≤ t * L →
      Q.point r t = S.point (T.perm r) (t * L - (m + 1)) := fun r t ht h => by
    rw [hQpt r t ht, T.appendAt_point_of_ge S _ h]
  have hθ : (m + 1) / L < (m + 2) / L := div_lt_div_of_pos_right (by linarith) hL
  have hθ2 : (m + 2) / L ≤ 1 := (div_le_one hL).2 (by linarith)
  have hθ0 : (0 : ℝ) ≤ (m + 1) / L := by positivity
  refine ⟨by cases b <;> simp, by positivity, div_lt_div_of_pos_right (by linarith) hL, hθ,
    (div_lt_one hL).2 (by linarith), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    show (S.perm * T.perm) p.castSucc = _
    rw [Equiv.Perm.mul_apply, hπ, hSp, Equiv.swap_apply_of_ne_of_ne
      (fun e => hne p hp (Fin.castSucc_inj.1 e)) (Fin.castSucc_ne_last _)]
    rfl
  · show (S.perm * T.perm) _ = _
    rw [Equiv.Perm.mul_apply, hπ, hσb, hSp, Equiv.swap_apply_left]
  · show (S.perm * T.perm) _ = _
    rw [Equiv.Perm.mul_apply, hπl, hSp, Equiv.swap_apply_right]
  · intro p t ht
    rw [hPpt p t ⟨ht.1, ht.2.le⟩]
    simpa [track] using (strand_mem_box w p (t * L)).1.2
  · intro p hp t ht
    have ht0 : 0 ≤ t := le_trans (by positivity) ht.1.le
    rw [hafter p t ⟨ht0, ht.2.le⟩ (le_trans (by linarith) (hdiv' t _ ht.1.le))]
    have : ((track w).perm p : ℕ) < k := Fin.val_lt_last (hne p hp)
    simpa [base] using this
  · intro t ht
    rw [hafter _ t ⟨le_trans (by positivity) ht.1, ht.2⟩
      (le_trans (by linarith) (hdiv' t _ ht.1)), hσb]
    simp [base]
  · intro p t ht hp
    rcases le_or_gt (t * L) (m + 1) with h | h
    · exact hbelow p t ht h
    · have hp' : p ≠ loopStart P := hp.resolve_right fun h' =>
        h.not_ge (hdiv t _ h')
      rw [habove _ t ht h.le, hπ, hafter p t ht (by linarith)]
      exact (track_lastLetter b _).1 _ (hne p hp')
  · intro t ht
    rw [hQpt _ t ⟨ht.1, ht.2.trans (by linarith)⟩, T.appendAt_point_of_le S _ (hdiv t _ ht.2)]
    simp [hT, track, (strand_addInnermost w _).2]
  · intro t ht
    have h := hdiv' t _ ht.1
    rw [habove _ t ⟨le_trans (by positivity) ht.1, ht.2⟩ (by linarith), hπ, hσb,
      (track_lastLetter b _).2.1, smoothTransition.one_of_one_le (by linarith),
      layerBump_outside (.inr (by linarith))]
    simp
    ring
  · intro t ht
    have h := hdiv' t _ ht.1
    rw [habove _ t ⟨le_trans (by positivity) ht.1, ht.2⟩ (by linarith), hπl,
      (track_lastLetter b _).2.2, smoothTransition.one_of_one_le (by linarith),
      layerBump_outside (.inr (by linarith))]
    simp
    ring
  · intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 := (div_lt_iff₀ hL).1 ht.1
    have h2 := (lt_div_iff₀ hL).1 ht.2
    rw [habove _ t ht' h1.le, habove _ t ht' h1.le, hπ, hσb, hπl, (track_lastLetter b _).2.1,
      (track_lastLetter b _).2.2]
    have h0 : 0 < smoothTransition (t * L - (m + 1)) := smoothTransition.pos_of_pos (by linarith)
    have h3 : smoothTransition (t * L - (m + 1)) < 1 :=
      smoothTransition.lt_one_of_lt_one (by linarith)
    constructor <;> dsimp only <;> linarith
  · intro t ht _
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 := (div_lt_iff₀ hL).1 ht.1
    have h2 := (lt_div_iff₀ hL).1 ht.2
    rw [habove _ t ht' h1.le, habove _ t ht' h1.le, hπ, hσb, hπl, (track_lastLetter b _).2.1,
      (track_lastLetter b _).2.2]
    have hB := layerBump_pos (show 0 < t * L - (m + 1) by linarith) (by linarith)
    cases b <;> simp <;> linarith

/-- The time at which a second track starts does not matter. -/
lemma isIsotopicMatching_close_appendAt_appendAt {n : ℕ} (T S : Track n) {a a' L : ℝ}
    (ha : T.len ≤ a)
    (ha' : T.len ≤ a') (hL : 0 < L) (h : a + S.len ≤ L) (h' : a' + S.len ≤ L) :
    ((T.appendAt S a ha).close L h hL).toLink.IsIsotopicMatching
      ((T.appendAt S a' ha').close L h' hL).toLink ((T.appendAt S a ha).close L h hL).componentOf
      ((T.appendAt S a' ha').close L h' hL).componentOf := by
  have hd : ∀ u ∈ Icc (0 : ℝ) 1, T.len ≤ a + u * (a' - a) ∧ a + u * (a' - a) + S.len ≤ L :=
    fun u hu => ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
  exact Track.isIsotopicMatching_close_of_family
    (fun u p t => T.point p (t * L) +
      (S.point (T.perm p) (t * L - (a + u * (a' - a))) - base (T.perm p)))
    (fun p => ((T.contDiff p).comp (by fun_prop)).add
      (((S.contDiff _).comp (by fun_prop)).sub contDiff_const))
    (fun u hu p t ht => (T.appendAt S _ (hd u hu).1).before_scale hL p ht)
    (fun u hu p t ht => (T.appendAt S _ (hd u hu).1).after_scale (hd u hu).2 hL p ht)
    (fun u hu t => (T.appendAt S _ (hd u hu).1).injective _)
    (fun p t => by simp [Track.appendAt]) fun p t => by simp [Track.appendAt]

/-- The closed link of a word followed by the crossing of the two innermost strands, read on one
strand more, is that of the word, the components through the old positions kept. -/
theorem isIsotopicMatching_closedLink_addInnermost (w : BraidWord (k + 1)) (b : Bool) :
    (closedLink (addInnermost w ++ [lastLetter k b])).IsIsotopicMatching w.closedLink
      (componentAt (addInnermost w ++ [lastLetter k b]) ∘ Fin.castSucc) w.componentAt := by
  set m : ℝ := (List.length w : ℝ)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  set L : ℝ := m + 3 with hLdef
  have hL : 0 < L := by positivity
  set T := track (addInnermost w) with hT
  set S := track [lastLetter k b] with hS
  have hTlen : T.len = m := by simp [hT, track, addInnermost, m]
  have hSlen : S.len = 1 := by simp [hS, track]
  have hd : ∀ u : ℝ, 0 ≤ u → T.len ≤ m + u := fun u hu => by linarith
  have hTL : ∀ u : ℝ, ∀ hu : 0 ≤ u, u ≤ 1 → (T.appendAt S (m + u) (hd u hu)).len ≤ L :=
    fun u _ hu1 => by show m + u + S.len ≤ L; linarith
  have hwL : (track w).len ≤ L := by show (w.length : ℝ) ≤ L; linarith
  refine ((isIsotopicMatching_closedLink_close (addInnermost w ++ [lastLetter k b])
    (T := T.appendAt S (m + 0) (hd 0 le_rfl)) (track_append_perm _ _).symm (fun p t => ?_)
    (hTL 0 le_rfl zero_le_one) (by simp [track, addInnermost]; linarith) hL).comp
    Fin.castSucc).trans ?_
  · rw [track_append_point]
    simp [hT, hS, Track.appendAt, addInnermost, m]
  refine ((isIsotopicMatching_close_appendAt_appendAt T S (hd 0 le_rfl) (hd 1 zero_le_one) hL
    (hTL 0 le_rfl zero_le_one) (hTL 1 zero_le_one le_rfl)).comp Fin.castSucc).trans ?_
  exact Link.IsIsotopicMatching.trans
    (innermostLoop_addInnermost w b rfl hLdef hL (hd 1 zero_le_one) (hTL 1 zero_le_one le_rfl)
      hwL).isIsotopicMatching
    ((track w).isIsotopicMatching_close w.length_le_succ w.succ_length_pos hwL hL).symm

/-- The closed link of a word followed by the crossing of the two innermost strands, read on one
strand more, is that of the word. -/
theorem isIsotopic_closedLink_addInnermost (w : BraidWord (k + 1)) (b : Bool) :
    (closedLink (addInnermost w ++ [lastLetter k b])).IsIsotopic w.closedLink :=
  (isIsotopicMatching_closedLink_addInnermost w b).isIsotopic

/-- Stabilisation does not change the closed link up to isotopy, nor the components through the
old positions. -/
theorem isIsotopicMatching_closedLink_stabilization {n : ℕ} (w : BraidWord n) (hn : 0 < n)
    (b : Bool) (w' : BraidWord (n + 1)) (h : ofWord w' = stabilization hn (ofWord w) b) :
    w'.closedLink.IsIsotopicMatching w.closedLink (w'.componentAt ∘ Fin.castSucc)
      w.componentAt := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  refine ((isIsotopicMatching_closedLink_of_ofWord_eq ?_).comp Fin.castSucc).trans
    (isIsotopicMatching_closedLink_addInnermost w b)
  rw [h, ofWord_append, ofWord_addInnermost, stabilization]
  cases b <;> simp [lastLetter, ofWord]

/-- Stabilisation does not change the closed link up to isotopy. -/
theorem isIsotopic_closedLink_stabilization {n : ℕ} (w : BraidWord n) (hn : 0 < n) (b : Bool)
    (w' : BraidWord (n + 1)) (h : ofWord w' = stabilization hn (ofWord w) b) :
    w'.closedLink.IsIsotopic w.closedLink :=
  (isIsotopicMatching_closedLink_stabilization w hn b w' h).isIsotopic

end Canon.BraidWord
