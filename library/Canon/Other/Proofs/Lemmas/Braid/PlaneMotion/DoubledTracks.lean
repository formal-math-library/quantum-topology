import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Confine
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Laws
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Parallels
import Canon.Other.Proofs.Lemmas.Braid.StrandCableGroup
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Cabled

/-!
# The tracks of a word with one strand doubled

A strand of a spread track is doubled by opening the horizontal coordinate by one unit just after
it and putting the new strand half a unit along. A letter with a doubled strand has this order in
depth, so letter by letter the tracks of a word with a strand doubled are those of the word with
the parallel strand. For a pure word they are its parallels.

## Main definitions

* `Canon.PlaneMotion.widen`: the opened coordinate;
* `Canon.StrandSystem.Track.doubled`: a track with one strand doubled.

## Main results

* `Canon.BraidWord.exists_family_doubled`: the cable word is drawn by the doubled track.
* `Canon.PlaneMotion.homotopic_cableWord`: doubling a pure word gives parallels.
-/

noncomputable section

open Set Function
open scoped ContDiff
open Real (smoothTransition)

namespace Canon

namespace PlaneMotion

/-- The coordinate opened by one unit just after `c`. -/
def widen (c u : ℝ) : ℝ := u + smoothTransition (u - c)

lemma strictMono_widen (c : ℝ) : StrictMono (widen c) := fun _ _ h =>
  add_lt_add_of_lt_of_le h (smoothTransition.monotone (by linarith))

lemma widen_half (c : ℝ) : widen c (c + 1 / 2) = c + 1 := by
  rw [widen, add_sub_cancel_left, smoothTransition_half]
  ring

variable {n : ℕ}

/-- The shift of the strands when `q` is doubled. -/
def doubleShift (q : Fin n) (m : Fin (n + 1)) : ℝ := if m = q.succ then 1 / 2 else 0

lemma doubleShift_mem (q : Fin n) (m : Fin (n + 1)) : doubleShift q m ∈ Icc (0 : ℝ) (1 / 2) := by
  unfold doubleShift
  split_ifs <;> norm_num

lemma predAbove_succ_succAbove (q j : Fin n) : q.predAbove (q.succ.succAbove j) = j := by
  rcases le_or_gt j q with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.2 h),
      Fin.predAbove_castSucc_of_le _ _ h]
  · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.2 h),
      Fin.predAbove_succ_of_le _ _ h.le]

lemma doubleShift_succAbove (q j : Fin n) : doubleShift q (q.succ.succAbove j) = 0 :=
  if_neg (Fin.succAbove_ne _ _)

/-- A doubled strand and its parallel are told apart by their shifts. -/
lemma eq_of_predAbove_eq {q : Fin n} {m m' : Fin (n + 1)}
    (h : q.predAbove m = q.predAbove m') (h' : doubleShift q m = doubleShift q m') : m = m' := by
  rcases Fin.eq_self_or_eq_succAbove q.succ m with rfl | ⟨j, rfl⟩ <;>
    rcases Fin.eq_self_or_eq_succAbove q.succ m' with rfl | ⟨j', rfl⟩
  · rfl
  · simp [doubleShift] at h'
  · simp [doubleShift] at h'
  · rw [predAbove_succ_succAbove, predAbove_succ_succAbove] at h
    rw [h]

/-- The opened coordinate puts the slots in place. -/
lemma widen_slot (q : Fin n) (m : Fin (n + 1)) :
    widen ((q : ℝ) + 1) ((q.predAbove m : ℝ) + 1 + doubleShift q m) = (m : ℝ) + 1 := by
  rcases Fin.eq_self_or_eq_succAbove q.succ m with rfl | ⟨j, rfl⟩
  · rw [Fin.predAbove_succ_self, doubleShift, if_pos rfl, widen_half]
    simp
  rw [predAbove_succ_succAbove, doubleShift_succAbove, add_zero, widen]
  rcases le_or_gt j q with h | h
  · have : (j : ℝ) ≤ q := by exact_mod_cast h
    rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.2 h),
      smoothTransition.zero_of_nonpos (by linarith)]
    simp
  · have : (q : ℝ) + 1 ≤ j := by exact_mod_cast (show (q : ℕ) + 1 ≤ j from h)
    rw [Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.2 h),
      smoothTransition.one_of_one_le (by linarith)]
    simp

end PlaneMotion

namespace StrandSystem.Track

open PlaneMotion (widen doubleShift)

variable {n : ℕ}

/-- Where the strands of a permutation with one strand doubled go. -/
def doubledPerm (σ : Equiv.Perm (Fin n)) (q : Fin n) : Equiv.Perm (Fin (n + 1)) :=
  ((finSuccEquiv' q.succ).trans σ.optionCongr).trans (finSuccEquiv' (σ q).succ).symm

lemma doubledPerm_succ (σ : Equiv.Perm (Fin n)) (q : Fin n) :
    doubledPerm σ q q.succ = (σ q).succ := by
  simp [doubledPerm]

lemma doubledPerm_succAbove (σ : Equiv.Perm (Fin n)) (q j : Fin n) :
    doubledPerm σ q (q.succ.succAbove j) = (σ q).succ.succAbove (σ j) := by
  simp [doubledPerm]

lemma predAbove_doubledPerm (σ : Equiv.Perm (Fin n)) (q : Fin n) (m : Fin (n + 1)) :
    (σ q).predAbove (doubledPerm σ q m) = σ (q.predAbove m) := by
  rcases Fin.eq_self_or_eq_succAbove q.succ m with rfl | ⟨j, rfl⟩
  · rw [doubledPerm_succ, Fin.predAbove_succ_self, Fin.predAbove_succ_self]
  · rw [doubledPerm_succAbove, PlaneMotion.predAbove_succ_succAbove,
      PlaneMotion.predAbove_succ_succAbove]

lemma doubleShift_doubledPerm (σ : Equiv.Perm (Fin n)) (q : Fin n) (m : Fin (n + 1)) :
    doubleShift (σ q) (doubledPerm σ q m) = doubleShift q m := by
  rcases Fin.eq_self_or_eq_succAbove q.succ m with rfl | ⟨j, rfl⟩
  · simp [doubledPerm_succ, doubleShift]
  · rw [doubledPerm_succAbove, PlaneMotion.doubleShift_succAbove,
      PlaneMotion.doubleShift_succAbove]

lemma doubledPerm_one (q : Fin n) : doubledPerm 1 q = 1 := by
  ext1 m
  rcases Fin.eq_self_or_eq_succAbove q.succ m with rfl | ⟨j, rfl⟩
  · simp [doubledPerm_succ]
  · simp [doubledPerm_succAbove]

lemma doubledPerm_mul (σ τ : Equiv.Perm (Fin n)) (q : Fin n) :
    doubledPerm (σ * τ) q = doubledPerm σ (τ q) * doubledPerm τ q := by
  ext1 m
  rcases Fin.eq_self_or_eq_succAbove q.succ m with rfl | ⟨j, rfl⟩ <;>
    simp [doubledPerm_succ, doubledPerm_succAbove]

/-- A spread track with the strand `q` doubled. -/
def doubled (T : Track n) (hT : T.IsSpread) (q : Fin n) : Track (n + 1) where
  perm := doubledPerm T.perm q
  len := T.len
  point m t := (widen (T.point q t).1 ((T.point (q.predAbove m) t).1 + doubleShift q m),
    (T.point (q.predAbove m) t).2)
  len_nonneg := T.len_nonneg
  contDiff m := by
    have h₁ := (T.contDiff q).fst
    have h₂ := (T.contDiff (q.predAbove m)).fst
    exact ((h₂.add contDiff_const).add (smoothTransition.contDiff.comp
      ((h₂.add contDiff_const).sub h₁))).prodMk (T.contDiff (q.predAbove m)).snd
  injective t m m' h := by
    simp only [Prod.mk.injEq] at h
    have hx := (PlaneMotion.strictMono_widen _).injective h.1
    by_cases hm : q.predAbove m = q.predAbove m'
    · rw [hm] at hx
      exact PlaneMotion.eq_of_predAbove_eq hm (by linarith)
    refine absurd h.2 (hT t _ _ hm ?_)
    obtain ⟨a, b⟩ := PlaneMotion.doubleShift_mem q m
    obtain ⟨a', b'⟩ := PlaneMotion.doubleShift_mem q m'
    rw [abs_lt]
    constructor <;> linarith
  before m t ht := by
    simp only [T.before _ t ht, base]
    rw [PlaneMotion.widen_slot]
  after m t ht := by
    simp only [T.after _ t ht, base]
    rw [← doubleShift_doubledPerm T.perm q m, ← predAbove_doubledPerm T.perm q m,
      PlaneMotion.widen_slot]

/-- The track at another speed, resting at the same ends. -/
def retimed (T : Track n) (φ : ℝ → ℝ) (L : ℝ) (hφ : ContDiff ℝ ∞ φ) (hL : 0 ≤ L)
    (h₀ : ∀ t ≤ 0, φ t ≤ 0) (h₁ : ∀ t, L ≤ t → T.len ≤ φ t) : Track n where
  perm := T.perm
  len := L
  point p t := T.point p (φ t)
  len_nonneg := hL
  contDiff p := (T.contDiff p).comp hφ
  injective _ := T.injective _
  before p t ht := T.before p _ (h₀ t ht)
  after p t ht := T.after p _ (h₁ t ht)

/-- The doubled track of tracks in a row, after the first one. -/
lemma doubled_point_appendAt_of_ge (T S : Track n) (hT : T.IsSpread) (hS : S.IsSpread) {d t : ℝ}
    (hd : T.len ≤ d) (ht : d ≤ t) (q : Fin n) (m : Fin (n + 1)) :
    ((T.appendAt S d hd).doubled (hT.appendAt hS hd) q).point m t =
      (S.doubled hS (T.perm q)).point (doubledPerm T.perm q m) (t - d) := by
  simp only [doubled, T.appendAt_point_of_ge S hd ht, predAbove_doubledPerm,
    doubleShift_doubledPerm]

end StrandSystem.Track

namespace BraidWord

open BraidGroup StrandSystem SlicedTangle
open PlaneMotion (widen doubleShift)

variable {n : ℕ}

/-- The rank that orders a doubled letter in depth: the front strand and its parallel first. -/
private def frontRank (q : Fin n) (l : Fin (n - 1) × Bool) (m : Fin (n + 1)) : ℤ :=
  if q.predAbove m = (if l.2 then right l.1 else left l.1) then (m : ℕ) - (n + 1 : ℕ) else (m : ℕ)

private lemma frontRank_injective (q : Fin n) (l : Fin (n - 1) × Bool) :
    Injective (frontRank q l) := by
  intro m m' h
  have := m.isLt
  have := m'.isLt
  unfold frontRank at h
  split_ifs at h <;> exact Fin.ext (by omega)

private lemma frontRank_lt {q : Fin n} {l : Fin (n - 1) × Bool} {a b : Fin (n + 1)}
    (ha : (q.predAbove a : ℕ) = (l.1 : ℕ) + if l.2 then 1 else 0)
    (hb : (q.predAbove b : ℕ) ≠ (l.1 : ℕ) + if l.2 then 1 else 0) :
    frontRank q l a < frontRank q l b := by
  have e : ∀ m, q.predAbove m = (if l.2 then right l.1 else left l.1) ↔
      (q.predAbove m : ℕ) = (l.1 : ℕ) + if l.2 then 1 else 0 := fun m => by
    cases l.2 <;> simp [left, right, Fin.ext_iff]
  have := a.isLt
  simp only [frontRank, e, if_pos ha, if_neg hb]
  omega

/-- A doubled letter is ordered in depth by its rank. -/
private lemma isDepthOrdered_doubled (q : Fin n) (l : Fin (n - 1) × Bool) :
    ((track [l]).doubled (isSpread_track [l]) q).IsDepthOrdered fun m => -frontRank q l m := by
  intro t m m' hne h
  simp only [Track.doubled] at h ⊢
  have hx := (PlaneMotion.strictMono_widen _).injective h
  have hjj : q.predAbove m ≠ q.predAbove m' := fun hm =>
    hne (PlaneMotion.eq_of_predAbove_eq hm (by rw [hm] at hx; linarith))
  obtain ⟨a, b⟩ := PlaneMotion.doubleShift_mem q m
  obtain ⟨a', b'⟩ := PlaneMotion.doubleShift_mem q m'
  obtain ⟨t0, t1, hp⟩ := eq_of_close_track_singleton l hjj (t := t) (by
    rw [abs_lt]; constructor <;> linarith)
  have hb := layerBump_pos t0 t1
  obtain ⟨hl, hr⟩ := track_singleton_snd l t
  push_cast
  rcases hp with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e', hl, hr] <;> cases hs : l.2 <;>
    simp only [Bool.false_eq_true, if_false, if_true]
  · have : (frontRank q l m : ℝ) < frontRank q l m' := by
      exact_mod_cast frontRank_lt (q := q) (by simp [e, hs, left]) (by simp [e', hs, right])
    nlinarith [mul_pos hb (sub_pos.2 this)]
  · have : (frontRank q l m' : ℝ) < frontRank q l m := by
      exact_mod_cast frontRank_lt (q := q) (by simp [e', hs, right]) (by simp [e, hs, left])
    nlinarith [mul_pos hb (sub_pos.2 this)]
  · have : (frontRank q l m' : ℝ) < frontRank q l m := by
      exact_mod_cast frontRank_lt (q := q) (by simp [e', hs, left]) (by simp [e, hs, right])
    nlinarith [mul_pos hb (sub_pos.2 this)]
  · have : (frontRank q l m : ℝ) < frontRank q l m' := by
      exact_mod_cast frontRank_lt (q := q) (by simp [e, hs, right]) (by simp [e', hs, left])
    nlinarith [mul_pos hb (sub_pos.2 this)]

/-- The four shapes of a doubled letter. -/
private lemma cableLetter_two_cases (h : n + 1 + 1 = n + 2) (p : Fin n) (i : Fin (n - 1))
    (s : Bool) :
    ((p : ℕ) = i ∧ cableLetter h p (i, s) =
        [(⟨i, by omega⟩, s), (⟨(i : ℕ) + 1, by omega⟩, s)]) ∨
      ((p : ℕ) = i + 1 ∧ cableLetter h p (i, s) =
        [(⟨(i : ℕ) + 1, by omega⟩, s), (⟨i, by omega⟩, s)]) ∨
      ((p : ℕ) < i ∧ cableLetter h p (i, s) = [(⟨(i : ℕ) + 1, by omega⟩, s)]) ∨
      ((i : ℕ) + 1 < p ∧ cableLetter h p (i, s) = [(⟨i, by omega⟩, s)]) := by
  have := i.isLt
  simp only [cableLetter, blockWord, List.ofFn_succ, List.ofFn_zero]
  split_ifs with h₁ h₂ h₃
  · exact .inl ⟨h₁, by simp⟩
  · exact .inr (.inl ⟨h₂, by simp⟩)
  · exact .inr (.inr (.inl ⟨h₃, by simp⟩))
  · exact .inr (.inr (.inr ⟨by omega, rfl⟩))

private lemma val_swap_apply {m : ℕ} (a b x : Fin m) :
    ((Equiv.swap a b x : Fin m) : ℕ) =
      if (x : ℕ) = a then (b : ℕ) else if (x : ℕ) = b then (a : ℕ) else x := by
  rw [Equiv.swap_apply_def]
  simp only [Fin.ext_iff]
  split_ifs <;> rfl

private lemma val_swap (i : Fin (n - 1)) (p : Fin n) :
    ((Equiv.swap (left i) (right i) p : Fin n) : ℕ) =
      if (p : ℕ) = i then (i : ℕ) + 1 else if (p : ℕ) = i + 1 then (i : ℕ) else p :=
  val_swap_apply _ _ p

private lemma val_succAbove (q j : Fin n) :
    (q.succ.succAbove j : ℕ) = if (j : ℕ) ≤ q then (j : ℕ) else j + 1 := by
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.2 h)]; rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.2 (not_le.1 h))]; rfl

private lemma val_predAbove (q : Fin n) (m : Fin (n + 1)) :
    (q.predAbove m : ℕ) = if (q : ℕ) < m then (m : ℕ) - 1 else m := by
  split_ifs with h
  · rw [Fin.predAbove_of_castSucc_lt _ _ h]; rfl
  · rw [Fin.predAbove_of_le_castSucc _ _ (not_lt.1 h)]; rfl

private lemma perm_track_letter {m : ℕ} (i : Fin (m - 1)) (s : Bool) :
    (track [(i, s)]).perm = Equiv.swap (left i) (right i) := by
  show (toPerm (ofWord [(i, s)]))⁻¹ = _
  rw [toPerm_ofWord_letter, Equiv.swap_inv]

/-- The front strand and its parallel, by their places. -/
private lemma frontRank_lt' {q : Fin n} {l : Fin (n - 1) × Bool} {a b : Fin (n + 1)}
    (ha : (a : ℕ) ≤ q ∧ (a : ℕ) = (l.1 : ℕ) + (if l.2 then 1 else 0) ∨
      (q : ℕ) < a ∧ (a : ℕ) = (l.1 : ℕ) + (if l.2 then 1 else 0) + 1)
    (hb : ¬((b : ℕ) ≤ q ∧ (b : ℕ) = (l.1 : ℕ) + (if l.2 then 1 else 0) ∨
      (q : ℕ) < b ∧ (b : ℕ) = (l.1 : ℕ) + (if l.2 then 1 else 0) + 1)) :
    frontRank q l a < frontRank q l b := by
  obtain ⟨i, s⟩ := l
  cases s <;> simp only [Bool.false_eq_true, if_false, if_true] at ha hb <;>
    refine frontRank_lt ?_ ?_ <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
    rw [val_predAbove] <;> split_ifs <;> omega

/-- The two letters of a doubled crossing move the strands one after the other. -/
private lemma perm_track_pair {m : ℕ} (a b : Fin (m - 1)) (s : Bool) :
    (track [(a, s), (b, s)]).perm =
      Equiv.swap (left b) (right b) * Equiv.swap (left a) (right a) := by
  rw [show [(a, s), (b, s)] = [(a, s)] ++ [(b, s)] from rfl, track_append_perm, perm_track_letter,
    perm_track_letter]

/-- The strand at the top of a letter. -/
private lemma top_cases {i : Fin (n - 1)} {p q : Fin n}
    (h : Equiv.swap (left i) (right i) q = p) :
    (p : ℕ) = i ∧ (q : ℕ) = i + 1 ∨ (p : ℕ) = i + 1 ∧ (q : ℕ) = i ∨
      (p : ℕ) ≠ i ∧ (p : ℕ) ≠ i + 1 ∧ (q : ℕ) = p := by
  have hv := val_swap i q
  rw [h] at hv
  split_ifs at hv <;> omega

/-- The permutation of a cable letter. -/
private lemma cableLetter_two_perm (h : n + 1 + 1 = n + 2) (p q : Fin n)
    (l : Fin (n - 1) × Bool) (hpq : (track [l]).perm q = p) :
    (track (cableLetter h p l)).perm = Track.doubledPerm (track [l]).perm q := by
  obtain ⟨i, s⟩ := l
  rw [perm_track_letter] at hpq ⊢
  have hq := top_cases hpq
  refine Equiv.ext fun m => Fin.ext ?_
  rcases Fin.eq_self_or_eq_succAbove q.succ m with rfl | ⟨j, rfl⟩
  · rw [Track.doubledPerm_succ, hpq]
    rcases cableLetter_two_cases h p i s with ⟨hp, e⟩ | ⟨hp, e⟩ | ⟨hp, e⟩ | ⟨hp, e⟩ <;>
      rw [e] <;>
      simp only [perm_track_pair, perm_track_letter, Equiv.Perm.mul_apply, val_swap,
        Fin.val_succ] <;>
      split_ifs <;> omega
  · rw [Track.doubledPerm_succAbove, hpq]
    rcases cableLetter_two_cases h p i s with ⟨hp, e⟩ | ⟨hp, e⟩ | ⟨hp, e⟩ | ⟨hp, e⟩ <;>
      rw [e] <;>
      simp only [perm_track_pair, perm_track_letter, Equiv.Perm.mul_apply, val_swap,
        val_succAbove] <;>
      split_ifs <;> omega

/-- A cable letter has the order in depth of the doubled letter. -/
private lemma cableLetter_two_frontOrdered (h : n + 1 + 1 = n + 2) (p q : Fin n)
    (l : Fin (n - 1) × Bool) (hpq : (track [l]).perm q = p) :
    FrontOrdered (cableLetter h p l) (frontRank q l) ∧ 1 ≤ (cableLetter h p l).length := by
  obtain ⟨i, s⟩ := l
  rw [perm_track_letter] at hpq
  have hq := top_cases hpq
  rcases cableLetter_two_cases h p i s with ⟨hp, e⟩ | ⟨hp, e⟩ | ⟨hp, e⟩ | ⟨hp, e⟩ <;>
    rw [e] <;> refine ⟨?_, by simp⟩ <;>
    cases s <;>
    simp only [FrontOrdered, Function.comp_apply, Bool.false_eq_true, if_false, if_true,
      and_true] <;>
    repeat' constructor
  all_goals
    refine frontRank_lt' ?_ ?_ <;>
      simp only [left, right, Bool.false_eq_true, if_false, if_true] <;>
      (try simp only [val_swap_apply, and_true]) <;>
      (try split_ifs) <;> omega

/-- **A word with one strand doubled.** Up to a change of the time, the track of the cable word
moves to the doubled track of the word, staying a track. -/
theorem exists_family_doubled (h : n + 1 + 1 = n + 2) (p : Fin n) : ∀ (w : BraidWord n) (q : Fin n),
    (track w).perm q = p →
      (track (cableWord h p w)).perm = Track.doubledPerm (track w).perm q ∧
      ∃ (φ : ℝ → ℝ) (H : ℝ → Fin (n + 1) → ℝ → ℝ × ℝ), ContDiff ℝ ∞ φ ∧ (∀ t, 0 ≤ φ t) ∧
        (∀ t ≤ 0, φ t = 0) ∧ (∀ t, ((cableWord h p w).length : ℝ) ≤ t → φ t = w.length) ∧
        (∀ m, ContDiff ℝ ∞ fun x : ℝ × ℝ => H x.1 m x.2) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ m t, t ≤ 0 → H s m t = base m) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ m t, ((cableWord h p w).length : ℝ) ≤ t →
          H s m t = base ((track (cableWord h p w)).perm m)) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ t, Injective fun m => H s m t) ∧
        (∀ m t, H 0 m t = (track (cableWord h p w)).point m t) ∧
        ∀ m t, H 1 m t = ((track w).doubled (isSpread_track w) q).point m (φ t) := by
  intro w
  induction w with
  | nil =>
    intro q hq
    have hq' : (track ([] : BraidWord n)).perm = 1 := by simp [track, BraidGroup.ofWord]
    have hp' : (track ([] : BraidWord (n + 1))).perm = 1 := by simp [track, BraidGroup.ofWord]
    refine ⟨by rw [cableWord, hq', hp', Track.doubledPerm_one], fun _ => 0, fun _ m _ => base m,
      contDiff_const, fun _ => le_rfl, fun _ _ => rfl, fun _ _ => by simp,
      fun _ => contDiff_const, fun _ _ _ _ _ => rfl, fun _ _ m _ _ => by simp [cableWord, hp'],
      fun _ _ _ => base_injective, fun m t => ?_, fun m _ => ?_⟩
    · rw [cableWord]
      rcases le_total t 0 with ht | ht
      · exact ((track _).before m t ht).symm
      · rw [(track _).after m t (by simpa [track] using ht), hp']; rfl
    · exact (((track ([] : BraidWord n)).doubled _ q).before m 0 le_rfl).symm
  | cons l w ih =>
    intro q hq
    have hlw : (track (l :: w)).perm = (track w).perm * (track [l]).perm :=
      track_append_perm [l] w
    set q' := (track [l]).perm q with hq'
    have hq₂ : (track w).perm q' = p := by rw [← hq, hlw, Equiv.Perm.mul_apply]
    have hp' : toPerm (ofWord w) p = q' := by
      rw [← hq₂]; simp [track]
    obtain ⟨hperm, φ, H, hφ, hφ₀, hφb, hφa, hH, hHb, hHa, hHi, hH₀, hH₁⟩ := ih q' hq₂
    set c := cableLetter h q' l with hc
    set W := cableWord h p w with hW
    have hcw : cableWord h p (l :: w) = c ++ W := by rw [cableWord, hp']
    have hcperm := cableLetter_two_perm h q' q l hq'.symm
    obtain ⟨hford, hlen⟩ := cableLetter_two_frontOrdered h q' q l hq'.symm
    set a : ℝ := (c.length : ℝ) with hadef
    have ha₁ : (1 : ℝ) ≤ a := by rw [hadef]; exact_mod_cast hlen
    have ha₀ : 0 < a := one_pos.trans_le ha₁
    set D := (track [l]).doubled (isSpread_track [l]) q with hD
    set U := D.retimed (fun t => smoothTransition (t / a)) a
      (smoothTransition.contDiff.comp (contDiff_id.div_const a)) ha₀.le
      (fun t ht => (smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg ht ha₀.le)).le)
      (fun t ht => by
        rw [smoothTransition.one_of_one_le ((one_le_div ha₀).2 ht)]
        simp [hD, Track.doubled, track]) with hU
    obtain ⟨G, hG, hGb, hGa, hGi, hG₀, hG₁⟩ := Track.exists_family_of_isDepthOrdered
      (T := track c) (U := U) (r := fun m => -frontRank q l m)
      (neg_injective.comp (frontRank_injective q l)) (isDepthOrdered_track hford)
      (fun t => isDepthOrdered_doubled q l _) hcperm.symm ha₀ le_rfl le_rfl
    have hwhole : (track (cableWord h p (l :: w))).perm = (track W).perm * (track c).perm := by
      rw [hcw, track_append_perm]
    refine ⟨by rw [hwhole, hperm, hcperm, hlw, Track.doubledPerm_mul],
      fun t => smoothTransition (t / a) + φ (t - a),
      fun s m t => G s m t + (H s ((track c).perm m) (t - a) - base ((track c).perm m)),
      (smoothTransition.contDiff.comp (contDiff_id.div_const a)).add
        (hφ.comp (contDiff_id.sub contDiff_const)),
      fun t => add_nonneg (smoothTransition.nonneg _) (hφ₀ _), fun t ht => ?_, fun t ht => ?_,
      fun m => (hG m).add (((hH _).comp
        (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))).sub contDiff_const),
      fun s hs m t ht => ?_, fun s hs m t ht => ?_, fun s hs t m m' e => ?_, fun m t => ?_,
      fun m t => ?_⟩
    · simp only
      rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht ha₀.le),
        hφb _ (by linarith)]
      norm_num
    · rw [hcw, List.length_append, Nat.cast_add] at ht
      simp only
      rw [smoothTransition.one_of_one_le ((one_le_div ha₀).2 (by
        linarith [(Nat.cast_nonneg W.length : (0 : ℝ) ≤ _)])), hφa _ (by linarith)]
      simp [add_comm]
    · simp only [hGb s hs m t ht, hHb s hs _ _ (show t - a ≤ 0 by linarith)]
      abel
    · rw [hcw, List.length_append, Nat.cast_add] at ht
      simp only [hGa s hs m t (by linarith [(Nat.cast_nonneg W.length : (0 : ℝ) ≤ _)]),
        hHa s hs _ (t - a) (by linarith), hwhole, Equiv.Perm.mul_apply]
      abel
    · simp only at e
      rcases le_or_gt t a with ht | ht
      · simp only [hHb s hs _ _ (sub_nonpos.2 ht), sub_self, add_zero] at e
        exact hGi s hs t e
      · simp only [hGa s hs _ t ht.le, add_sub_cancel] at e
        exact (track c).perm.injective (hHi s hs _ e)
    · simp only [hG₀, hH₀, hcw, track_append_point]
      rfl
    · have hpt : ∀ m t', ((track (l :: w)).doubled (isSpread_track _) q).point m t' =
          (((track [l]).appendAt (track w) 1 (by simp [track])).doubled
            ((isSpread_track [l]).appendAt (isSpread_track w) _) q).point m t' := fun m t' => by
        have := track_append_point [l] w
        simp only [List.singleton_append, List.length_singleton, Nat.cast_one] at this
        simp only [Track.doubled, this]
      simp only [hG₁, hH₁, hpt]
      rcases le_or_gt t a with ht | ht
      · rw [hφb _ (sub_nonpos.2 ht), add_zero, ((track w).doubled _ q').before _ 0 le_rfl,
          sub_self, add_zero]
        simp only [Track.doubled, Track.appendAt_point_of_le _ _ _ (smoothTransition.le_one _), hU,
          Track.retimed, hD]
      · have hone := smoothTransition.one_of_one_le ((one_le_div ha₀).2 ht.le)
        rw [U.after m t ht.le, hone,
          Track.doubled_point_appendAt_of_ge _ _ (isSpread_track [l]) (isSpread_track w) _
            (by linarith [hφ₀ (t - a)]), add_sub_cancel_left, ← hcperm]
        rw [show U.perm = (track c).perm from hcperm.symm, add_sub_cancel]

end BraidWord

namespace PlaneMotion

open BraidGroup StrandSystem SlicedTangle
open BraidWord (track isSpread_track Layer)

variable {n : ℕ}

/-- The point of a layer track of a word. -/
lemma layerTracks_ofWord_slot (w : BraidWord n) (p : Fin n) (z : ℝ) :
    layerTracks (Layer.ofWord w) (slotPoint p) z =
      ⟨((track w).point p (w.length * (1 - z))).1,
        -((track w).point p (w.length * (1 - z))).2⟩ := by
  rw [layerTracks_slot, show (Layer.ofWord w).length = w.length from List.length_map _,
    Layer.x_ofWord, Layer.y_ofWord]
  simp [track]

/-- The parallel of a strand is shifted past it. -/
lemma doubleShift_lt (p : Fin n) {m m' : Fin (n + 1)} (hm : m < m')
    (e : p.predAbove m = p.predAbove m') : doubleShift p m < doubleShift p m' := by
  rcases lt_or_eq_of_le (doubleShift_mem p m).1 with h₁ | h₁
  · have : m = p.succ := by
      by_contra hne; simp [doubleShift, hne] at h₁
    subst this
    have := congrArg (fun x : Fin n => (x : ℕ)) e
    simp only [BraidWord.val_predAbove, Fin.val_succ] at this
    have := Fin.lt_def.1 hm
    simp only [Fin.val_succ] at this
    split_ifs at * <;> omega
  · rcases lt_or_eq_of_le (doubleShift_mem p m').1 with h₂ | h₂
    · simpa [← h₁] using h₂
    · exact absurd (eq_of_predAbove_eq e (h₁.symm.trans h₂)) hm.ne

/-- A word that gives tracks is pure. -/
lemma toPerm_eq_one_of_isTracks {w : BraidWord n}
    (h : IsTracks (rect n) (slots n) (layerTracks (Layer.ofWord w))) : toPerm (ofWord w) = 1 := by
  refine inv_eq_one.1 (Equiv.ext fun p => base_injective (Prod.ext ?_ (by simp [base])))
  have e := h.ends _ ⟨p, rfl⟩ 0 (by simp)
  rw [layerTracks_ofWord_slot, sub_zero, mul_one, (track w).after p (w.length : ℝ) le_rfl] at e
  simpa [slotPoint, base, track] using congrArg Complex.re e

/-- A pure word gives tracks, one unit apart. -/
lemma isTracks_layerTracks_ofWord {w : BraidWord n} (hw : toPerm (ofWord w) = 1) :
    IsTracks (rect n) (slots n) (layerTracks (Layer.ofWord w)) ∧
      IsApart n (layerTracks (Layer.ofWord w)) 1 := by
  refine ⟨isTracks_layerTracks (by rw [Layer.bottom_ofWord, hw]; simp) (Layer.isSigned_ofWord w),
    fun a b hab z hz e => ?_⟩
  simp only [layerTracks_ofWord_slot, neg_inj] at hz e
  exact isSpread_track w _ a b hab hz e

/-- A squeeze of the line that fixes a middle interval. -/
private lemma exists_squeeze (c r : ℝ) (hr : 0 ≤ r) : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ StrictMono g ∧
    (∀ x, |x - c| ≤ r → g x = x) ∧ ∀ x, |g x - c| ≤ r + 3 / 8 := by
  obtain ⟨f, hf, hmono, hid, hbd⟩ := exists_line_into (show (0 : ℝ) ≤ 8 * r by positivity)
  have hid' : ∀ x, |x - c| ≤ r → f (8 * (x - c)) = 8 * (x - c) := fun x hx => hid _ (by
    rw [abs_mul]; norm_num; linarith)
  refine ⟨fun x => c + f (8 * (x - c)) / 8, contDiff_const.add
    ((hf.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).div_const 8),
    fun x y hxy => ?_, fun x hx => by simp only [hid' x hx]; ring, fun x => ?_⟩
  · have := hmono (show 8 * (x - c) < 8 * (y - c) by linarith)
    simp only
    linarith
  · have := hbd (8 * (x - c))
    simp only
    rw [add_sub_cancel_left, abs_div, abs_of_pos (show (0 : ℝ) < 8 by norm_num),
      div_le_iff₀ (by norm_num)]
    linarith

/-- **Doubling a strand.** The tracks of a pure word with a strand doubled are the parallels of
those of the word. -/
theorem homotopic_cableWord {g : BraidWord n} (h : n + 1 + 1 = n + 2) (p : Fin n)
    (hg : toPerm (ofWord g) = 1) {o : Fin (n + 1) → ℝ} {F : ℝ → ℝ}
    (hF : IsParallel p.predAbove 1 o F) :
    Homotopic (rect (n + 1)) (slots (n + 1)) (layerTracks (Layer.ofWord (cableWord h p g)))
      (parallelTracks p.predAbove o F (layerTracks (Layer.ofWord g))) := by
  have hπ : Monotone p.predAbove := Fin.predAbove_right_monotone p
  obtain ⟨hlt, hap⟩ := isTracks_layerTracks_ofWord hg
  set o₀ : Fin (n + 1) → ℝ := doubleShift p
  have ho₀ : ∀ m, o₀ m ∈ Ico (0 : ℝ) 1 := fun m =>
    ⟨(doubleShift_mem p m).1, (doubleShift_mem p m).2.trans_lt (by norm_num)⟩
  have hlt₀ : ∀ m m', m < m' → p.predAbove m = p.predAbove m' → o₀ m < o₀ m' :=
    fun _ _ hm e => doubleShift_lt p hm e
  have hF₀ := exists_isParallel hπ le_rfl one_pos ho₀ hlt₀
  refine Homotopic.trans ?_ (homotopic_parallelTracks hπ le_rfl one_pos hlt hap hF₀ hF)
  set F₀ := renumber (fun m => (p.predAbove m : ℝ) + 1 + o₀ m) ((n : ℝ) + 1 + 1)
  rcases eq_or_ne g [] with rfl | hne
  · have hb : Layer.bottom (Layer.ofWord (cableWord h p ([] : BraidWord n))) = 1 := by
      rw [cableWord, Layer.bottom_ofWord]
      simp [BraidGroup.ofWord]
    refine .of_eq (isTracks_layerTracks hb
      (Layer.isSigned_ofWord _)) ?_
    rintro _ ⟨m, rfl⟩
    funext z
    rw [parallelTracks, movedTracks_slot, layerTracks_ofWord_slot, layerTracks_ofWord_slot]
    simp only [cableWord, List.length_nil, Nat.cast_zero, zero_mul,
      (track _).before _ 0 le_rfl, base, hF₀.apply]
  have hq : (track g).perm p = p := by simp [track, hg]
  obtain ⟨hperm, φ, H, hφ, hφ₀, hφb, hφa, hH, hHb, hHa, hHi, hH₀, hH₁⟩ :=
    BraidWord.exists_family_doubled h p g p hq
  have hcperm : (track (cableWord h p g)).perm = 1 := by
    rw [hperm, show (track g).perm = 1 by simp [track, hg], Track.doubledPerm_one]
  set E : ℝ := ((cableWord h p g).length : ℝ)
  have hE : 0 ≤ E := Nat.cast_nonneg _
  have hL : (0 : ℝ) < g.length := by exact_mod_cast List.length_pos_iff.2 hne
  obtain ⟨gx, hgx, hgxm, hgxid, hgxb⟩ :=
    exists_squeeze (((n : ℝ) + 2) / 2) ((n : ℝ) / 2 + 1 / 2) (by positivity)
  obtain ⟨gy, hgy, hgym, hgyid, hgyb⟩ := exists_squeeze 0 (1 / 2) (by norm_num)
  have hgxid' : ∀ x ∈ Icc (1 / 2 : ℝ) (n + 3 / 2), gx x = x := fun x hx =>
    hgxid x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hgxmem : ∀ x, gx x ∈ Icc (0 : ℝ) (n + 2) := fun x => by
    obtain ⟨a, b⟩ := abs_le.1 (hgxb x)
    constructor <;> linarith
  have hgy0 : gy 0 = 0 := hgyid 0 (by norm_num)
  have hslot : ∀ m : Fin (n + 1), gx ((m : ℝ) + 1) = (m : ℝ) + 1 := fun m => hgxid' _ (by
    have : (m : ℝ) + 1 ≤ n + 1 := by exact_mod_cast m.isLt
    constructor <;> linarith [(Nat.cast_nonneg (m : ℕ) : (0 : ℝ) ≤ _)])
  -- the family of the word with a doubled strand, squeezed into the rectangle
  set Γ : ℝ → ℂ → ℝ → ℂ := fun s => Function.extend (fun m : Fin (n + 1) => slotPoint m)
    (fun m z => (⟨gx (H s m (E * (1 - z))).1, -gy (H s m (E * (1 - z))).2⟩ : ℂ))
    fun q _ => q with hΓ
  have hinj : Injective fun m : Fin (n + 1) => slotPoint m :=
    slotPoint_injective.comp Fin.val_injective
  have hΓs : ∀ s (m : Fin (n + 1)), Γ s (slotPoint m) = fun z =>
      ⟨gx (H s m (E * (1 - z))).1, -gy (H s m (E * (1 - z))).2⟩ := fun s m =>
    hinj.extend_apply _ _ m
  have hrec : ContDiff ℝ ∞ fun x : ℝ × ℝ => (x.1, E * (1 - x.2)) :=
    contDiff_fst.prodMk (contDiff_const.mul (contDiff_const.sub contDiff_snd))
  have hstep : Homotopic (rect (n + 1)) (slots (n + 1)) (Γ 0) (Γ 1) := by
    refine .single (IsHomotopyStep.of_family ?_ (fun s hs => ⟨?_, ?_, ?_, ?_⟩) (fun _ _ => rfl)
      fun _ _ => rfl)
    · rintro _ ⟨m, rfl⟩
      simp only [hΓs]
      exact Complex.equivRealProdCLM.symm.contDiff.comp
        ((hgx.comp ((hH m).comp hrec).fst).prodMk (hgy.comp ((hH m).comp hrec).snd).neg)
    · rintro _ ⟨m, rfl⟩
      rw [hΓs]
      have := ((hH m).comp hrec).comp (contDiff_const.prodMk contDiff_id :
        ContDiff ℝ ∞ fun z : ℝ => (s, z))
      exact Complex.equivRealProdCLM.symm.contDiff.comp
        ((hgx.comp this.fst).prodMk (hgy.comp this.snd).neg)
    · rintro _ ⟨m, rfl⟩ z hz
      have : H s m (E * (1 - z)) = base m := by
        rcases not_and_or.1 hz with hz | hz <;> rw [not_lt] at hz
        · rw [hHa s hs m _ (le_mul_of_one_le_right hE (by linarith)), hcperm]; rfl
        · exact hHb s hs m _ (mul_nonpos_of_nonneg_of_nonpos hE (by linarith))
      simp only [hΓs, this, base, hslot, hgy0, neg_zero]
      rfl
    · rintro _ ⟨m, rfl⟩ z
      rw [hΓs]
      obtain ⟨a, b⟩ := abs_le.1 (hgyb (H s m (E * (1 - z))).2)
      have hx := hgxmem (H s m (E * (1 - z))).1
      exact ⟨⟨hx.1, by push_cast; linarith [hx.2]⟩, by
        constructor <;> simp only [] <;> linarith⟩
    · rintro _ ⟨m, rfl⟩ _ ⟨m', rfl⟩ z e
      simp only [hΓs, Complex.mk.injEq, neg_inj] at e
      rw [hHi s hs _ (Prod.ext (hgxm.injective e.1) (hgym.injective e.2))]
  have h0 : ∀ q ∈ slots (n + 1), Γ 0 q = layerTracks (Layer.ofWord (cableWord h p g)) q := by
    rintro _ ⟨m, rfl⟩
    funext z
    obtain ⟨⟨a, b⟩, c⟩ := Layer.bounds (Layer.ofWord (cableWord h p g))
      (fun l hl => (Layer.isSigned_ofWord _ l hl).le) m (E * (1 - z))
    rw [Layer.x_ofWord] at a b
    rw [Layer.y_ofWord, abs_le] at c
    rw [hΓs, layerTracks_ofWord_slot]
    simp only [hH₀, track]
    rw [hgxid' _ ⟨by linarith, by push_cast at b; linarith⟩,
      hgyid _ (abs_le.2 ⟨by linarith, by linarith⟩)]
  -- the moving double
  set ψ : ℝ → ℝ := fun z => 1 - φ (E * (1 - z)) / g.length with hψ
  have hψs : ContDiff ℝ ∞ ψ := contDiff_const.sub
    ((hφ.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))).div_const _)
  set γ := PlaneMotion.retime ψ (layerTracks (Layer.ofWord g)) with hγdef
  have hψ₀ : ∀ z ≤ 0, ψ z ≤ 0 := fun z hz => by
    have : E ≤ E * (1 - z) := le_mul_of_one_le_right hE (by linarith)
    simp [hψ, hφa _ this, hL.ne']
  have hψ₁ : ∀ z, 1 ≤ z → 1 ≤ ψ z := fun z hz => by
    have : E * (1 - z) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hE (by linarith)
    simp [hψ, hφb _ this]
  have hγ : IsTracks (rect n) (slots n) γ := hlt.retime hψs fun z hz hmem => by
    rcases not_and_or.1 hz with hz | hz <;> rw [not_lt] at hz
    · linarith [hψ₀ z hz, hmem.1]
    · linarith [hψ₁ z hz, hmem.2]
  have hγap : IsApart n γ 1 := fun a b hab z hz => hap a b hab (ψ z) hz
  set c : ℝ → ℝ := fun z => (γ (slotPoint p) z).re with hcdef
  have hc : ContDiff ℝ ∞ c := Complex.reCLM.contDiff.comp (hγ.contDiff _ ⟨p, rfl⟩)
  have hwide : Homotopic (rect (n + 1)) (slots (n + 1))
      (movedTracks p.predAbove (fun m z x => gx (widen (c z) (x + o₀ m))) γ)
      (parallelTracks p.predAbove o₀ F₀ γ) := by
    have := homotopic_movedTracks hγ hγap (π := p.predAbove)
      (Φ := fun s m z x => (1 - s) * gx (widen (c z) (x + o₀ m)) + s * F₀ (x + o₀ m))
      (fun m => ((contDiff_const.sub contDiff_fst).mul (hgx.comp
        (((contDiff_snd.comp contDiff_snd).add contDiff_const).add (smoothTransition.contDiff.comp
          (((contDiff_snd.comp contDiff_snd).add contDiff_const).sub
            (hc.comp (contDiff_fst.comp contDiff_snd))))))).add
        (contDiff_fst.mul (hF₀.contDiff.comp
          ((contDiff_snd.comp contDiff_snd).add contDiff_const))))
      fun s hs => isMovement_coordinates ho₀ hlt₀
        (G := fun z u => (1 - s) * gx (widen (c z) u) + s * F₀ u)
        (fun z u hu v hv huv => by
          rcases hs.1.eq_or_lt with rfl | hs0
          · simpa using hgxm (strictMono_widen (c z) huv)
          · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left
              (hgxm.monotone ((strictMono_widen (c z)).monotone huv.le)) (sub_nonneg.2 hs.2))
              (mul_lt_mul_of_pos_left (hF₀.strictMonoOn hu hv huv) hs0))
        (fun z u hu => convex_Icc _ _ (by
            obtain ⟨a, b⟩ := hgxmem (widen (c z) u)
            exact ⟨a, by push_cast; linarith⟩) (hF₀.mapsTo hu) (sub_nonneg.2 hs.2) hs.1 (by ring))
        fun m z hz => by
          have : c z = (p : ℝ) + 1 := by
            show (γ (slotPoint p) z).re = _
            rw [hγ.ends _ ⟨p, rfl⟩ z hz]
            rfl
          simp only [this, o₀, widen_slot, hslot]
          rw [show doubleShift p m = o₀ m from rfl, hF₀.apply]
          ring
    simpa [parallelTracks] using this
  have h1 : ∀ q ∈ slots (n + 1),
      Γ 1 q = movedTracks p.predAbove (fun m z x => gx (widen (c z) (x + o₀ m))) γ q := by
    rintro _ ⟨m, rfl⟩
    funext z
    have hy : |(((track g).point (p.predAbove m) (φ (E * (1 - z)))).2)| ≤ 1 / 2 := by
      obtain ⟨-, c'⟩ := Layer.bounds (Layer.ofWord g)
        (fun l hl => (Layer.isSigned_ofWord _ l hl).le) (p.predAbove m) (φ (E * (1 - z)))
      rw [Layer.y_ofWord] at c'
      simpa [track] using c'
    rw [hΓs, movedTracks_slot]
    simp only [hH₁, Track.doubled, hcdef, hγdef, PlaneMotion.retime, layerTracks_ofWord_slot, hψ,
      sub_sub_cancel, mul_div_cancel₀ _ hL.ne']
    rw [hgyid _ (by simpa using hy)]
  have hretime : Homotopic (rect (n + 1)) (slots (n + 1)) (parallelTracks p.predAbove o₀ F₀ γ)
      (parallelTracks p.predAbove o₀ F₀ (layerTracks (Layer.ofWord g))) := by
    refine ((Homotopic.of_eq (hF₀.isTracks hγ hγap) ?_).trans
      ((hF₀.isTracks hlt hap).homotopic_retime_id hψs hψ₀ hψ₁))
    rintro _ ⟨m, rfl⟩
    funext z
    simp only [PlaneMotion.retime, parallelTracks, movedTracks_slot, hγdef]
  exact ((((Homotopic.of_eq hstep.left h0).symm).trans hstep).trans
    ((Homotopic.of_eq hstep.right h1).trans hwide)).trans hretime

end PlaneMotion

end Canon
