import Canon.Other.Proofs.Lemmas.Braid.Word.InclusionPure
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Words
import Canon.Other.Proofs.Lemmas.Braid.TorusBraid

/-!
# Turning the first strands of a closed braid

The first `m` standard points turned about their middle give a track. The turn through `π` is
ordered in depth as the word of the half twist, so for `m = 1, 3, 5` a closed word followed by a
whole turn is the closed link of the word followed by the full twist on the first `m` strands.

## Main definitions

* `Canon.StrandSystem.turned`: the standard points after a turn of the first `m` of them.
* `Canon.StrandSystem.Track.turning`: the track of such turns.

## Main results

* `Canon.BraidWord.exists_isIsotopic_close_turning`: closing a word followed by a whole turn.
-/

noncomputable section

open Set Function Real
open scoped ContDiff

namespace Canon

namespace StrandSystem

variable {n m : ℕ}

/-- The standard positions, those of the first `m` points turned about their middle by an
angle. -/
def turned (m : ℕ) (φ : ℝ) (q : Fin n) : ℝ × ℝ :=
  if (q : ℕ) < m then
    (((m : ℝ) + 1) / 2 + cos φ * ((q : ℝ) + 1 - ((m : ℝ) + 1) / 2),
      sin φ * ((q : ℝ) + 1 - ((m : ℝ) + 1) / 2))
  else base q

lemma turned_zero (m : ℕ) (q : Fin n) : turned m 0 q = base q := by
  simp [turned, base]

lemma turned_two_pi_mul_int (m : ℕ) (k : ℤ) (q : Fin n) : turned m (2 * π * k) q = base q := by
  have hc : cos (2 * π * k) = 1 := by rw [mul_comm]; exact cos_int_mul_two_pi k
  have hs : sin (2 * π * k) = 0 := by
    rw [show 2 * π * (k : ℝ) = ((2 * k : ℤ) : ℝ) * π by push_cast; ring, sin_int_mul_pi]
  simp [turned, base, hc, hs]

lemma contDiff_turned {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (q : Fin n) : ContDiff ℝ ∞ fun x => turned m (φ x) q := by
  unfold turned
  split_ifs
  · fun_prop
  · exact contDiff_const

/-- A turned point among the first `m` lies within radius `(m - 1) / 2` of their middle. -/
lemma fst_turned_le (φ : ℝ) {q : Fin n} (hq : (q : ℕ) < m) : (turned m φ q).1 ≤ m := by
  have h1 : (q : ℝ) + 1 ≤ m := by exact_mod_cast hq
  have h2 : |(q : ℝ) + 1 - ((m : ℝ) + 1) / 2| ≤ ((m : ℝ) - 1) / 2 :=
    abs_le.2 ⟨by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)], by linarith⟩
  have h3 : cos φ * ((q : ℝ) + 1 - ((m : ℝ) + 1) / 2) ≤ ((m : ℝ) - 1) / 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one φ)).trans h2
  rw [turned, if_pos hq]
  linarith

lemma turned_injective (φ : ℝ) : Injective (turned (n := n) m φ) := by
  intro p q h
  by_cases hp : (p : ℕ) < m <;> by_cases hq : (q : ℕ) < m
  · simp only [turned, hp, hq, if_true, Prod.mk.injEq] at h
    have e : ((p : ℝ) + 1 - ((m : ℝ) + 1) / 2) - ((q : ℝ) + 1 - ((m : ℝ) + 1) / 2) = 0 := by
      linear_combination cos φ * h.1 + sin φ * h.2 -
        (((p : ℝ) + 1 - ((m : ℝ) + 1) / 2) - ((q : ℝ) + 1 - ((m : ℝ) + 1) / 2)) *
          sin_sq_add_cos_sq φ
    exact Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))
  · have := fst_turned_le (m := m) φ hp
    rw [h, turned, if_neg hq] at this
    exact absurd (show (q : ℕ) < m by
      have : (q : ℝ) < m := by simp [base] at this; linarith
      exact_mod_cast this) hq
  · have := fst_turned_le (m := m) φ hq
    rw [← h, turned, if_neg hp] at this
    exact absurd (show (p : ℕ) < m by
      have : (p : ℝ) < m := by simp [base] at this; linarith
      exact_mod_cast this) hp
  · simpa [turned, hp, hq, base, Fin.val_inj] using h

namespace Track

/-- The track of turns through the angles `φ`, which takes no longer than `E`. -/
def turning (m : ℕ) (σ : Equiv.Perm (Fin n)) {E : ℝ} (hE : 0 ≤ E) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (h₀ : ∀ t ≤ 0, φ t = 0)
    (h₁ : ∀ t, E ≤ t → ∀ q, turned m (φ t) q = base (σ q)) : Track n where
  perm := σ
  len := E
  point q t := turned m (φ t) q
  len_nonneg := hE
  contDiff q := contDiff_turned hφ q
  injective t := turned_injective (φ t)
  before q t ht := by rw [h₀ t ht, turned_zero]
  after q t ht := h₁ t ht q

/-- Tracks with the same motion have isotopic closures. -/
theorem isIsotopic_close_congr {T U : Track n} (hperm : T.perm = U.perm)
    (hpt : ∀ p t, T.point p t = U.point p t) {M : ℝ} (hT : T.len ≤ M) (hU : U.len ≤ M)
    (hM : 0 < M) : (T.close M hT hM).toLink.IsIsotopic (U.close M hU hM).toLink := by
  rw [close_congr hperm hpt hT hU hM]
  exact Link.isIsotopic_refl _

/-- In a row of three tracks the time given to the middle one does not matter. -/
theorem isIsotopic_close_stretch (T U S : Track n) {a e e' M : ℝ} (hTa : T.len ≤ a)
    (hUe : U.len ≤ e) (hUe' : U.len ≤ e') (hM : a + e + S.len ≤ M) (hM' : a + e' + S.len ≤ M)
    (hM₀ : 0 < M) :
    (((T.appendAt U a hTa).appendAt S (a + e)
        (add_le_add le_rfl hUe)).close M hM hM₀).toLink.IsIsotopic
      (((T.appendAt U a hTa).appendAt S (a + e')
          (add_le_add le_rfl hUe')).close M hM' hM₀).toLink :=
  isIsotopic_close_replace T S hTa hUe hUe' hM hM₀ hM' hM₀ rfl (fun _ => U.point)
    (fun p => (U.contDiff p).comp contDiff_snd) (fun _ _ => U.before)
    (fun u hu p t ht => U.after p t (by nlinarith [hu.1, hu.2]))
    (fun _ _ => U.injective) (fun _ _ => rfl) (fun _ _ => rfl)

/-- In a row of three tracks the middle one may be exchanged for one with the same permutation and
the same order in depth. -/
theorem isIsotopic_close_exchange (T S : Track n) {U U' : Track n} {r : Fin n → ℤ}
    (hr : Injective r) (hU : U.IsDepthOrdered r) (hU' : U'.IsDepthOrdered r)
    (hperm : U'.perm = U.perm) {a e e' M : ℝ} (hTa : T.len ≤ a) (hUe : U.len ≤ e)
    (hUe' : U'.len ≤ e') (hM : a + e + S.len ≤ M) (hM' : a + e' + S.len ≤ M) (hM₀ : 0 < M) :
    (((T.appendAt U a hTa).appendAt S (a + e)
        (add_le_add le_rfl hUe)).close M hM hM₀).toLink.IsIsotopic
      (((T.appendAt U' a hTa).appendAt S (a + e')
          (add_le_add le_rfl hUe')).close M hM' hM₀).toLink := by
  set E := max e e' + 1 with hE
  have he : e ≤ E := by have := le_max_left e e'; linarith
  have he' : e' ≤ E := by have := le_max_right e e'; linarith
  have hE₀ : 0 < E := by have := U.len_nonneg; linarith [le_max_left e e']
  obtain ⟨H, hH, hb, ha, hinj, h₀, h₁⟩ := exists_family_of_isDepthOrdered hr hU hU' hperm hE₀
    (hUe.trans he) (hUe'.trans he')
  set M' := max M (a + E + S.len)
  have hMM : M ≤ M' := le_max_left _ _
  have hE' : a + E + S.len ≤ M' := le_max_right _ _
  have hM₀' : 0 < M' := hM₀.trans_le hMM
  refine (Track.isIsotopic_close _ hM hM₀ (hM.trans hMM) hM₀').trans ((isIsotopic_close_stretch T U
    S hTa hUe (hUe.trans he) (hM.trans hMM) hE' hM₀').trans ?_)
  refine Link.IsIsotopic.trans ?_ ((isIsotopic_close_stretch T U' S hTa hUe' (hUe'.trans he')
    (hM'.trans hMM) hE' hM₀').symm.trans
        (Track.isIsotopic_close _ hM' hM₀ (hM'.trans hMM) hM₀').symm)
  exact isIsotopic_close_replace T S hTa (hUe.trans he)
      (hUe'.trans he') hE' hM₀' hE' hM₀' hperm H hH
    hb (fun s hs p t ht => ha s hs p t (by nlinarith [hs.1, hs.2])) hinj h₀ h₁

end Track

end StrandSystem

namespace BraidWord

open BraidGroup StrandSystem

variable {n m : ℕ}

/-- The half twist as a positive word. -/
def halfTwistWord (m : ℕ) : BraidWord m :=
  (List.ofFn fun k : Fin (m - 1) =>
    List.ofFn fun i : Fin (m - 1 - k) => ((⟨i, by omega⟩, true) : Fin (m - 1) × Bool)).flatten

/-- The word of the half twist in the sense of `b`. -/
def signedHalfTwistWord (m : ℕ) (b : Bool) : BraidWord m :=
  if b then halfTwistWord m else (halfTwistWord m).reverse.map fun l => (l.1, !l.2)

lemma ofWord_signedHalfTwistWord (m : ℕ) (b : Bool) :
    ofWord (signedHalfTwistWord m b) = cond b (halfTwist m) (halfTwist m)⁻¹ := by
  have h : ofWord (halfTwistWord m) = halfTwist m := by
    simp [halfTwistWord, halfTwist, ofWord, List.map_flatten, List.prod_flatten, Function.comp_def]
  have hinv : ∀ w : BraidWord m,
      ofWord (w.reverse.map fun l => (l.1, !l.2)) = (ofWord w)⁻¹ := by
    intro w
    induction w with
    | nil => simp
    | cons l w ih =>
      rw [List.reverse_cons, List.map_append, ofWord_append, ih, ofWord_cons, mul_inv_rev]
      rcases l with ⟨i, b⟩
      cases b <;> simp [ofWord]
  cases b
  · simpa [signedHalfTwistWord, h] using hinv (halfTwistWord m)
  · simp [signedHalfTwistWord, h]

/-- For `m = 1, 3, 5` the word of the half twist crosses in one order and reverses the points. -/
lemma signedHalfTwistWord_spec (hm : m = 1 ∨ m = 3 ∨ m = 5) (b : Bool) :
    FrontOrdered (signedHalfTwistWord m b) (fun p => if b then -(p : ℤ) else p) ∧
      toPerm (ofWord (signedHalfTwistWord m b)) = Fin.revPerm := by
  refine ⟨?_, ?_⟩
  · rcases hm with rfl | rfl | rfl <;> cases b <;>
      simp [signedHalfTwistWord, halfTwistWord, FrontOrdered, left, right] <;> decide
  · rw [ofWord_signedHalfTwistWord]
    rcases hm with rfl | rfl | rfl <;> cases b <;> simp [halfTwist] <;> decide

/-- A word on more strands. -/
private def castStrands (h : m ≤ n) (w : BraidWord m) : BraidWord n :=
  w.map fun l => (Fin.castLE (Nat.sub_le_sub_right h 1) l.1, l.2)

private lemma ofWord_castStrands (h : m ≤ n) (w : BraidWord m) :
    ofWord (castStrands h w) = inclusion h (ofWord w) := by
  induction w with
  | nil => simp [castStrands]
  | cons l w ih =>
    rcases l with ⟨i, b⟩
    cases b <;> simp [castStrands] at ih ⊢ <;> rw [ih] <;> rfl

private lemma frontOrdered_castStrands (h : m ≤ n) {w : BraidWord m} {r : Fin m → ℤ}
    (hw : FrontOrdered w r) {r' : Fin n → ℤ} (hr : ∀ p, r' (Fin.castLE h p) = r p) :
    FrontOrdered (castStrands h w) r' := by
  induction w generalizing r r' with
  | nil => trivial
  | cons l w ih =>
    obtain ⟨hl, hw⟩ := hw
    have hL : left (Fin.castLE (Nat.sub_le_sub_right h 1) l.1) = Fin.castLE h (left l.1) := rfl
    have hR : right (Fin.castLE (Nat.sub_le_sub_right h 1) l.1) = Fin.castLE h (right l.1) := rfl
    refine ⟨?_, ih hw fun p => ?_⟩
    · simpa only [hL, hR, hr] using hl
    · simp only [Function.comp_apply, hL, hR]
      rw [(Fin.castLE_injective h).swap_apply, hr]

/-- The word of a half twist on the first `m` of `n` strands. -/
private def firstHalfTwist (h : m ≤ n) (b : Bool) : BraidWord n :=
  castStrands h (signedHalfTwistWord m b)

private lemma turned_pi (h : m ≤ n) (hm : m = 1 ∨ m = 3 ∨ m = 5) (b : Bool) (φ : ℝ) (q : Fin n) :
    turned m (φ + (if b then π else -π)) q =
      turned m φ ((track (firstHalfTwist h b)).perm q) := by
  have hc : cos (φ + if b then π else -π) = -cos φ := by
    split_ifs <;> simp [cos_add_pi, ← sub_eq_add_neg, cos_sub_pi]
  have hs : sin (φ + if b then π else -π) = -sin φ := by
    split_ifs <;> simp [sin_add_pi, ← sub_eq_add_neg, sin_sub_pi]
  obtain ⟨hin, hout⟩ := toPerm_inclusion_apply h (ofWord (signedHalfTwistWord m b))
  have hperm : (track (firstHalfTwist h b)).perm =
      (toPerm (inclusion h (ofWord (signedHalfTwistWord m b))))⁻¹ := by
    simp [track, firstHalfTwist, ofWord_castStrands]
  by_cases hq : (q : ℕ) < m
  · have himg : toPerm (inclusion h (ofWord (signedHalfTwistWord m b)))
        (Fin.castLE h (⟨q, hq⟩ : Fin m).rev) = q := by
      rw [hin, (signedHalfTwistWord_spec hm b).2, Fin.revPerm_apply, Fin.rev_rev]
      rfl
    rw [hperm, show (toPerm (inclusion h (ofWord (signedHalfTwistWord m b))))⁻¹ q =
      Fin.castLE h (⟨q, hq⟩ : Fin m).rev from Equiv.Perm.inv_eq_iff_eq.2 himg.symm]
    have hv : ((Fin.castLE h (⟨q, hq⟩ : Fin m).rev : Fin n) : ℕ) = m - (q + 1) := by simp
    simp only [turned, hq, hv, if_true, hc, hs, show m - ((q : ℕ) + 1) < m by omega]
    rw [Nat.cast_sub hq]
    push_cast
    exact Prod.ext (by ring) (by ring)
  · rw [hperm, show (toPerm (inclusion h (ofWord (signedHalfTwistWord m b))))⁻¹ q = q from
      Equiv.Perm.inv_eq_iff_eq.2 (hout q (not_lt.1 hq)).symm]
    simp [turned, hq]

/-- The track of half a turn of the first `m` points. -/
private def halfTurn (h : m ≤ n) (hm : m = 1 ∨ m = 3 ∨ m = 5) (b : Bool) : Track n :=
  Track.turning m (track (firstHalfTwist h b)).perm zero_le_one
    (φ := fun t => (if b then π else -π) * smoothTransition t) (by fun_prop)
    (fun t ht => by simp [smoothTransition.zero_of_nonpos ht])
    fun t ht q => by
      rw [smoothTransition.one_of_one_le ht, mul_one, ← turned_zero (m := m), ← turned_pi h hm b]
      simp

private lemma isDepthOrdered_halfTurn (h : m ≤ n) (hm : m = 1 ∨ m = 3 ∨ m = 5) (b : Bool) :
    (halfTurn h hm b).IsDepthOrdered fun p => if b then (p : ℤ) else -p := by
  intro t p q hne he
  set φ := (if b then π else -π) * smoothTransition t
  change (turned m φ p).1 = (turned m φ q).1 at he
  change 0 < ((turned m φ p).2 - (turned m φ q).2) *
    (((if b then (p : ℤ) else -p : ℤ) : ℝ) - ((if b then (q : ℤ) else -q : ℤ) : ℝ))
  have hne' : (p : ℝ) - q ≠ 0 := sub_ne_zero.2 fun e => hne (Fin.ext (Nat.cast_injective e))
  by_cases hp : (p : ℕ) < m <;> by_cases hq : (q : ℕ) < m
  · simp only [turned, hp, hq, if_true] at he ⊢
    have hc : cos φ = 0 := by
      have : cos φ * ((p : ℝ) - q) = 0 := by linear_combination he
      simpa [hne'] using this
    have h1 : sin φ ^ 2 = 1 := by nlinarith [sin_sq_add_cos_sq φ]
    have h2 : 0 ≤ sin (π * smoothTransition t) := sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg pi_pos.le (smoothTransition.nonneg t))
      (mul_le_of_le_one_right pi_pos.le (smoothTransition.le_one t))
    cases b
    · have hs : sin φ = -sin (π * smoothTransition t) := by simp [φ, ← sin_neg]
      have : sin φ = -1 := by nlinarith
      simp only [this, Bool.false_eq_true, if_false]
      push_cast
      nlinarith [mul_self_pos.2 hne']
    · have hs : sin φ = sin (π * smoothTransition t) := by simp [φ]
      have : sin φ = 1 := by nlinarith
      simp only [this, if_true]
      push_cast
      nlinarith [mul_self_pos.2 hne']
  · have := fst_turned_le (m := m) φ hp
    rw [he] at this
    simp [turned, hq, base] at this
    exact absurd (show (q : ℕ) < m by
      exact_mod_cast (show (q : ℝ) < m by linarith)) hq
  · have := fst_turned_le (m := m) φ hq
    rw [← he] at this
    simp [turned, hp, base] at this
    exact absurd (show (p : ℕ) < m by
      exact_mod_cast (show (p : ℝ) < m by linarith)) hp
  · simp [turned, hp, hq, base, Fin.val_inj] at he
    exact absurd he hne

private lemma halfTurn_len (h : m ≤ n) (hm : m = 1 ∨ m = 3 ∨ m = 5) (b : Bool) :
    (halfTurn h hm b).len ≤ 1 := le_rfl

/-- The two half turns in a row. -/
private lemma halfTurn_appendAt_point (h : m ≤ n) (hm : m = 1 ∨ m = 3 ∨ m = 5) (b : Bool)
    (p : Fin n) (t : ℝ) :
    ((halfTurn h hm b).appendAt (halfTurn h hm b) 1 (halfTurn_len h hm b)).point p t =
      turned m ((if b then π else -π) * (smoothTransition t + smoothTransition (t - 1))) p := by
  rcases le_total t 1 with ht | ht
  · rw [Track.appendAt_point_of_le _ _ _ ht]
    simp [halfTurn, Track.turning, smoothTransition.zero_of_nonpos (sub_nonpos.2 ht)]
  · rw [Track.appendAt_point_of_ge _ _ _ ht, smoothTransition.one_of_one_le ht, mul_add, mul_one,
      add_comm, turned_pi h hm b]
    rfl

/-- A closed word followed by a whole turn of the first `m = 1, 3, 5` strands is the closed link
of the word followed by their full twist, or by its inverse. -/
theorem exists_isIsotopic_close_turning (w : BraidWord n) (hm : m = 1 ∨ m = 3 ∨ m = 5)
    (h : m ≤ n) (b : Bool) {a E M : ℝ} (hwa : (track w).len ≤ a) {F : Track n}
    (hFE : F.len ≤ E) (hFperm : F.perm = 1) (hM : a + E ≤ M) (hM₀ : 0 < M) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (h₀ : ∀ t ≤ 0, g t = 0) (h₁ : ∀ t, E ≤ t → g t = 1)
    (hF : ∀ p t, F.point p t = turned m ((if b then 2 * π else -(2 * π)) * g t) p) :
    ∃ v : BraidWord n,
      ofWord v = ofWord w * inclusion h (cond b
        ((List.ofFn fun i : Fin (m - 1) => σ i).prod ^ m)
        ((List.ofFn fun i : Fin (m - 1) => σ i).prod ^ m)⁻¹) ∧
      v.closedLink.IsIsotopic (((track w).appendAt F a hwa).close M
        (show a + F.len ≤ M by linarith) hM₀).toLink := by
  set H := firstHalfTwist h b with hHdef
  refine ⟨w ++ H ++ H, ?_, ?_⟩
  · rw [ofWord_append, ofWord_append, mul_assoc, hHdef, firstHalfTwist, ofWord_castStrands,
      ← map_mul, ← pow_two, ofWord_signedHalfTwistWord, ← halfTwist_sq_eq_ascending_pow]
    cases b <;> simp
  set rest := track ([] : BraidWord n)
  have hrest : ∀ p t, rest.point p t = base p := fun p t => by
    simp [rest, track, strandX, strandY, base]
  have hrestperm : rest.perm = 1 := by simp [rest, track]
  have hrestlen : rest.len = 0 := by simp [rest, track]
  set half := halfTurn h hm b
  have hhalflen : half.len = 1 := rfl
  let r : Fin n → ℤ := fun p => if b then (p : ℤ) else -p
  have hr : Injective r := fun p q e => by cases b <;> simpa [r, Fin.val_inj] using e
  have hH : (track H).IsDepthOrdered r := by
    have h' : (track H).IsDepthOrdered fun p => -(if b then -(p : ℤ) else p) :=
      isDepthOrdered_track (frontOrdered_castStrands h (signedHalfTwistWord_spec hm b).1
        fun p => by simp)
    convert h' using 2 with p
    cases b <;> simp [r]
  have hhalf : half.IsDepthOrdered r := isDepthOrdered_halfTurn h hm b
  set lw : ℝ := (w.length : ℝ) with hlwdef
  set lH : ℝ := (H.length : ℝ) with hlHdef
  have hlw : 0 ≤ lw := Nat.cast_nonneg _
  have hlH : 0 ≤ lH := Nat.cast_nonneg _
  have ha₀ : 0 ≤ a := (track w).len_nonneg.trans hwa
  have hE₀ : 0 ≤ E := F.len_nonneg.trans hFE
  have hwlen : (track w).len ≤ lw := le_rfl
  have hHlen : (track H).len ≤ lH := le_rfl
  set E₂ := E + 2
  set N := M + a + lw + lH + lH + E₂ + 2
  have hN₀ : 0 < N := by linarith
  -- the word followed by two half twists, drawn with room to spare
  refine (isIsotopic_closedLink_close (w ++ H ++ H)
    (T := (((track w).appendAt (track H) lw hwlen).appendAt (track H) (lw + lH)
      (add_le_add le_rfl hHlen)))
    (by simp [Track.appendAt, track_append_perm, mul_assoc])
    (fun p t => by
      rw [track_append_point (w ++ H)]
      simp only [Track.appendAt, track_append_point, track_append_perm, List.length_append,
        Nat.cast_add, lw, lH])
    (show lw + lH + lH ≤ N by linarith)
    (show ((w ++ H ++ H).length : ℝ) ≤ N by push_cast [List.length_append]; linarith) hN₀).trans ?_
  -- the half twists become half turns
  refine (Track.isIsotopic_close_exchange (U' := half) (a := lw) (e := lH) (e' := 1) (track w)
    (track H) hr hH hhalf rfl hwlen hHlen hhalflen.le _
    (show lw + 1 + lH ≤ N by linarith) hN₀).trans ?_
  set T₁ := (track w).appendAt half lw hwlen
  have hT₁ : T₁.len ≤ lw + 1 := le_rfl
  refine (Track.isIsotopic_close_congr
    (U := (T₁.appendAt (track H) (lw + 1) hT₁).appendAt rest (lw + 1 + lH)
      (add_le_add le_rfl hHlen))
    (show _ = rest.perm * _ by rw [hrestperm, one_mul])
    (fun p t => by simp [Track.appendAt, hrest]; rfl)
    _ (show lw + 1 + lH + rest.len ≤ N by linarith) hN₀).trans ?_
  refine (Track.isIsotopic_close_exchange (U' := half) (a := lw + 1) (e := lH) (e' := 1) T₁ rest
    hr hH hhalf rfl hT₁ hHlen hhalflen.le _
    (show lw + 1 + 1 + rest.len ≤ N by linarith) hN₀).trans ?_
  -- the two half turns become the given turn
  set two := half.appendAt half 1 hhalflen.le
  have htwolen : two.len ≤ 1 + 1 := le_rfl
  have hcast : ∀ s : ℝ, (if b then π else -π) * (s + s) =
      (if b then 2 * π else -(2 * π)) * s := fun s => by cases b <;> simp <;> ring
  have hsign : (if b then 2 * π else -(2 * π)) = 2 * π * ((if b then 1 else -1 : ℤ) : ℝ) := by
    cases b <;> simp
  have htwoperm : two.perm = 1 := Equiv.ext fun p => base_injective (n := n) <| by
    have h2 := two.after p 2 (by linarith)
    rw [halfTurn_appendAt_point, smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 by norm_num),
      smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 - 1 by norm_num), hcast, mul_one, hsign,
      turned_two_pi_mul_int] at h2
    exact h2.symm
  refine (Track.isIsotopic_close_congr
    (U := ((track w).appendAt two lw hwlen).appendAt rest (lw + (1 + 1))
      (add_le_add le_rfl htwolen))
    (show _ = rest.perm * _ by simp [Track.appendAt, T₁, two, mul_assoc])
    (fun p t => by simp [Track.appendAt, T₁, two, hrest, sub_sub]; ring)
    _ (show lw + (1 + 1) + rest.len ≤ N by linarith) hN₀).trans ?_
  refine (Track.isIsotopic_close_stretch (track w) two rest (e' := E₂) hwlen htwolen
    (show two.len ≤ E₂ by linarith) _ (show lw + E₂ + rest.len ≤ N by linarith) hN₀).trans ?_
  refine (Track.isIsotopic_close_replace (track w) rest (U := two) (U' := F) (e := E₂) (e' := E₂)
    (a := lw) hwlen (show two.len ≤ E₂ by linarith) (show F.len ≤ E₂ by linarith) _ hN₀
    (show lw + E₂ + rest.len ≤ N by linarith) hN₀
    (hFperm.trans htwoperm.symm)
    (fun u p t => turned m ((1 - u) * ((if b then π else -π) *
      (smoothTransition t + smoothTransition (t - 1))) +
        u * ((if b then 2 * π else -(2 * π)) * g t)) p)
    (fun p => contDiff_turned (by fun_prop) p)
    (fun u _ p t ht => by
      simp [h₀ t ht, smoothTransition.zero_of_nonpos ht,
        smoothTransition.zero_of_nonpos (show t - 1 ≤ 0 by linarith), turned_zero])
    (fun u _ p t ht => by
      have ht' : E₂ ≤ t := by linarith
      rw [h₁ t (by linarith), smoothTransition.one_of_one_le (show (1 : ℝ) ≤ t by linarith),
        smoothTransition.one_of_one_le (show (1 : ℝ) ≤ t - 1 by linarith), hcast,
        ← add_mul, sub_add_cancel, one_mul, mul_one, hsign, turned_two_pi_mul_int, htwoperm]
      rfl)
    (fun u _ t => turned_injective _) (fun p t => by simp [two, halfTurn_appendAt_point, half])
    fun p t => by simp [hF]).trans ?_
  refine (Track.isIsotopic_close_stretch (track w) F rest (e' := E) hwlen
    (show F.len ≤ E₂ by linarith) hFE _ (show lw + E + rest.len ≤ N by linarith) hN₀).trans ?_
  -- the turn moves to its time
  refine (Track.isIsotopic_close_congr
    (U := (rest.appendAt (track w) 0 hrestlen.le).appendAt F (0 + lw) (add_le_add le_rfl hwlen))
    (show _ = F.perm * _ by simp [Track.appendAt, hrestperm])
    (fun p t => by simp [Track.appendAt, hrest, hrestperm])
    _ (show 0 + lw + F.len ≤ N by linarith) hN₀).trans ?_
  refine (Track.isIsotopic_close_stretch rest (track w) F (a := 0) (e' := a) hrestlen.le hwlen hwa
    _ (show 0 + a + F.len ≤ N by linarith) hN₀).trans ?_
  refine (Track.isIsotopic_close_congr (U := (track w).appendAt F a hwa)
    (show _ = F.perm * _ by simp [Track.appendAt, hrestperm])
    (fun p t => by simp [Track.appendAt, hrest, hrestperm])
    _ (show a + F.len ≤ N by linarith) hN₀).trans ?_
  exact Track.isIsotopic_close _ _ _ _ _

end BraidWord

end Canon
