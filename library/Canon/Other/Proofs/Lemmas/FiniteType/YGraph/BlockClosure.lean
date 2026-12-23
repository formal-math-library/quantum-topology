import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.BlockTrack
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Closed words with pure words in blocks

A word followed by pure words in blocks closes to a link that is isotopic, component by
component, to the one swept out by the word followed by motions of the blocks in unit slots of
time, as soon as each word is deformed to the motion of its block. The deformations need not stay
near the block: the abscissas are squashed into it.

## Main definitions

* `Canon.StrandSystem.slotSystem`: a word followed by motions in unit slots, closed up.

## Main results

* `Canon.StrandSystem.isIsotopicMatching_closedLink_slotSystem`
-/

noncomputable section

open Set Function Real
open scoped ContDiff

namespace Canon

namespace StrandSystem

variable {N d n : ℕ}

/-- Motions in unit slots that follow one another. -/
theorem isBlockMotion_slots {F : Fin d → Fin 3 → ℝ → ℝ × ℝ}
    (hF : ∀ k q, ContDiff ℝ ∞ (F k q)) (hrest : ∀ k q t, t ≤ 0 ∨ 1 ≤ t → F k q t = base q)
    (hinj : ∀ k t, Injective fun q => F k q t)
    (hmem : ∀ k q t, 0 < t → t < 1 → (F k q t).1 ∈ Ioo (0 : ℝ) 4) :
    IsBlockMotion (fun k : Fin d => (k : ℝ)) (fun _ => 1) F d where
  nonneg k := ⟨Nat.cast_nonneg _, zero_le_one, by exact_mod_cast k.isLt⟩
  ordered j k h := by exact_mod_cast (show (j : ℕ) + 1 ≤ k from h)
  contDiff := hF
  before k q t ht := hrest k q t (.inl ht)
  after k q t ht := hrest k q t (.inr ht)
  injective := hinj
  mem := hmem

/-- The closure of a word followed by motions of the blocks in unit slots. -/
def slotSystem (hN : n + 3 * d ≤ N) (v : BraidWord N) {F : Fin d → Fin 3 → ℝ → ℝ × ℝ}
    (hF : IsBlockMotion (fun k : Fin d => (k : ℝ)) (fun _ => 1) F d) : StrandSystem N :=
  ((BraidWord.track v).appendAt (blockTrack hN hF d.cast_nonneg) v.length le_rfl).close
    (v.length + d + 1) (by simp [Track.appendAt, blockTrack]) (by positivity)

/-- A family of motions of blocks gives isotopic closures. -/
theorem isIsotopicMatching_close_blockTrack_of_family (hN : n + 3 * d ≤ N) (T : Track N)
    {A L : ℝ} (hT : T.len ≤ A) (hL : 0 < L) {s ℓ : ℝ → Fin d → ℝ}
    {F : ℝ → Fin d → Fin 3 → ℝ → ℝ × ℝ} {E : ℝ → ℝ} (hs : ∀ k, ContDiff ℝ ∞ fun u => s u k)
    (hF : ∀ k q, ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 k q x.2)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsBlockMotion (s u) (ℓ u) (F u) (E u))
    (hE₀ : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ E u) (hE : ∀ u ∈ Icc (0 : ℝ) 1, A + E u ≤ L) :
    ((T.appendAt (blockTrack hN (h 0 (by simp)) (hE₀ 0 (by simp))) A hT).close L
        (hE 0 (by simp)) hL).toLink.IsIsotopicMatching
      ((T.appendAt (blockTrack hN (h 1 (by simp)) (hE₀ 1 (by simp))) A hT).close L
        (hE 1 (by simp)) hL).toLink
      (((T.appendAt (blockTrack hN (h 0 (by simp)) (hE₀ 0 (by simp))) A hT).close L
        (hE 0 (by simp)) hL).componentOf)
      (((T.appendAt (blockTrack hN (h 1 (by simp)) (hE₀ 1 (by simp))) A hT).close L
        (hE 1 (by simp)) hL).componentOf) := by
  refine Track.isIsotopicMatching_close_of_family
    (fun u p t => T.point p (t * L) +
      (blockPoint n (s u) (F u) (T.perm p) (t * L - A) - base (T.perm p)))
    (fun p => ((T.contDiff p).comp (by fun_prop)).add
      (((contDiff_blockPoint hN hs hF _).comp
        (by fun_prop : ContDiff ℝ ∞ fun x : ℝ × ℝ => (x.1, x.2 * L - A))).sub contDiff_const))
    (fun u hu p t ht => (T.appendAt (blockTrack hN (h u hu) (hE₀ u hu)) A hT).before p _
      (mul_nonpos_of_nonpos_of_nonneg ht hL.le))
    (fun u hu p t ht => ?_)
    (fun u hu t => (T.appendAt (blockTrack hN (h u hu) (hE₀ u hu)) A hT).injective _)
    (fun p t => by simp only [Track.appendAt, blockTrack])
    (fun p t => by simp only [Track.appendAt, blockTrack])
  have := (T.appendAt (blockTrack hN (h u hu) (hE₀ u hu)) A hT).after p (t * L)
    ((hE u hu).trans (le_mul_of_one_le_left hL.le ht))
  simpa only [Track.appendAt, blockTrack] using this

/-- A family of motions of the blocks in unit slots gives isotopic closures of a word. -/
theorem isIsotopicMatching_slotSystem_of_family (hN : n + 3 * d ≤ N) (v : BraidWord N)
    {F : ℝ → Fin d → Fin 3 → ℝ → ℝ × ℝ} (hF : ∀ k q, ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 k q x.2)
    (h : ∀ u ∈ Icc (0 : ℝ) 1,
      IsBlockMotion (fun k : Fin d => (k : ℝ)) (fun _ => 1) (F u) d) :
    (slotSystem hN v (h 0 (by simp))).toLink.IsIsotopicMatching
      (slotSystem hN v (h 1 (by simp))).toLink (slotSystem hN v (h 0 (by simp))).componentOf
      (slotSystem hN v (h 1 (by simp))).componentOf :=
  isIsotopicMatching_close_blockTrack_of_family hN (BraidWord.track v)
    (A := (v.length : ℝ)) (L := (v.length : ℝ) + d + 1) le_rfl (by positivity)
    (s := fun _ (k : Fin d) => (k : ℝ)) (ℓ := fun _ _ => 1) (E := fun _ => (d : ℝ))
    (fun k => contDiff_const) hF h (fun _ _ => Nat.cast_nonneg d) fun _ _ => by simp

theorem slotSystem_congr (hN : n + 3 * d ≤ N) (v : BraidWord N)
    {F F' : Fin d → Fin 3 → ℝ → ℝ × ℝ} (e : F = F')
    (hF : IsBlockMotion (fun k : Fin d => (k : ℝ)) (fun _ => 1) F d)
    (hF' : IsBlockMotion (fun k : Fin d => (k : ℝ)) (fun _ => 1) F' d) :
    slotSystem hN v hF = slotSystem hN v hF' := by
  subst e
  rfl

/-- An increasing map of the line into `(0, 4)` that fixes `1`, `2` and `3`. -/
def squash (x : ℝ) : ℝ :=
  2 + 4 / π * arctan (x - 2)

theorem squash_mem (x : ℝ) : squash x ∈ Ioo (0 : ℝ) 4 := by
  have h₁ := mul_lt_mul_of_pos_left (neg_pi_div_two_lt_arctan (x - 2)) (by positivity : 0 < 4 / π)
  have h₂ := mul_lt_mul_of_pos_left (arctan_lt_pi_div_two (x - 2)) (by positivity : 0 < 4 / π)
  have e : 4 / π * (π / 2) = 2 := by field_simp; norm_num
  have e' : 4 / π * -(π / 2) = -2 := by rw [mul_neg, e]
  rw [e] at h₂
  rw [e'] at h₁
  constructor <;> simp only [squash] <;> linarith

theorem strictMono_squash : StrictMono squash := fun a b h => by
  have := mul_lt_mul_of_pos_left (arctan_strictMono (sub_lt_sub_right h 2))
    (show (0 : ℝ) < 4 / π by positivity)
  simp only [squash]
  linarith

theorem squash_base (q : Fin 3) : squash ((q : ℝ) + 1) = (q : ℝ) + 1 := by
  have : π ≠ 0 := pi_ne_zero
  fin_cases q <;> simp only [squash] <;> norm_num [arctan_one, arctan_neg]

/-- A point of the plane with its abscissa moved a part `a` of the way to its squashed value. -/
def squashPoint (a : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - a) * v.1 + a * squash v.1, v.2)

theorem squashPoint_zero (v : ℝ × ℝ) : squashPoint 0 v = v := by simp [squashPoint]

theorem squashPoint_base (a : ℝ) (q : Fin 3) : squashPoint a (base q) = base q := by
  simp [squashPoint, base, squash_base]
  ring

theorem squashPoint_injective {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) : Injective (squashPoint a) := by
  intro v w h
  simp only [squashPoint, Prod.mk.injEq] at h
  refine Prod.ext ?_ h.2
  rcases lt_trichotomy v.1 w.1 with hl | hl | hl
  · exfalso
    rcases eq_or_lt_of_le ha.1 with e | e
    · rw [← e] at h; linarith [h.1]
    · nlinarith [mul_lt_mul_of_pos_left (strictMono_squash hl) e,
        mul_le_mul_of_nonneg_left hl.le (sub_nonneg.2 ha.2), h.1]
  · exact hl
  · exfalso
    rcases eq_or_lt_of_le ha.1 with e | e
    · rw [← e] at h; linarith [h.1]
    · nlinarith [mul_lt_mul_of_pos_left (strictMono_squash hl) e,
        mul_le_mul_of_nonneg_left hl.le (sub_nonneg.2 ha.2), h.1]

theorem squashPoint_mem {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) {v : ℝ × ℝ}
    (hv : v.1 ∈ Ioo (0 : ℝ) 4) : (squashPoint a v).1 ∈ Ioo (0 : ℝ) 4 :=
  convex_Ioo (0 : ℝ) 4 hv (squash_mem v.1) (sub_nonneg.2 ha.2) ha.1 (by ring)

theorem squashPoint_one_mem (v : ℝ × ℝ) : (squashPoint 1 v).1 ∈ Ioo (0 : ℝ) 4 := by
  simpa [squashPoint] using squash_mem v.1

theorem contDiff_squashPoint {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {a : X → ℝ}
    {f : X → ℝ × ℝ} (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun x => squashPoint (a x) (f x) := by
  have hsq : ContDiff ℝ ∞ squash :=
    contDiff_const.add (contDiff_const.mul (contDiff_arctan.comp (contDiff_id.sub contDiff_const)))
  exact (((contDiff_const.sub ha).mul hf.fst).add (ha.mul (hsq.comp hf.fst))).prodMk hf.snd

end StrandSystem

namespace BraidWord

open StrandSystem BraidGroup
open SlicedTangle (shiftWord)

variable {N d n : ℕ}

theorem length_blocksWord (h : n + 3 * d ≤ N) (W : Fin d → BraidWord 3) :
    (blocksWord n h W).length = ∑ k, (W k).length := by
  induction d generalizing n with
  | zero => simp [blocksWord]
  | succ d ih => simp [blocksWord, shiftWord, ih, Fin.sum_univ_succ]

theorem blockStart_spec (W : Fin d → BraidWord 3) :
    (∀ k, 0 ≤ blockTime W k ∧ blockTime W k + (W k).length ≤ ∑ j, ((W j).length : ℝ)) ∧
      ∀ j k, j < k → blockTime W j + (W j).length ≤ blockTime W k := by
  induction d with
  | zero => exact ⟨fun k => k.elim0, fun j => j.elim0⟩
  | succ d ih =>
    obtain ⟨h₁, h₂⟩ := ih fun i => W i.succ
    rw [Fin.sum_univ_succ]
    have hs : 0 ≤ ∑ j : Fin d, ((W j.succ).length : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    refine ⟨fun k => ?_, fun j k hjk => ?_⟩
    · induction k using Fin.cases with
      | zero => simpa [blockTime] using hs
      | succ k =>
        obtain ⟨a, b⟩ := h₁ k
        exact ⟨by simp only [blockTime, Fin.cases_succ]; positivity,
          by simp only [blockTime, Fin.cases_succ]; linarith⟩
    · induction k using Fin.cases with
      | zero => exact absurd hjk (Fin.not_lt_zero j)
      | succ k =>
        induction j using Fin.cases with
        | zero => simpa [blockTime] using (h₁ k).1
        | succ j =>
          simp only [blockTime, Fin.cases_succ]
          linarith [h₂ j k (Fin.succ_lt_succ_iff.1 hjk)]

/-- The track of a word of three strands stays between the positions beside it. -/
theorem track_point_mem (w : BraidWord 3) (q : Fin 3) (t : ℝ) :
    ((track w).point q t).1 ∈ Ioo (0 : ℝ) 4 := by
  obtain ⟨⟨h₁, h₂⟩, -⟩ := strand_mem_box w q t
  norm_num at h₂
  exact ⟨by simp only [track]; linarith, by simp only [track]; linarith⟩

end BraidWord

namespace StrandSystem

open BraidWord BraidGroup

variable {N d n : ℕ}

/-- Motions of the blocks in unit slots, joined by a family that need not stay near the blocks,
give isotopic closures. -/
theorem isIsotopicMatching_slotSystem_deform (hN : n + 3 * d ≤ N) (v : BraidWord N)
    {F₀ F : Fin d → Fin 3 → ℝ → ℝ × ℝ}
    (hF₀ : IsBlockMotion (fun k : Fin d => (k : ℝ)) (fun _ => 1) F₀ d)
    (hF : IsBlockMotion (fun k : Fin d => (k : ℝ)) (fun _ => 1) F d)
    (H : Fin d → ℝ → Fin 3 → ℝ → ℝ × ℝ)
    (hH : ∀ k q, ContDiff ℝ ∞ fun x : ℝ × ℝ => H k x.1 q x.2)
    (hrest : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ q t, t ≤ 0 ∨ 1 ≤ t → H k u q t = base q)
    (hinj : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, Injective fun q => H k u q t)
    (h₀ : ∀ k q t, H k 0 q t = F₀ k q t) (h₁ : ∀ k q t, H k 1 q t = F k q t) :
    (slotSystem hN v hF₀).toLink.IsIsotopicMatching (slotSystem hN v hF).toLink
      (slotSystem hN v hF₀).componentOf (slotSystem hN v hF).componentOf := by
  -- the motions `F` squashed by degrees
  have key : ∀ {F : Fin d → Fin 3 → ℝ → ℝ × ℝ}
      (hF : IsBlockMotion (fun k : Fin d => (k : ℝ)) (fun _ => 1) F d)
      (hF' : IsBlockMotion (fun k : Fin d => (k : ℝ)) (fun _ => 1)
        (fun k q t => squashPoint 1 (F k q t)) d),
      (slotSystem hN v hF).toLink.IsIsotopicMatching (slotSystem hN v hF').toLink
        (slotSystem hN v hF).componentOf (slotSystem hN v hF').componentOf := fun {F} hF hF' => by
    have hrestF : ∀ k q t, t ≤ 0 ∨ 1 ≤ t → F k q t = base q := fun k q t ht =>
      ht.elim (hF.before k q t) (hF.after k q t)
    rw [slotSystem_congr hN v (show F = fun k q t => squashPoint 0 (F k q t) by
      simp only [squashPoint_zero]) hF]
    exact isIsotopicMatching_slotSystem_of_family hN v
      (F := fun a k q t => squashPoint a (F k q t))
      (fun k q => contDiff_squashPoint contDiff_fst ((hF.contDiff k q).comp contDiff_snd))
      fun a ha => isBlockMotion_slots
        (fun k q => contDiff_squashPoint contDiff_const (hF.contDiff k q))
        (fun k q t ht => by rw [hrestF k q t ht, squashPoint_base])
        (fun k t => (squashPoint_injective ha).comp (hF.injective k t))
        fun k q t h h' => squashPoint_mem ha (hF.mem k q t h h')
  have mid : ∀ u ∈ Icc (0 : ℝ) 1, IsBlockMotion (fun k : Fin d => (k : ℝ)) (fun _ => 1)
      (fun k q t => squashPoint 1 (H k u q t)) d := fun u hu => isBlockMotion_slots
    (fun k q => contDiff_squashPoint contDiff_const
      ((hH k q).comp (contDiff_const.prodMk contDiff_id)))
    (fun k q t ht => by rw [hrest k u hu q t ht, squashPoint_base])
    (fun k t => (squashPoint_injective (by simp)).comp (hinj k u hu t))
    fun k q t _ _ => squashPoint_one_mem _
  have e₀ : (fun k q t => squashPoint 1 (H k 0 q t)) = fun k q t => squashPoint 1 (F₀ k q t) := by
    simp only [h₀]
  have e₁ : (fun k q t => squashPoint 1 (H k 1 q t)) = fun k q t => squashPoint 1 (F k q t) := by
    simp only [h₁]
  have m₀ := e₀ ▸ mid 0 (by simp)
  have m₁ := e₁ ▸ mid 1 (by simp)
  have hmid := isIsotopicMatching_slotSystem_of_family hN v
    (F := fun u k q t => squashPoint 1 (H k u q t))
    (fun k q => contDiff_squashPoint contDiff_const (hH k q)) mid
  rw [slotSystem_congr hN v e₀ _ m₀, slotSystem_congr hN v e₁ _ m₁] at hmid
  exact (key hF₀ m₀).trans (hmid.trans (key hF m₁).symm)

/-- A word followed by pure words in blocks closes to the closure of the word followed by the
tracks of the words rescaled to unit slots. -/
theorem isIsotopicMatching_closedLink_rescaled (hN : n + 3 * d ≤ N) (v : BraidWord N)
    (W : Fin d → BraidWord 3) (hW : ∀ k, toPerm (ofWord (W k)) = 1)
    (hF₀ : IsBlockMotion (fun k : Fin d => (k : ℝ)) (fun _ => 1)
      (fun k q t => (track (W k)).point q (t * (W k).length)) d) :
    (v ++ blocksWord n hN W).closedLink.IsIsotopicMatching (slotSystem hN v hF₀).toLink
      (componentAt (v ++ blocksWord n hN W)) (slotSystem hN v hF₀).componentOf := by
  obtain ⟨hstart, hord⟩ := blockStart_spec W
  set E₀ : ℝ := ∑ k, ((W k).length : ℝ)
  have hE₀ : 0 ≤ E₀ := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  set L : ℝ := v.length + E₀ + d + 1
  -- the motion drawn by the words, moved to the unit slots and rescaled
  have hmem : ∀ u : ℝ, smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  set ℓ : ℝ → Fin d → ℝ := fun u k =>
    (1 - smoothTransition u) * (W k).length + smoothTransition u
  set s : ℝ → Fin d → ℝ := fun u k =>
    (1 - smoothTransition u) * blockTime W k + smoothTransition u * k
  set G : ℝ → Fin d → Fin 3 → ℝ → ℝ × ℝ := fun u k q t =>
    (track (W k)).point q (t * ((W k).length / ℓ u k))
  set E : ℝ → ℝ := fun u => (1 - smoothTransition u) * E₀ + smoothTransition u * d
  have hℓ : ∀ u k, W k ≠ [] → 0 < ℓ u k := fun u k hk => by
    have : (1 : ℝ) ≤ (W k).length := by
      exact_mod_cast List.length_pos_iff.2 hk
    simp only [ℓ]
    nlinarith [(hmem u).1, (hmem u).2]
  have hℓ₀ : ∀ u k, 0 ≤ ℓ u k := fun u k => add_nonneg
    (mul_nonneg (sub_nonneg.2 (hmem u).2) (Nat.cast_nonneg _)) (hmem u).1
  have hperm : ∀ k, (track (W k)).perm = 1 := fun k => by simp [track, hW k]
  have hG : ∀ u ∈ Icc (0 : ℝ) 1, IsBlockMotion (s u) (ℓ u) (G u) (E u) := fun u _ => by
    obtain ⟨a₀, a₁⟩ := hmem u
    refine ⟨fun k => ⟨?_, hℓ₀ u k, ?_⟩, fun j k hjk => ?_, fun k q => ?_, fun k q t ht => ?_,
      fun k q t ht => ?_, fun k t => (track (W k)).injective _, fun k q t _ _ =>
        track_point_mem _ _ _⟩
    · exact add_nonneg (mul_nonneg (sub_nonneg.2 a₁) (hstart k).1)
        (mul_nonneg a₀ (Nat.cast_nonneg _))
    · have : (k : ℝ) + 1 ≤ d := by exact_mod_cast k.isLt
      simp only [s, ℓ, E]
      nlinarith [(hstart k).2]
    · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast (show (j : ℕ) + 1 ≤ k from hjk)
      simp only [s, ℓ]
      nlinarith [hord j k hjk]
    · exact ((track (W k)).contDiff q).comp (contDiff_id.mul contDiff_const)
    · exact (track (W k)).before q _
        (mul_nonpos_of_nonpos_of_nonneg ht (div_nonneg (Nat.cast_nonneg _) (hℓ₀ u k)))
    · show (track (W k)).point q _ = base q
      by_cases hk : W k = []
      · simp [hk, track, strandX, strandY, base]
      · rw [(track (W k)).after q _ ?_, hperm k, Equiv.Perm.one_apply]
        show ((W k).length : ℝ) ≤ _
        rw [← mul_div_assoc, le_div_iff₀ (hℓ u k hk), mul_comm t]
        exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)
  have hGs : ∀ k q, ContDiff ℝ ∞ fun x : ℝ × ℝ => G x.1 k q x.2 := fun k q => by
    by_cases hk : W k = []
    · simp only [G, hk, track, strandX, strandY]
      exact contDiff_const
    · refine ((track (W k)).contDiff q).comp (contDiff_snd.mul (contDiff_const.div ?_
        fun x => (hℓ x.1 k hk).ne'))
      exact ((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).mul
        contDiff_const).add (smoothTransition.contDiff.comp contDiff_fst)
  have hEL : ∀ u ∈ Icc (0 : ℝ) 1, (v.length : ℝ) + E u ≤ L := fun u _ => by
    obtain ⟨a₀, a₁⟩ := hmem u
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    simp only [E, L]
    nlinarith
  have hEn : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ E u := fun u _ => add_nonneg
    (mul_nonneg (sub_nonneg.2 (hmem u).2) hE₀) (mul_nonneg (hmem u).1 (Nat.cast_nonneg _))
  have hLpos : 0 < L := by
    simp only [L]
    positivity
  -- stage 1: the drawn word
  set w := v ++ blocksWord n hN W
  set T₀ := (track v).appendAt (blockTrack hN (hG 0 (by simp)) (hEn 0 (by simp))) v.length le_rfl
  have hblocks : toPerm (ofWord (blocksWord n hN W)) = 1 := by
    have : ∀ p t, ((blockTrack hN (hG 0 (by simp)) (hEn 0 (by simp))).point p t) =
        (track (blocksWord n hN W)).point p t := fun p t => by
      rw [track_blocksWord_point hN W hW]
      simp [blockTrack, s, ℓ, G]
      congr 1
      funext k q t
      by_cases hk : W k = []
      · simp [hk, track, strandX, strandY]
      · simp [List.length_pos_iff.2 hk |>.ne']
    have hp : (track (blocksWord n hN W)).perm = 1 := Equiv.ext fun p => base_injective <| by
      set t := max ((blocksWord n hN W).length : ℝ) (E 0)
      rw [← (track _).after p t (le_max_left _ _), ← this,
        (blockTrack hN (hG 0 (by simp)) (hEn 0 (by simp))).after p t (le_max_right _ _)]
      rfl
    simpa [track] using hp
  have hwlen : (w.length : ℝ) = v.length + E₀ := by
    simp [w, length_blocksWord, E₀]
  have hpt : ∀ p t, T₀.point p t = (track w).point p t := fun p t => by
    rw [track_append_point]
    simp only [T₀, Track.appendAt]
    rw [track_blocksWord_point hN W hW]
    simp only [blockTrack, s, ℓ, G, smoothTransition.zero, sub_zero, one_mul, zero_mul, add_zero]
    congr 3
    funext k q t
    by_cases hk : W k = []
    · simp [hk, track, strandX, strandY]
    · simp [List.length_pos_iff.2 hk |>.ne']
  have hp₀ : T₀.perm = (track w).perm := by
    simp [T₀, Track.appendAt, blockTrack, w, track, hblocks]
  refine (isIsotopicMatching_closedLink_close w hp₀ hpt (hEL 0 (by simp))
    (show (w.length : ℝ) ≤ L by rw [hwlen]; simp only [L]; linarith [Nat.cast_nonneg (α := ℝ) d])
    hLpos).trans ?_
  -- stage 2: unit slots
  refine (isIsotopicMatching_close_blockTrack_of_family hN (track v) (A := (v.length : ℝ))
    (le_refl (v.length : ℝ)) hLpos
    (fun k => ((contDiff_const.sub smoothTransition.contDiff).mul contDiff_const).add
      (smoothTransition.contDiff.mul contDiff_const)) hGs hG hEn hEL).trans ?_
  refine (Track.isIsotopicMatching_close _ _ hLpos (by simp [Track.appendAt, blockTrack, E, track])
    (by positivity : (0 : ℝ) < v.length + d + 1)).trans ?_
  rw [Track.close_congr
    (T := (track v).appendAt (blockTrack hN (hG 1 (by simp)) (hEn 1 (by simp))) v.length
      (le_refl (v.length : ℝ)))
    (S := (track v).appendAt (blockTrack hN hF₀ d.cast_nonneg) v.length le_rfl) rfl
    (fun p t => by simp [Track.appendAt, blockTrack, s, ℓ, G]) _
    (by simp [Track.appendAt, blockTrack])]
  exact Link.isIsotopicMatching_refl _ _

/-- A word followed by pure words in blocks closes to the closure of the word followed by motions
of the blocks in unit slots, if each word is deformed to the motion of its block. -/
theorem isIsotopicMatching_closedLink_slotSystem (hN : n + 3 * d ≤ N) (v : BraidWord N)
    (W : Fin d → BraidWord 3) (hW : ∀ k, toPerm (ofWord (W k)) = 1)
    {F : Fin d → Fin 3 → ℝ → ℝ × ℝ}
    (hF : IsBlockMotion (fun k : Fin d => (k : ℝ)) (fun _ => 1) F d)
    (H : Fin d → ℝ → Fin 3 → ℝ → ℝ × ℝ)
    (hH : ∀ k q, ContDiff ℝ ∞ fun x : ℝ × ℝ => H k x.1 q x.2)
    (hrest : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ q t, t ≤ 0 ∨ 1 ≤ t → H k u q t = base q)
    (hinj : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, Injective fun q => H k u q t)
    (h₀ : ∀ k q t, H k 0 q t = (track (W k)).point q (t * (W k).length))
    (h₁ : ∀ k q t, H k 1 q t = F k q t) :
    (v ++ blocksWord n hN W).closedLink.IsIsotopicMatching (slotSystem hN v hF).toLink
      (componentAt (v ++ blocksWord n hN W)) (slotSystem hN v hF).componentOf := by
  have hF₀ : IsBlockMotion (fun k : Fin d => (k : ℝ)) (fun _ => 1)
      (fun k q t => (track (W k)).point q (t * (W k).length)) d :=
    isBlockMotion_slots
      (fun k q => ((track (W k)).contDiff q).comp (contDiff_id.mul contDiff_const))
      (fun k q t ht => (h₀ k q t).symm.trans (hrest k 0 (by simp) q t ht))
      (fun k t => (track (W k)).injective _) fun k q t _ _ => track_point_mem _ _ _
  exact (isIsotopicMatching_closedLink_rescaled hN v W hW hF₀).trans
    (isIsotopicMatching_slotSystem_deform hN v hF₀ hF H hH hrest hinj h₀ h₁)

end StrandSystem

end Canon

end
