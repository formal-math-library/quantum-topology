/-
Exchanging two successive levels whose arcs lie on the two sides of a chord.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.CopySide
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.LevelSwap
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Transfer
import Canon.Lemmas.NormalSurfaces.Knottedness.FlagComponent
import Canon.Lemmas.NormalSurfaces.Pattern.DualFlags

/-!
# Exchanging levels along a chord

Two interior points are joined at two successive levels, and the starts and stops of the first
level lie on one side of the chord, those of the second on the other.  By copying, each side gets
the pairing of its level with arcs on both levels, and all polygons between the levels are bigons.
Then the two sides may change in the other order: this gives a sheet on the rim with the levels
exchanged, with the same points, the other levels as before, and again only discs and spheres.

## Main definitions

* `LowDimensionalTopology.Matching.Sheet.Split`: the hypotheses.
* `LowDimensionalTopology.Matching.Sheet.swapMate`: the pairing after the exchange.

## Main results

* `LowDimensionalTopology.Matching.Sheet.Split.exists_commute`: the sheet after the exchange.
-/

namespace LowDimensionalTopology.Matching

open Equiv StateCircles FlagSurface NormalSurfaces.Knottedness

variable {n : ℕ}

namespace Rim

variable (R : Rim n)

/-- The side of two interior points on which a vertex lies is that of all its lifts. -/
theorem side_inr (u v : Fin n × ℤ) (s : Fin n) (l : ℤ) :
    R.side (.inl u) (.inl v) (.inr (s, l)) = R.side (.inl u) (.inl v) (.inr (s, 0)) := by
  simp only [side]
  congr 1 <;> rw [decide_eq_decide] <;> simp only [key, Prod.Lex.toLex_lt_toLex] <;> omega

/-- Going on one level keeps the side of two interior points. -/
theorem side_next_inl (u v : Fin n × ℤ) (p : Point n) :
    R.side (.inl u) (.inl v) (next p) = R.side (.inl u) (.inl v) p :=
  R.side_next (.inl u) (.inl v) p

/-- Going back one level keeps the side of two interior points. -/
theorem side_next_symm_inl (u v : Fin n × ℤ) (p : Point n) :
    R.side (.inl u) (.inl v) (next.symm p) = R.side (.inl u) (.inl v) p :=
  R.side_next_symm (.inl u) (.inl v) p

/-- The flags of the polygons between the levels `k` and `k + 1`. -/
def slabFlags (pts : Finset (Fin n × ℤ)) (k : ZMod n) : Set (R.Flag pts) :=
  {x | x.1.1 = k ∧ x.1.2.2 = true ∨ x.1.1 = k + 1 ∧ x.1.2.2 = false}

/-- The change of the side keeps the slab. -/
theorem changeSide_mem_slabFlags (pts : Finset (Fin n × ℤ)) (k : ZMod n) (x : R.Flag pts) :
    R.changeSide pts x ∈ R.slabFlags pts k ↔ x ∈ R.slabFlags pts k := by
  obtain ⟨⟨j, p, b⟩, hx⟩ := x
  cases b <;> simp [slabFlags, changeSide_val, stepFlag, sub_eq_iff_eq_add]

end Rim

/-- The point of a point one level later. -/
theorem pointClass_next (p : Point n) : pointClass (next p) = pointClass p := by
  rcases p with q | q <;> rfl

/-- The point of a point one level earlier. -/
theorem pointClass_next_symm (p : Point n) : pointClass (next.symm p) = pointClass p := by
  rcases p with q | q <;> rfl

namespace Sheet

variable {R : Rim n} (S : Sheet R)

/-- The change of the end keeps the slab. -/
theorem changeEnd_mem_slabFlags (k : ZMod n) (x : R.Flag S.pts) :
    S.changeEnd x ∈ R.slabFlags S.pts k ↔ x ∈ R.slabFlags S.pts k :=
  Iff.rfl

/-- Two interior points are joined at the levels `k` and `k + 1`; the starts and stops at `k` lie on
the side `α` of the chord and those at `k + 1` on the other. -/
structure Split (k : ZMod n) (u v : Fin n × ℤ) (α : Bool) : Prop where
  /-- The point is one of the surface. -/
  mem : u ∈ S.pts
  /-- The chord at the first level. -/
  mate_first : S.mate k (.inl u) = .inl v
  /-- The chord at the second level. -/
  mate_second : S.mate (k + 1) (.inl u) = .inl v
  /-- The arc at the first level is on the side `α`. -/
  side_first : ∀ s, ((R.lo s : ZMod n) = k ∨ (R.hi s : ZMod n) = k) →
    R.side (.inl u) (.inl v) (.inr (s, 0)) = α
  /-- The arc at the second level is on the other side. -/
  side_second : ∀ s, ((R.lo s : ZMod n) = k + 1 ∨ (R.hi s : ZMod n) = k + 1) →
    R.side (.inl u) (.inl v) (.inr (s, 0)) = !α

/-- The slab after the level `k` holds bigons only. -/
def IsTrivialSlab (k : ZMod n) : Prop :=
  ∀ p ∈ R.levelPts S.pts k, R.Meets p true → S.mate (k + 1) (next p) = next (S.mate k p)

/-- The pairing after the exchange. -/
def swapMate (k : ZMod n) (u v : Fin n × ℤ) (α : Bool) (j : ZMod n) (p : Point n) : Point n :=
  if j = k then
    if R.side (.inl u) (.inl v) p = α then S.mate k p else next.symm (S.mate (k + 1) (next p))
  else if j = k + 1 then
    if R.side (.inl u) (.inl v) p = α then next (S.mate k (next.symm p)) else S.mate (k + 1) p
  else S.mate j p

/-- The flags of the bigons after the level `k`, if the slab is trivial. -/
theorem four_mul_numCircles_slab [NeZero n] {k : ZMod n} (hT : S.IsTrivialSlab k) :
    4 * numCircles S.changeEnd (R.changeSide S.pts) +
        Nat.card {x // x ∈ (R.slabFlags S.pts k)ᶜ} =
      Nat.card (R.Flag S.pts) + 4 * numCircles
        (S.changeEnd.subtypePerm
          (NormalSurfaces.FlagMove.apply_mem_compl_iff (S.changeEnd_mem_slabFlags k)))
        ((R.changeSide S.pts).subtypePerm
          (NormalSurfaces.FlagMove.apply_mem_compl_iff (R.changeSide_mem_slabFlags S.pts k))) := by
  classical
  have hk := R.add_one_ne k
  set a := S.changeEnd.subtypePerm (S.changeEnd_mem_slabFlags k)
  set b := (R.changeSide S.pts).subtypePerm (R.changeSide_mem_slabFlags S.pts k)
  have hB := S.isBorderedSurface
  have hcomm : ∀ x, a (b x) = b (a x) := by
    rintro ⟨⟨⟨j, p, c⟩, hp, hc⟩, hK⟩
    refine Subtype.ext (Subtype.ext ?_)
    rcases hK with ⟨e, ec⟩ | ⟨e, ec⟩ <;> dsimp only at e ec <;> subst e ec
    · simp [a, b, Rim.changeSide_val, Rim.stepFlag, changeEnd_val, hT p hp hc]
    · have hq := (R.prev_mem_iff S.pts (k + 1) p).2 ⟨hp, hc⟩
      rw [add_sub_cancel_right] at hq
      have := hT _ hq.1 hq.2
      rw [apply_symm_apply] at this
      simp [a, b, Rim.changeSide_val, Rim.stepFlag, changeEnd_val, this]
  have hF : IsFlagSurface a b b := by
    refine ⟨fun x => Subtype.ext (hB.invol₀ _), fun x => Subtype.ext (hB.invol₁ _),
      fun x => Subtype.ext (hB.invol₁ _), fun x e => hB.ne₀ _ (congrArg Subtype.val e),
      fun x e => hB.ne₁ _ (congrArg Subtype.val e),
      fun x e => hB.ne₁ _ (congrArg Subtype.val e), hcomm, fun x e => ?_⟩
    have := congrArg (fun y => (Subtype.val y).1.2.2) e
    obtain ⟨⟨⟨j, p, c⟩, hx⟩, hK⟩ := x
    cases c <;> simp [a, b, Rim.changeSide_val, Rim.stepFlag, changeEnd_val] at this
  have h₁ := hF.card_eq_four_mul
  have h₂ := Nat.card_congr (Equiv.Set.sumCompl (R.slabFlags S.pts k))
  rw [Nat.card_sum] at h₂
  change Nat.card {x // x ∈ R.slabFlags S.pts k} +
    Nat.card {x // x ∈ (R.slabFlags S.pts k)ᶜ} = _ at h₂
  rw [NormalSurfaces.FlagMove.numCircles_eq_add (S.changeEnd_mem_slabFlags k)
    (R.changeSide_mem_slabFlags S.pts k)]
  simp only [a, b] at h₁
  omega

namespace Split

variable {S} {k : ZMod n} {u v : Fin n × ℤ} {α : Bool} (h : S.Split k u v α)
include h

/-- No vertex has ends at both levels. -/
theorem apart : R.Apart k := fun s => by
  constructor <;> rintro ⟨a, b⟩
  · have := (h.side_first s (Or.inl a)).symm.trans (h.side_second s (Or.inr b))
    simp at this
  · have := (h.side_first s (Or.inr b)).symm.trans (h.side_second s (Or.inl a))
    simp at this

/-- The other end of the chord. -/
theorem mate_swap : S.mate k (.inl v) = .inl u ∧ S.mate (k + 1) (.inl v) = .inl u := by
  refine ⟨?_, ?_⟩
  · rw [← h.mate_first, S.mate_mate k _ ((R.inl_mem_levelPts _ _).2 h.mem)]
  · rw [← h.mate_second, S.mate_mate _ _ ((R.inl_mem_levelPts _ _).2 h.mem)]

/-- The other end is a point of the surface. -/
theorem mem_right : v ∈ S.pts :=
  (R.inl_mem_levelPts S.pts k).1
    (h.mate_first ▸ S.mate_mem k _ ((R.inl_mem_levelPts _ _).2 h.mem))

/-- The chords at the two levels keep the sides. -/
theorem side_mate_eq {j : ZMod n} (hj : j = k ∨ j = k + 1) {p : Point n}
    (hp : p ∈ R.levelPts S.pts j) (hu : p ≠ .inl u) (hv : p ≠ .inl v) :
    R.side (.inl u) (.inl v) (S.mate j p) = R.side (.inl u) (.inl v) p ∧
      S.mate j p ≠ .inl u ∧ S.mate j p ≠ .inl v := by
  have e : S.mate j (.inl u) = .inl v := by
    rcases hj with rfl | rfl
    exacts [h.mate_first, h.mate_second]
  have hum := (R.inl_mem_levelPts S.pts j).2 h.mem
  have := S.side_mate hum hp hu (e.symm ▸ hv)
  rw [e] at this
  refine ⟨this, fun e' => hv ?_, fun e' => hu ?_⟩
  · rw [← S.mate_mate j p hp, e', e]
  · rw [← S.mate_mate j p hp, e', ← e, S.mate_mate j _ hum]

/-- A start or a stop at the first level is on the side `α`. -/
theorem side_of_first {p : Point n} (hp : p ∈ R.levelPts S.pts k)
    (hm : ¬ ∀ b, R.Meets p b) : R.side (.inl u) (.inl v) p = α := by
  rcases p with x | ⟨s, l⟩
  · exact absurd (R.meets_inl x) hm
  · rw [R.side_inr]
    refine h.side_first s ?_
    obtain ⟨-, hl⟩ := (R.inr_mem_levelPts S.pts k).1 hp
    simp only [Bool.forall_bool, Rim.Meets, cond_false, cond_true, Rim.isStart_inr, Rim.isEnd_inr,
      not_and_or, not_not] at hm
    rcases hm with e | e <;> subst e
    exacts [Or.inl hl, Or.inr hl]

/-- A start or a stop at the second level is on the other side. -/
theorem side_of_second {p : Point n} (hp : p ∈ R.levelPts S.pts (k + 1))
    (hm : ¬ ∀ b, R.Meets p b) : R.side (.inl u) (.inl v) p = !α := by
  rcases p with x | ⟨s, l⟩
  · exact absurd (R.meets_inl x) hm
  · rw [R.side_inr]
    refine h.side_second s ?_
    obtain ⟨-, hl⟩ := (R.inr_mem_levelPts S.pts (k + 1)).1 hp
    simp only [Bool.forall_bool, Rim.Meets, cond_false, cond_true, Rim.isStart_inr, Rim.isEnd_inr,
      not_and_or, not_not] at hm
    rcases hm with e | e <;> subst e
    exacts [Or.inl hl, Or.inr hl]

/-- **The slab becomes trivial by copying.** -/
theorem exists_trivialSlab [NeZero n] (hS : S.IsSpherical) :
    ∃ T : Sheet R, T.pts = S.pts ∧ T.IsSpherical ∧ T.Split k u v α ∧ T.IsTrivialSlab k ∧
      ∀ j, j ≠ k → j ≠ k + 1 → T.mate j = S.mate j := by
  have hk := (R.add_one_ne k)
  have hvu : v ≠ u := by
    rintro rfl
    exact S.mate_ne k _ ((R.inl_mem_levelPts _ _).2 h.mem) h.mate_first
  have hsh₁ : S.Sheltered k true (.inl u) (.inl v) (!α) := by
    refine ⟨(R.inl_mem_levelPts _ _).2 h.mem, R.meets_inl _ _, ?_, fun q hq _ _ hs b => ?_⟩
    · simp [acrossMate, h.mate_second]
    · by_contra hb
      rw [h.side_of_first hq fun e => hb (e b)] at hs
      simp at hs
  obtain ⟨T₁, hp₁, hT₁, hlev₁, hcopy₁, hkeep₁⟩ := exists_copy hS hsh₁
  have huv₁ : T₁.mate k (.inl u) = .inl v := by
    rw [hkeep₁ _ ((R.inl_mem_levelPts _ _).2 h.mem) (by simp [sidePts]), h.mate_first]
    simp [h.mate_first, sidePts]
  have h₁ : T₁.Split k u v α :=
    ⟨hp₁ ▸ h.mem, huv₁, by rw [hlev₁ _ hk, h.mate_second], h.side_first, h.side_second⟩
  have hsh₂ : T₁.Sheltered (k + 1) false (.inl u) (.inl v) α := by
    refine ⟨(R.inl_mem_levelPts _ _).2 h₁.mem, R.meets_inl _ _, ?_, fun q hq _ _ hs b => ?_⟩
    · simp [acrossMate, huv₁]
    · by_contra hb
      rw [h₁.side_of_second hq fun e => hb (e b)] at hs
      simp at hs
  obtain ⟨T, hp₂, hT, hlev₂, hcopy₂, hkeep₂⟩ := exists_copy hT₁ hsh₂
  have huv₂ : T.mate (k + 1) (.inl u) = .inl v := by
    rw [hkeep₂ _ ((R.inl_mem_levelPts _ _).2 h₁.mem) (by simp [sidePts]), h₁.mate_second]
    simp [h₁.mate_second, sidePts]
  have hmk : T.mate k = T₁.mate k := hlev₂ k hk.symm
  refine ⟨T, hp₂.trans hp₁, hT,
    ⟨hp₂ ▸ h₁.mem, by rw [hmk, huv₁], huv₂, h.side_first, h.side_second⟩, fun p hp hpm => ?_,
    fun j hj hj' => (hlev₂ j hj').trans (hlev₁ j hj)⟩
  rw [hp₂] at hp
  obtain ⟨hnm, hnf⟩ := (R.next_mem_iff T₁.pts k p).2 ⟨hp, hpm⟩
  rw [hmk]
  by_cases hpu : p = .inl u
  · subst hpu; rw [next_inl, huv₁, huv₂, next_inl]
  by_cases hpv : p = .inl v
  · subst hpv
    have e := T.mate_mate (k + 1) _ ((R.inl_mem_levelPts _ _).2 (hp₂ ▸ h₁.mem))
    rw [huv₂] at e
    rw [next_inl, h₁.mate_swap.1, e, next_inl]
  obtain ⟨hms, hmu, hmv⟩ := h₁.side_mate_eq (Or.inl rfl) hp hpu hpv
  have hnu : next p ≠ .inl u := fun e => hpu (next.injective (by rw [e, next_inl]))
  have hnv : next p ≠ .inl v := fun e => hpv (next.injective (by rw [e, next_inl]))
  by_cases hs : R.side (.inl u) (.inl v) p = α
  · rw [hcopy₂ (next p) (by
      simp only [sidePts, Finset.mem_filter]
      exact ⟨hnm, hnu, hnv, (R.side_next_inl u v p).trans hs⟩)]
    simp [acrossMate]
  · have hs' : R.side (.inl u) (.inl v) p = !α := by
      revert hs; cases R.side (.inl u) (.inl v) p <;> cases α <;> simp
    obtain ⟨hms', hmu', hmv'⟩ := h₁.side_mate_eq (Or.inr rfl) hnm hnu hnv
    have hnot : ∀ q, R.side (.inl u) (.inl v) q = !α →
        q ∉ T₁.sidePts (k + 1) (.inl u) (.inl v) α := fun q hq hq' => by
      rw [(Finset.mem_filter.1 hq').2.2.2] at hq
      simp at hq
    have hns : R.side (.inl u) (.inl v) (next p) = !α := (R.side_next_inl u v p).trans hs'
    rw [hkeep₂ _ hnm (hnot _ hns) (hnot _ (hms'.trans hns)), hlev₁ _ hk,
      hcopy₁ p (by
        simp only [sidePts, Finset.mem_filter]
        exact ⟨hp₁ ▸ hp, hpu, hpv, hs'⟩)]
    simp [acrossMate]

/-- Membership at the first level after the exchange. -/
theorem mem_first [NeZero n] (p : Point n) :
    p ∈ (R.swapLevels k h.apart).levelPts S.pts k ↔
      if R.side (.inl u) (.inl v) p = α then p ∈ R.levelPts S.pts k ∧ R.Meets p false
      else next p ∈ R.levelPts S.pts (k + 1) := by
  have hk := (R.add_one_ne k)
  rcases p with x | ⟨s, l⟩
  · split <;> simp [R.meets_inl]
  · have hlt := R.lo_lt_hi s
    by_cases hl : (l : ZMod n) = k
    swap
    · split <;> simp [hl]
    rw [R.side_inr]
    split <;> rename_i hs
    · have a₁ : (R.lo s : ZMod n) ≠ k + 1 := fun a => by
        have := h.side_second s (Or.inl a); rw [hs] at this; simp at this
      have a₂ : (R.hi s : ZMod n) ≠ k + 1 := fun a => by
        have := h.side_second s (Or.inr a); rw [hs] at this; simp at this
      simp only [Rim.inr_mem_levelPts, Rim.swapLevels, Rim.Meets, cond_false, Rim.isStart_inr, hl,
        and_true, shiftLevel, if_neg a₁, if_neg a₂]
      have b₁ : (R.lo s : ZMod n) ≠ k → l ≠ R.lo s := fun a e => a (e ▸ hl)
      have b₂ : (R.hi s : ZMod n) = k → l ≠ R.hi s + 1 := fun a e => hk (by
        have := hl; rw [e, Int.cast_add, a, Int.cast_one] at this; exact this)
      split_ifs with c d d <;> (try have := b₁ c) <;> (try have := b₂ ‹_›) <;> omega
    · have a₁ : (R.lo s : ZMod n) ≠ k := fun a => hs (h.side_first s (Or.inl a))
      have a₂ : (R.hi s : ZMod n) ≠ k := fun a => hs (h.side_first s (Or.inr a))
      simp only [Rim.inr_mem_levelPts, next_inr, Rim.swapLevels, hl, Int.cast_add, Int.cast_one,
        and_true, shiftLevel, if_neg a₁, if_neg a₂]
      have b₁ : (R.lo s : ZMod n) ≠ k + 1 → l + 1 ≠ R.lo s := fun a e => a (by
        rw [← e]; push_cast [hl]; rfl)
      have b₂ : l ≠ R.hi s := fun e => a₂ (e ▸ hl)
      split_ifs with c d d <;> (try have := b₁ c) <;> omega

/-- Membership at the second level after the exchange. -/
theorem mem_second [NeZero n] (p : Point n) :
    p ∈ (R.swapLevels k h.apart).levelPts S.pts (k + 1) ↔
      if R.side (.inl u) (.inl v) p = α then next.symm p ∈ R.levelPts S.pts k
      else p ∈ R.levelPts S.pts (k + 1) ∧ R.Meets p true := by
  have hk := (R.add_one_ne k)
  rcases p with x | ⟨s, l⟩
  · split <;> simp [R.meets_inl]
  · have hlt := R.lo_lt_hi s
    by_cases hl : (l : ZMod n) = k + 1
    swap
    · split <;> simp [hl, sub_eq_iff_eq_add]
    rw [R.side_inr]
    split <;> rename_i hs
    · have a₁ : (R.lo s : ZMod n) ≠ k + 1 := fun a => by
        have := h.side_second s (Or.inl a); rw [hs] at this; simp at this
      have a₂ : (R.hi s : ZMod n) ≠ k + 1 := fun a => by
        have := h.side_second s (Or.inr a); rw [hs] at this; simp at this
      simp only [Rim.inr_mem_levelPts, next_symm_inr, Rim.swapLevels, hl, Int.cast_sub,
        Int.cast_one, add_sub_cancel_right, and_true, shiftLevel, if_neg a₁, if_neg a₂]
      have b₁ : l ≠ R.lo s := fun e => a₁ (e ▸ hl)
      have b₂ : (R.hi s : ZMod n) ≠ k → l - 1 ≠ R.hi s := fun a e => a (by
        rw [← e]; push_cast [hl]; ring)
      split_ifs with c d d <;> (try have := b₂ ‹_›) <;> omega
    · have a₁ : (R.lo s : ZMod n) ≠ k := fun a => hs (h.side_first s (Or.inl a))
      have a₂ : (R.hi s : ZMod n) ≠ k := fun a => hs (h.side_first s (Or.inr a))
      simp only [Rim.inr_mem_levelPts, Rim.swapLevels, Rim.Meets, cond_true, Rim.isEnd_inr, hl,
        and_true, shiftLevel, if_neg a₁, if_neg a₂]
      have b₁ : (R.hi s : ZMod n) ≠ k + 1 → l ≠ R.hi s := fun a e => a (e ▸ hl)
      have b₂ : (R.lo s : ZMod n) = k + 1 → l + 1 ≠ R.lo s := fun a e => hk (by
        rw [← e, Int.cast_add, hl] at a; simpa using a)
      split_ifs with c d d <;> (try have := b₁ ‹_›) <;> (try have := b₂ ‹_›) <;> omega

/-- Membership at another level after the exchange. -/
theorem mem_other {j : ZMod n} (hj : j ≠ k) (hj' : j ≠ k + 1) (p : Point n) :
    (p ∈ (R.swapLevels k h.apart).levelPts S.pts j ↔ p ∈ R.levelPts S.pts j) ∧
      (p ∈ R.levelPts S.pts j → ∀ b, (R.swapLevels k h.apart).Meets p b ↔ R.Meets p b) := by
  rcases p with x | ⟨s, l⟩
  · simp [Rim.meets_inl]
  · have e := fun (hl : (l : ZMod n) = j) (x : ℤ) => shiftLevel_le_iff hj hj' hl x
    constructor
    · simp only [Rim.inr_mem_levelPts, Rim.swapLevels]
      exact and_congr_left fun hl => and_congr (e hl _).1 (e hl _).2.1
    · intro hp b
      have hl := ((R.inr_mem_levelPts S.pts j).1 hp).2
      cases b <;> simp only [Rim.Meets, cond_false, cond_true, Rim.isStart_inr, Rim.isEnd_inr,
        Rim.swapLevels] <;> exact not_congr (e hl _).2.2

/-- Points of the first level met before it after the exchange, and those met after the second. -/
theorem outer_iff [NeZero n] (p : Point n) :
    (p ∈ (R.swapLevels k h.apart).levelPts S.pts k ∧ (R.swapLevels k h.apart).Meets p false ↔
        p ∈ R.levelPts S.pts k ∧ R.Meets p false) ∧
      (p ∈ (R.swapLevels k h.apart).levelPts S.pts (k + 1) ∧
          (R.swapLevels k h.apart).Meets p true ↔
        p ∈ R.levelPts S.pts (k + 1) ∧ R.Meets p true) := by
  have hk := R.add_one_ne k
  rw [h.mem_first, h.mem_second]
  rcases p with x | ⟨s, l⟩
  · constructor <;> split <;> simp [Rim.meets_inl]
  have hinv := shiftLevel_shiftLevel k hk
  have hsh : ∀ x : ℤ, (l = shiftLevel k x ↔ shiftLevel k l = x) := fun x =>
    ⟨fun e => by rw [e, hinv], fun e => by rw [← e, hinv]⟩
  constructor
  · by_cases hl : (l : ZMod n) = k
    swap
    · split <;> simp [hl]
    have hs' : shiftLevel k l = l + 1 := if_pos hl
    simp only [Rim.Meets, cond_false, Rim.isStart_inr, Rim.swapLevels, hsh, hs']
    split <;> rename_i hs
    · rw [R.side_inr] at hs
      have : l + 1 ≠ R.lo s := fun e => by
        have := h.side_second s (Or.inl (by rw [← e, Int.cast_add, hl, Int.cast_one]))
        rw [hs] at this
        simp at this
      tauto
    · constructor
      · rintro ⟨h₁, h₂⟩
        have h₃ := (R.prev_mem_iff S.pts (k + 1) (next (.inr (s, l)))).2
          ⟨h₁, by simpa [Rim.Meets] using h₂⟩
        rw [add_sub_cancel_right, symm_apply_apply] at h₃
        refine ⟨h₃.1, fun e => hs ?_⟩
        rw [R.side_inr]
        exact h.side_first s (Or.inl (e ▸ hl))
      · rintro ⟨h₁, -⟩
        have h₃ := (R.next_mem_iff S.pts k (.inr (s, l))).2 ⟨h₁, by_contra fun e => hs
          (h.side_of_first h₁ fun g => e (g true))⟩
        exact ⟨h₃.1, by simpa [Rim.Meets] using h₃.2⟩
  · by_cases hl : (l : ZMod n) = k + 1
    swap
    · split <;> simp [hl, sub_eq_iff_eq_add]
    have hl' : ((l - 1 : ℤ) : ZMod n) = k := by push_cast [hl]; ring
    have hs' : shiftLevel k l = l - 1 := by
      rw [shiftLevel, if_neg (by rw [hl]; exact hk), if_pos hl]
    simp only [Rim.Meets, cond_true, Rim.isEnd_inr, Rim.swapLevels, hsh, hs']
    split <;> rename_i hs
    · constructor
      · rintro ⟨h₁, h₂⟩
        have h₃ := (R.next_mem_iff S.pts k (next.symm (.inr (s, l)))).2
          ⟨h₁, by simpa [Rim.Meets] using h₂⟩
        rw [apply_symm_apply] at h₃
        refine ⟨h₃.1, fun e => ?_⟩
        have := h.side_of_second h₃.1 fun g => (by simpa [Rim.Meets] using g true : ¬ l = R.hi s) e
        rw [hs] at this
        simp at this
      · rintro ⟨h₁, -⟩
        have hm : R.Meets (.inr (s, l)) false := by_contra fun e => by
          have := h.side_of_second h₁ fun g => e (g false)
          rw [hs] at this
          simp at this
        have h₃ := (R.prev_mem_iff S.pts (k + 1) (.inr (s, l))).2 ⟨h₁, hm⟩
        rw [add_sub_cancel_right] at h₃
        exact ⟨h₃.1, by simpa [Rim.Meets] using h₃.2⟩
    · rw [R.side_inr] at hs
      have : l - 1 ≠ R.hi s := fun e => hs (h.side_first s (Or.inr (e ▸ hl')))
      tauto

/-- The pairing at the first level after the exchange, in the two cases. -/
theorem swapMate_first [NeZero n] {p : Point n}
    (hp : p ∈ (R.swapLevels k h.apart).levelPts S.pts k) :
    (R.side (.inl u) (.inl v) p = α ∧ p ∈ R.levelPts S.pts k ∧ R.Meets p false ∧
        S.swapMate k u v α k p = S.mate k p) ∨
      (R.side (.inl u) (.inl v) p ≠ α ∧ next p ∈ R.levelPts S.pts (k + 1) ∧
        S.swapMate k u v α k p = next.symm (S.mate (k + 1) (next p))) := by
  rw [h.mem_first] at hp
  by_cases hs : R.side (.inl u) (.inl v) p = α
  · rw [if_pos hs] at hp
    exact Or.inl ⟨hs, hp.1, hp.2, by simp [swapMate, hs]⟩
  · rw [if_neg hs] at hp
    exact Or.inr ⟨hs, hp, by simp [swapMate, hs]⟩

/-- The pairing at the second level after the exchange, in the two cases. -/
theorem swapMate_second [NeZero n] {p : Point n}
    (hp : p ∈ (R.swapLevels k h.apart).levelPts S.pts (k + 1)) :
    (R.side (.inl u) (.inl v) p = α ∧ next.symm p ∈ R.levelPts S.pts k ∧
        S.swapMate k u v α (k + 1) p = next (S.mate k (next.symm p))) ∨
      (R.side (.inl u) (.inl v) p ≠ α ∧ p ∈ R.levelPts S.pts (k + 1) ∧ R.Meets p true ∧
        S.swapMate k u v α (k + 1) p = S.mate (k + 1) p) := by
  have hk := R.add_one_ne k
  rw [h.mem_second] at hp
  by_cases hs : R.side (.inl u) (.inl v) p = α
  · rw [if_pos hs] at hp
    exact Or.inl ⟨hs, hp, by simp [swapMate, hs, hk]⟩
  · rw [if_neg hs] at hp
    exact Or.inr ⟨hs, hp.1, hp.2, by simp [swapMate, hs, hk]⟩

/-- The chord stays at both levels. -/
theorem swapMate_chord {j : ZMod n} (hj : j = k ∨ j = k + 1) :
    S.swapMate k u v α j (.inl u) = .inl v ∧ S.swapMate k u v α j (.inl v) = .inl u := by
  obtain ⟨e₁, e₂⟩ := h.mate_swap
  unfold swapMate
  rcases hj with rfl | rfl <;>
    constructor <;> split_ifs <;>
      simp only [next_inl, next_symm_inl, h.mate_first, h.mate_second, e₁, e₂]

/-- After the exchange the pairing at the two levels keeps the sides and the other facts. -/
theorem swapMate_spec [NeZero n] {j : ZMod n} (hj : j = k ∨ j = k + 1) {p : Point n}
    (hp : p ∈ (R.swapLevels k h.apart).levelPts S.pts j) :
    S.swapMate k u v α j p ∈ (R.swapLevels k h.apart).levelPts S.pts j ∧
      S.swapMate k u v α j (S.swapMate k u v α j p) = p ∧ S.swapMate k u v α j p ≠ p ∧
      (p ≠ .inl u → p ≠ .inl v →
        R.side (.inl u) (.inl v) (S.swapMate k u v α j p) = R.side (.inl u) (.inl v) p ∧
          S.swapMate k u v α j p ≠ .inl u ∧ S.swapMate k u v α j p ≠ .inl v) := by
  have hk := R.add_one_ne k
  have huv : v ≠ u := by
    rintro rfl
    exact S.mate_ne k _ ((R.inl_mem_levelPts _ _).2 h.mem) h.mate_first
  obtain ⟨c₁, c₂⟩ := h.swapMate_chord hj
  by_cases hpu : p = .inl u
  · subst hpu
    rw [c₁]
    exact ⟨(Rim.inl_mem_levelPts ..).2 h.mem_right, c₂, by simp [huv], fun e => absurd rfl e⟩
  by_cases hpv : p = .inl v
  · subst hpv
    rw [c₂]
    exact ⟨(Rim.inl_mem_levelPts ..).2 h.mem, c₁, by simp [huv.symm], fun _ e => absurd rfl e⟩
  have hnn : ∀ {q : Point n}, q ≠ .inl u → q ≠ .inl v → (next q ≠ .inl u ∧ next q ≠ .inl v) ∧
      next.symm q ≠ .inl u ∧ next.symm q ≠ .inl v := fun {q} a b =>
    ⟨⟨fun e => a (next.injective (by rw [e, next_inl])),
      fun e => b (next.injective (by rw [e, next_inl]))⟩,
      fun e => a (next.symm.injective (by rw [e, next_symm_inl])),
      fun e => b (next.symm.injective (by rw [e, next_symm_inl]))⟩
  rcases hj with hj | hj <;> subst j
  · rcases h.swapMate_first hp with ⟨hs, hm, hf, e⟩ | ⟨hs, hm, e⟩
    · obtain ⟨s₁, s₂, s₃⟩ := h.side_mate_eq (Or.inl rfl) hm hpu hpv
      rw [e]
      refine ⟨(h.mem_first _).2 ?_, ?_, S.mate_ne _ _ hm, fun _ _ => ⟨s₁, s₂, s₃⟩⟩
      · rw [if_pos (s₁.trans hs)]
        exact ⟨S.mate_mem _ _ hm, (S.meets_mate_iff hm _).2 hf⟩
      · simp [swapMate, s₁.trans hs, S.mate_mate _ _ hm]
    · obtain ⟨s₁, s₂, s₃⟩ := h.side_mate_eq (Or.inr rfl) hm (hnn hpu hpv).1.1 (hnn hpu hpv).1.2
      rw [R.side_next_inl] at s₁
      have s₄ : R.side (.inl u) (.inl v) (next.symm (S.mate (k + 1) (next p))) ≠ α := by
        rw [R.side_next_symm_inl, s₁]; exact hs
      rw [e]
      refine ⟨(h.mem_first _).2 ?_, ?_, fun g => S.mate_ne _ _ hm ?_,
        fun _ _ => ⟨(R.side_next_symm_inl u v _).trans s₁, (hnn s₂ s₃).2⟩⟩
      · rw [if_neg s₄, apply_symm_apply]
        exact S.mate_mem _ _ hm
      · simp [swapMate, s₄, S.mate_mate _ _ hm]
      · simpa using congrArg next g
  · rcases h.swapMate_second hp with ⟨hs, hm, e⟩ | ⟨hs, hm, ht, e⟩
    · obtain ⟨s₁, s₂, s₃⟩ := h.side_mate_eq (Or.inl rfl) hm (hnn hpu hpv).2.1 (hnn hpu hpv).2.2
      rw [R.side_next_symm_inl] at s₁
      have s₄ : R.side (.inl u) (.inl v) (next (S.mate k (next.symm p))) = α := by
        rw [R.side_next_inl, s₁]; exact hs
      rw [e]
      refine ⟨(h.mem_second _).2 ?_, ?_, fun g => S.mate_ne _ _ hm ?_,
        fun _ _ => ⟨(R.side_next_inl u v _).trans s₁, (hnn s₂ s₃).1⟩⟩
      · rw [if_pos s₄, symm_apply_apply]
        exact S.mate_mem _ _ hm
      · simp [swapMate, hk, s₄, S.mate_mate _ _ hm]
      · simpa using congrArg next.symm g
    · obtain ⟨s₁, s₂, s₃⟩ := h.side_mate_eq (Or.inr rfl) hm hpu hpv
      rw [e]
      refine ⟨(h.mem_second _).2 ?_, ?_, S.mate_ne _ _ hm, fun _ _ => ⟨s₁, s₂, s₃⟩⟩
      · rw [if_neg (s₁.trans_ne hs)]
        exact ⟨S.mate_mem _ _ hm, (S.meets_mate_iff hm _).2 ht⟩
      · simp [swapMate, hk, s₁.trans_ne hs, S.mate_mate _ _ hm]

/-- After the exchange no chords of the two levels cross. -/
theorem side_swapMate [NeZero n] {j : ZMod n} (hj : j = k ∨ j = k + 1) {p q : Point n}
    (hp : p ∈ (R.swapLevels k h.apart).levelPts S.pts j)
    (hq : q ∈ (R.swapLevels k h.apart).levelPts S.pts j) (h₁ : q ≠ p)
    (h₂ : q ≠ S.swapMate k u v α j p) :
    R.side p (S.swapMate k u v α j p) (S.swapMate k u v α j q) =
      R.side p (S.swapMate k u v α j p) q := by
  obtain ⟨c₁, c₂⟩ := h.swapMate_chord hj
  obtain ⟨-, ip, -, sp⟩ := h.swapMate_spec hj hp
  obtain ⟨-, iq, -, sq⟩ := h.swapMate_spec hj hq
  set m := S.swapMate k u v α j
  by_cases hpu : p = .inl u
  · subst hpu
    rw [c₁] at h₂ ⊢
    exact (sq h₁ h₂).1
  by_cases hpv : p = .inl v
  · subst hpv
    rw [c₂] at h₂ ⊢
    rw [R.side_comm, R.side_comm (.inl v)]
    exact (sq h₂ h₁).1
  obtain ⟨sp₁, sp₂, sp₃⟩ := sp hpu hpv
  have hflip : R.side p (m p) (.inl u) = R.side p (m p) (.inl v) :=
    R.side_eq_side_swap hpu hpv sp₂ sp₃ sp₁.symm
  by_cases hqu : q = .inl u
  · subst hqu; rw [c₁]; exact hflip.symm
  by_cases hqv : q = .inl v
  · subst hqv; rw [c₂]; exact hflip
  obtain ⟨sq₁, sq₂, sq₃⟩ := sq hqu hqv
  have h₃ : m q ≠ p := fun e => h₂ (by rw [← e, iq])
  have h₄ : m q ≠ m p := fun e => h₁ (by rw [← iq, e, ip])
  by_cases hs : R.side (.inl u) (.inl v) q = R.side (.inl u) (.inl v) p
  swap
  · have hne : ∀ a : Bool, a ≠ R.side (.inl u) (.inl v) p → a = !R.side (.inl u) (.inl v) p := by
      intro a; cases a <;> cases R.side (.inl u) (.inl v) p <;> simp
    rw [R.side_eq_of_side rfl sp₁ (hne _ hs) hpu hpv sp₂ sp₃ hqu hqv h₁ h₂,
      R.side_eq_of_side rfl sp₁ (hne _ (sq₁.trans_ne hs)) hpu hpv sp₂ sp₃ sq₂ sq₃ h₃ h₄]
  rcases hj with hj | hj <;> subst j
  · rcases h.swapMate_first hp with ⟨a, hm, -, e⟩ | ⟨a, hm, e⟩ <;>
      rcases h.swapMate_first hq with ⟨b, hm', -, e'⟩ | ⟨b, hm', e'⟩
    · simp only [m, e, e'] at h₂ ⊢
      exact S.side_mate hm hm' h₁ h₂
    · exact absurd (hs.trans a) b
    · exact absurd (hs.symm.trans b) a
    · simp only [m, e, e'] at h₂ ⊢
      have := S.side_mate hm hm' (next.injective.ne h₁)
        fun g => h₂ (by rw [← g, symm_apply_apply])
      rw [← R.side_next_symm, ← R.side_next_symm (u := next p) (q := next q)] at this
      simpa using this
  · rcases h.swapMate_second hp with ⟨a, hm, e⟩ | ⟨a, hm, -, e⟩ <;>
      rcases h.swapMate_second hq with ⟨b, hm', e'⟩ | ⟨b, hm', -, e'⟩
    · simp only [m, e, e'] at h₂ ⊢
      have := S.side_mate hm hm' (next.symm.injective.ne h₁)
        fun g => h₂ (by rw [← g, apply_symm_apply])
      rw [← R.side_next, ← R.side_next (u := next.symm p) (q := next.symm q)] at this
      simpa using this
    · exact absurd (hs.trans a) b
    · exact absurd (hs.symm.trans b) a
    · simp only [m, e, e'] at h₂ ⊢
      exact S.side_mate hm hm' h₁ h₂

/-- The sheet after the exchange. -/
@[reducible]
def commuted [NeZero n] : Sheet (R.swapLevels k h.apart) where
  pts := S.pts
  mate := S.swapMate k u v α
  mate_mem j p hp := by
    by_cases hj : j = k ∨ j = k + 1
    · exact (h.swapMate_spec hj hp).1
    · obtain ⟨a, b⟩ := not_or.1 hj
      rw [swapMate, if_neg a, if_neg b, (h.mem_other a b _).1]
      exact S.mate_mem j p ((h.mem_other a b p).1.1 hp)
  mate_mate j p hp := by
    by_cases hj : j = k ∨ j = k + 1
    · exact (h.swapMate_spec hj hp).2.1
    · obtain ⟨a, b⟩ := not_or.1 hj
      simp only [swapMate, if_neg a, if_neg b]
      exact S.mate_mate j p ((h.mem_other a b p).1.1 hp)
  mate_ne j p hp := by
    by_cases hj : j = k ∨ j = k + 1
    · exact (h.swapMate_spec hj hp).2.2.1
    · obtain ⟨a, b⟩ := not_or.1 hj
      rw [swapMate, if_neg a, if_neg b]
      exact S.mate_ne j p ((h.mem_other a b p).1.1 hp)
  noncrossing j p hp q hq h₁ h₂ := by
    by_cases hj : j = k ∨ j = k + 1
    · exact (R.swapLevels k h.apart).noncrossing_of_side (fun a ha => (h.swapMate_spec hj ha).2.1)
        (fun a ha b hb e₁ e₂ => h.side_swapMate hj ha hb e₁ e₂) hp hq h₁ h₂
    · obtain ⟨a, b⟩ := not_or.1 hj
      simp only [swapMate, if_neg a, if_neg b] at h₂ ⊢
      exact S.noncrossing j p ((h.mem_other a b p).1.1 hp) q ((h.mem_other a b q).1.1 hq) h₁ h₂
  mate_start s := by
    have hk := R.add_one_ne k
    have hst := S.mate_start s
    simp only [Rim.startPt, Rim.swapLevels] at hst ⊢
    have hlm := R.lo_loMate s
    have hσ := fun l => R.side_inr u v s l
    by_cases c₁ : (R.lo s : ZMod n) = k
    · have hs := h.side_first s (Or.inl c₁)
      have e : shiftLevel k (R.lo s) = R.lo s + 1 := if_pos c₁
      have e' : shiftLevel k (R.lo (R.loMate s)) = R.lo (R.loMate s) + 1 := if_pos (hlm.trans c₁)
      rw [e, e', Int.cast_add, c₁, Int.cast_one]
      rw [c₁] at hst
      simp [swapMate, hk, hσ, hs, hst]
    · by_cases c₂ : (R.lo s : ZMod n) = k + 1
      · have hs := h.side_second s (Or.inl c₂)
        have e : shiftLevel k (R.lo s) = R.lo s - 1 := by rw [shiftLevel, if_neg c₁, if_pos c₂]
        have e' : shiftLevel k (R.lo (R.loMate s)) = R.lo (R.loMate s) - 1 := by
          rw [shiftLevel, hlm, if_neg c₁, if_pos c₂]
        rw [e, e', Int.cast_sub, c₂, Int.cast_one, add_sub_cancel_right]
        rw [c₂] at hst
        simp [swapMate, hσ, hs, hst]
      · have e : shiftLevel k (R.lo s) = R.lo s := by rw [shiftLevel, if_neg c₁, if_neg c₂]
        have e' : shiftLevel k (R.lo (R.loMate s)) = R.lo (R.loMate s) := by
          rw [shiftLevel, hlm, if_neg c₁, if_neg c₂]
        rw [e, e', swapMate, if_neg c₁, if_neg c₂, hst]
  mate_end s := by
    have hk := R.add_one_ne k
    have hst := S.mate_end s
    simp only [Rim.endPt, Rim.swapLevels] at hst ⊢
    have hlm := R.hi_hiMate s
    have hσ := fun l => R.side_inr u v s l
    by_cases c₁ : (R.hi s : ZMod n) = k
    · have hs := h.side_first s (Or.inr c₁)
      have e : shiftLevel k (R.hi s) = R.hi s + 1 := if_pos c₁
      have e' : shiftLevel k (R.hi (R.hiMate s)) = R.hi (R.hiMate s) + 1 := if_pos (hlm.trans c₁)
      rw [e, e', Int.cast_add, c₁, Int.cast_one]
      rw [c₁] at hst
      simp [swapMate, hk, hσ, hs, hst]
    · by_cases c₂ : (R.hi s : ZMod n) = k + 1
      · have hs := h.side_second s (Or.inr c₂)
        have e : shiftLevel k (R.hi s) = R.hi s - 1 := by rw [shiftLevel, if_neg c₁, if_pos c₂]
        have e' : shiftLevel k (R.hi (R.hiMate s)) = R.hi (R.hiMate s) - 1 := by
          rw [shiftLevel, hlm, if_neg c₁, if_pos c₂]
        rw [e, e', Int.cast_sub, c₂, Int.cast_one, add_sub_cancel_right]
        rw [c₂] at hst
        simp [swapMate, hσ, hs, hst]
      · have e : shiftLevel k (R.hi s) = R.hi s := by rw [shiftLevel, if_neg c₁, if_neg c₂]
        have e' : shiftLevel k (R.hi (R.hiMate s)) = R.hi (R.hiMate s) := by
          rw [shiftLevel, hlm, if_neg c₁, if_neg c₂]
        rw [e, e', swapMate, if_neg c₁, if_neg c₂, hst]

/-- The slab between the two levels stays trivial. -/
theorem isTrivialSlab_commuted [NeZero n] : h.commuted.IsTrivialSlab k := by
  have hk := R.add_one_ne k
  intro p hp _
  show S.swapMate k u v α (k + 1) (next p) = next (S.swapMate k u v α k p)
  by_cases hs : R.side (.inl u) (.inl v) p = α <;> simp [swapMate, hk, hs, R.side_next_inl]

/-- Off the slab the two pairings agree, if the slab is trivial. -/
theorem swapMate_outer [NeZero n] (hT : S.IsTrivialSlab k) {j : ZMod n} {p : Point n}
    (hp : p ∈ R.levelPts S.pts j)
    (hf : j = k → R.Meets p false) (ht : j = k + 1 → R.Meets p true) :
    S.swapMate k u v α j p = S.mate j p := by
  have hk := R.add_one_ne k
  unfold swapMate
  by_cases e₁ : j = k
  · subst e₁
    rw [if_pos rfl]
    split
    · rfl
    · rename_i hs
      have hm : R.Meets p true := by_contra fun e => hs (h.side_of_first hp fun g => e (g true))
      rw [hT p hp hm, symm_apply_apply]
  · rw [if_neg e₁]
    by_cases e₂ : j = k + 1
    · subst e₂
      rw [if_pos rfl]
      split
      · rename_i hs
        have hm : R.Meets p false := by_contra fun e => by
          have := h.side_of_second hp fun g => e (g false)
          rw [hs] at this
          simp at this
        have hq := (R.prev_mem_iff S.pts (k + 1) p).2 ⟨hp, hm⟩
        rw [add_sub_cancel_right] at hq
        rw [← hT _ hq.1 hq.2, apply_symm_apply]
      · rfl
    · rw [if_neg e₂]

/-- The flags off the slab are the same before and after the exchange. -/
theorem mem_outer_iff [NeZero n] (x : ZMod n × Point n × Bool)
    (hx : ¬ (x.1 = k ∧ x.2.2 = true ∨ x.1 = k + 1 ∧ x.2.2 = false)) :
    (x.2.1 ∈ (R.swapLevels k h.apart).levelPts S.pts x.1 ∧
        (R.swapLevels k h.apart).Meets x.2.1 x.2.2) ↔
      (x.2.1 ∈ R.levelPts S.pts x.1 ∧ R.Meets x.2.1 x.2.2) := by
  obtain ⟨j, p, b⟩ := x
  simp only at hx ⊢
  by_cases e₁ : j = k
  · subst e₁
    cases b
    · exact (h.outer_iff p).1
    · simp at hx
  by_cases e₂ : j = k + 1
  · subst e₂
    cases b
    · simp at hx
    · exact (h.outer_iff p).2
  rw [(h.mem_other e₁ e₂ p).1]
  exact and_congr_right fun hp => (h.mem_other e₁ e₂ p).2 hp b

/-- **Flags less four times the polygons are the same before and after the exchange.** -/
theorem card_flag_add_commuted [NeZero n] (hT : S.IsTrivialSlab k) :
    Nat.card ((R.swapLevels k h.apart).Flag h.commuted.pts) +
        4 * numCircles S.changeEnd (R.changeSide S.pts) =
      Nat.card (R.Flag S.pts) +
        4 * numCircles h.commuted.changeEnd
          ((R.swapLevels k h.apart).changeSide h.commuted.pts) := by
  have e₁ := S.four_mul_numCircles_slab hT
  have e₂ := h.commuted.four_mul_numCircles_slab h.isTrivialSlab_commuted
  let e : {x // x ∈ ((R.swapLevels k h.apart).slabFlags h.commuted.pts k)ᶜ} ≃
      {x // x ∈ (R.slabFlags S.pts k)ᶜ} :=
    { toFun := fun x => ⟨⟨x.1.1, (h.mem_outer_iff x.1.1 x.2).1 x.1.2⟩, x.2⟩
      invFun := fun x => ⟨⟨x.1.1, (h.mem_outer_iff x.1.1 x.2).2 x.1.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hc := NormalSurfaces.numCircles_congr e
    (a := h.commuted.changeEnd.subtypePerm
      (NormalSurfaces.FlagMove.apply_mem_compl_iff (h.commuted.changeEnd_mem_slabFlags k)))
    (b := ((R.swapLevels k h.apart).changeSide h.commuted.pts).subtypePerm
      (NormalSurfaces.FlagMove.apply_mem_compl_iff
        ((R.swapLevels k h.apart).changeSide_mem_slabFlags h.commuted.pts k)))
    (a' := S.changeEnd.subtypePerm
      (NormalSurfaces.FlagMove.apply_mem_compl_iff (S.changeEnd_mem_slabFlags k)))
    (b' := (R.changeSide S.pts).subtypePerm
      (NormalSurfaces.FlagMove.apply_mem_compl_iff (R.changeSide_mem_slabFlags S.pts k)))
    (fun x => Subtype.ext (Subtype.ext (by
      obtain ⟨⟨⟨j, p, b⟩, hx⟩, hK⟩ := x
      obtain ⟨hp, hb⟩ := (h.mem_outer_iff _ hK).1 hx
      simp only [Set.mem_compl_iff, Rim.slabFlags, Set.mem_ofPred_eq, not_or, not_and,
        Bool.not_eq_true, Bool.not_eq_false] at hK
      show (j, S.swapMate k u v α j p, b) = (j, S.mate j p, b)
      rw [h.swapMate_outer hT hp (fun g => hK.1 g ▸ hb) fun g => hK.2 g ▸ hb])))
    fun x => rfl
  rw [Nat.card_congr e, hc] at e₂
  omega

/-- Every chord joins two points joined after the exchange. -/
theorem linksInto_commuted [NeZero n] (hT : S.IsTrivialSlab k) : S.LinksInto h.commuted := by
  have hk := R.add_one_ne k
  intro j p hp
  show ∃ k' p', _ ∧ _ ∧ pointClass (S.swapMate k u v α k' p') = _
  by_cases e₁ : j = k
  · subst e₁
    by_cases hs : R.side (.inl u) (.inl v) p = α
    · have hs' := (R.side_next_inl u v p).trans hs
      refine ⟨j + 1, next p, (h.mem_second _).2 (by rw [if_pos hs', symm_apply_apply]; exact hp),
        pointClass_next p, ?_⟩
      simp [swapMate, hk, hs', pointClass_next]
    · have hm : R.Meets p true := by_contra fun e => hs (h.side_of_first hp fun g => e (g true))
      have hq := (R.next_mem_iff S.pts j p).2 ⟨hp, hm⟩
      refine ⟨j, p, (h.mem_first _).2 (by rw [if_neg hs]; exact hq.1), rfl, ?_⟩
      simp [swapMate, hs, hT p hp hm]
  by_cases e₂ : j = k + 1
  · subst e₂
    by_cases hs : R.side (.inl u) (.inl v) p = α
    · have hm : R.Meets p false := by_contra fun e => by
        have := h.side_of_second hp fun g => e (g false)
        rw [hs] at this
        simp at this
      have hq := (R.prev_mem_iff S.pts (k + 1) p).2 ⟨hp, hm⟩
      rw [add_sub_cancel_right] at hq
      refine ⟨k + 1, p, (h.mem_second _).2 (by rw [if_pos hs]; exact hq.1), rfl, ?_⟩
      simp [swapMate, hk, hs, ← hT _ hq.1 hq.2]
    · have hs' : R.side (.inl u) (.inl v) (next.symm p) ≠ α :=
        (R.side_next_symm_inl u v p).trans_ne hs
      refine ⟨k, next.symm p, (h.mem_first _).2 (by rw [if_neg hs', apply_symm_apply]; exact hp),
        pointClass_next_symm p, ?_⟩
      simp [swapMate, hs', pointClass_next_symm]
  exact ⟨j, p, (h.mem_other e₁ e₂ p).1.2 hp, rfl, by simp [swapMate, e₁, e₂]⟩

/-- Every chord after the exchange joins two points joined before. -/
theorem commuted_linksInto [NeZero n] : h.commuted.LinksInto S := by
  intro j p hp
  show ∃ k' p', _ ∧ _ ∧ _ = pointClass (S.swapMate k u v α j p)
  by_cases e₁ : j = k
  · subst e₁
    rcases h.swapMate_first hp with ⟨-, hm, -, e⟩ | ⟨-, hm, e⟩ <;> rw [e]
    · exact ⟨j, p, hm, rfl, rfl⟩
    · exact ⟨j + 1, next p, hm, pointClass_next p, (pointClass_next_symm _).symm⟩
  by_cases e₂ : j = k + 1
  · subst e₂
    rcases h.swapMate_second hp with ⟨-, hm, e⟩ | ⟨-, hm, -, e⟩ <;> rw [e]
    · exact ⟨k, next.symm p, hm, pointClass_next_symm p, (pointClass_next _).symm⟩
    · exact ⟨k + 1, p, hm, rfl, rfl⟩
  exact ⟨j, p, (h.mem_other e₁ e₂ p).1.1 hp, rfl, by simp [swapMate, e₁, e₂]⟩

/-- **The levels are exchanged**, keeping the points, the other levels and the chord. -/
theorem exists_commute [NeZero n] (hS : S.IsSpherical) :
    ∃ S' : Sheet (R.swapLevels k h.apart), S'.pts = S.pts ∧ S'.IsSpherical ∧
      S'.mate k (.inl u) = .inl v ∧ S'.mate (k + 1) (.inl u) = .inl v ∧
      ∀ j, j ≠ k → j ≠ k + 1 → S'.mate j = S.mate j := by
  obtain ⟨T, hpts, hTS, hsplit, hT, hlev⟩ := h.exists_trivialSlab hS
  refine ⟨hsplit.commuted, hpts, ?_, (hsplit.swapMate_chord (Or.inl rfl)).1,
    (hsplit.swapMate_chord (Or.inr rfl)).1, fun j a b => ?_⟩
  · exact isSpherical_of_linksInto (S := T) (S' := hsplit.commuted) rfl
      (hsplit.linksInto_commuted hT) hsplit.commuted_linksInto
      (hsplit.card_flag_add_commuted hT) hTS
  · funext p
    simp [swapMate, a, b, hlev j a b]

end Split

end Sheet

end LowDimensionalTopology.Matching
