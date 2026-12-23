/-
Copying the chords of a neighbouring level on one side of a chord.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Band

/-!
# Copying a side of a chord from the neighbouring level

A chord of the level after (or before) a level is carried to that level, and one of its sides holds
no start and no stop there.  Innermost first, bands beside the chords of the neighbouring level make
the chords on this side those of the neighbouring level, and spheres and discs stay so.

## Main definitions

* `LowDimensionalTopology.Matching.Sheet.acrossMate`: the pairing of the neighbouring level, carried over.
* `LowDimensionalTopology.Matching.Sheet.Sheltered`: no start and no stop on one side of a carried chord.

## Main results

* `LowDimensionalTopology.Matching.Sheet.exists_copy`: the sheet after the bands.
* `LowDimensionalTopology.Matching.Sheet.exists_copy_chord`: the carried chord itself is copied as well.
-/

namespace LowDimensionalTopology.Matching

open Equiv FlagSurface NormalSurfaces.Knottedness

variable {n : ℕ}

namespace Rim

variable (R : Rim n)

/-- If two points are on one side of a pair and a third is on the other, then the two do not
separate the third from the pair. -/
theorem side_eq_of_side {u v a b q : Point n} {β : Bool} (ha : R.side u v a = β)
    (hb : R.side u v b = β) (hq : R.side u v q = !β) (hau : a ≠ u) (hav : a ≠ v) (hbu : b ≠ u)
    (hbv : b ≠ v) (hqu : q ≠ u) (hqv : q ≠ v) (hqa : q ≠ a) (hqb : q ≠ b) :
    R.side a b q = R.side a b u := by
  have h₁ := R.key_injective.ne hau
  have h₂ := R.key_injective.ne hbu
  have h₃ := R.key_injective.ne hav
  have h₄ := R.key_injective.ne hbv
  have h₅ := R.key_injective.ne hqu
  have h₆ := R.key_injective.ne hqv
  have h₇ := R.key_injective.ne hqa
  have h₈ := R.key_injective.ne hqb
  simp only [side] at ha hb hq ⊢
  grind

/-- Going on one level keeps the sides. -/
theorem side_next (u v q : Point n) : R.side (next u) (next v) (next q) = R.side u v q := by
  simp only [side, key_next_lt_iff]

/-- Going back one level keeps the sides. -/
theorem side_next_symm (u v q : Point n) :
    R.side (next.symm u) (next.symm v) (next.symm q) = R.side u v q := by
  rw [← R.side_next, apply_symm_apply, apply_symm_apply, apply_symm_apply]

end Rim

namespace Sheet

variable {R : Rim n} (S : Sheet R)

/-- The pairing of the level after (`t`) or before, carried to the level. -/
def acrossMate (k : ZMod n) (t : Bool) (p : Point n) : Point n :=
  if t then next.symm (S.mate (k + 1) (next p)) else next (S.mate (k - 1) (next.symm p))

variable {S} {k : ZMod n} {t : Bool} {p q : Point n}

/-- The carried chord at a point met on that side ends at such a point. -/
theorem acrossMate_spec (hp : p ∈ R.levelPts S.pts k) (hpt : R.Meets p t) :
    (S.acrossMate k t p ∈ R.levelPts S.pts k ∧ R.Meets (S.acrossMate k t p) t) ∧
      S.acrossMate k t (S.acrossMate k t p) = p ∧ S.acrossMate k t p ≠ p := by
  cases t
  · obtain ⟨hm, hf⟩ := (R.prev_mem_iff S.pts k p).2 ⟨hp, hpt⟩
    have h₁ := (R.next_mem_iff S.pts (k - 1) (S.mate (k - 1) (next.symm p))).2
      ⟨S.mate_mem _ _ hm, (S.meets_mate_iff hm _).2 hf⟩
    rw [sub_add_cancel] at h₁
    refine ⟨h₁, ?_, fun e => S.mate_ne _ _ hm ?_⟩
    · simp [acrossMate, S.mate_mate _ _ hm]
    · simpa [acrossMate] using congrArg next.symm e
  · obtain ⟨hm, hf⟩ := (R.next_mem_iff S.pts k p).2 ⟨hp, hpt⟩
    have h₁ := (R.prev_mem_iff S.pts (k + 1) (S.mate (k + 1) (next p))).2
      ⟨S.mate_mem _ _ hm, (S.meets_mate_iff hm _).2 hf⟩
    rw [add_sub_cancel_right] at h₁
    refine ⟨h₁, ?_, fun e => S.mate_ne _ _ hm ?_⟩
    · simp [acrossMate, S.mate_mate _ _ hm]
    · simpa [acrossMate] using congrArg next e

/-- The carried chords do not separate one another. -/
theorem side_acrossMate (hp : p ∈ R.levelPts S.pts k) (hpt : R.Meets p t)
    (hq : q ∈ R.levelPts S.pts k) (hqt : R.Meets q t) (h₁ : q ≠ p) (h₂ : q ≠ S.acrossMate k t p) :
    R.side p (S.acrossMate k t p) (S.acrossMate k t q) = R.side p (S.acrossMate k t p) q := by
  cases t
  · have := S.side_mate ((R.prev_mem_iff S.pts k p).2 ⟨hp, hpt⟩).1
      ((R.prev_mem_iff S.pts k q).2 ⟨hq, hqt⟩).1 (next.symm.injective.ne h₁)
      (fun e => h₂ (by simp only [acrossMate, Bool.false_eq_true, if_false, ← e, apply_symm_apply]))
    rw [← R.side_next, ← R.side_next (u := next.symm p) (q := next.symm q)] at this
    simpa [acrossMate] using this
  · have := S.side_mate ((R.next_mem_iff S.pts k p).2 ⟨hp, hpt⟩).1
      ((R.next_mem_iff S.pts k q).2 ⟨hq, hqt⟩).1 (next.injective.ne h₁)
      (fun e => h₂ (by simp only [acrossMate, if_true, ← e, symm_apply_apply]))
    rw [← R.side_next_symm, ← R.side_next_symm (u := next p) (q := next q)] at this
    simpa [acrossMate] using this

/-- The carried chord is a chord beside the band. -/
theorem changeEnd_changeSide_acrossMate {φ ψ : R.Flag S.pts} (hφ : φ.1 = (k, p, t))
    (hψ : ψ.1 = (k, S.acrossMate k t p, t)) :
    S.changeEnd (R.changeSide S.pts φ) = R.changeSide S.pts ψ := by
  refine Subtype.ext ?_
  cases t <;> simp [changeEnd_val, Rim.changeSide_val, hφ, hψ, Rim.stepFlag, acrossMate]

variable (S) in
/-- A chord from `u` is carried to the level, and every point of the level on its side `β` is met
on both sides. -/
structure Sheltered (k : ZMod n) (t : Bool) (u v : Point n) (β : Bool) : Prop where
  /-- The end is on the level. -/
  mem : u ∈ R.levelPts S.pts k
  /-- The end is met on that side. -/
  meets : R.Meets u t
  /-- The other end. -/
  eq : S.acrossMate k t u = v
  /-- The side holds no start and no stop. -/
  free : ∀ q ∈ R.levelPts S.pts k, q ≠ u → q ≠ v → R.side u v q = β → ∀ b, R.Meets q b

variable (S) in
/-- The points of the side. -/
def sidePts (k : ZMod n) (u v : Point n) (β : Bool) : Finset (Point n) :=
  (R.levelPts S.pts k).filter fun q => q ≠ u ∧ q ≠ v ∧ R.side u v q = β

variable {u v : Point n} {β : Bool}

/-- The side of a carried chord is closed under the carried pairing. -/
theorem Sheltered.acrossMate_mem (h : S.Sheltered k t u v β) (hp : p ∈ S.sidePts k u v β) :
    S.acrossMate k t p ∈ S.sidePts k u v β := by
  simp only [sidePts, Finset.mem_filter] at hp ⊢
  obtain ⟨hpm, hpu, hpv, hps⟩ := hp
  have hpt := h.free p hpm hpu hpv hps t
  obtain ⟨⟨ham, hat⟩, haa, -⟩ := acrossMate_spec hpm hpt
  obtain ⟨-, huu, -⟩ := acrossMate_spec h.mem h.meets
  refine ⟨ham, fun e => hpv ?_, fun e => hpu ?_, ?_⟩
  · rw [← haa, e, h.eq]
  · rw [← haa, e, ← h.eq, huu]
  · have := side_acrossMate h.mem h.meets hpm hpt hpu (h.eq.symm ▸ hpv)
    rw [h.eq] at this
    rw [this, hps]

/-- **Copying a side.**  Bands make the pairing on the side that of the neighbouring level.  The
other levels, and the chords away from the side, stay. -/
theorem exists_copy [NeZero n] (hS : S.IsSpherical) (h : S.Sheltered k t u v β) :
    ∃ S' : Sheet R, S'.pts = S.pts ∧ S'.IsSpherical ∧ (∀ k', k' ≠ k → S'.mate k' = S.mate k') ∧
      (∀ p ∈ S.sidePts k u v β, S'.mate k p = S.acrossMate k t p) ∧
      ∀ p ∈ R.levelPts S.pts k, p ∉ S.sidePts k u v β → S.mate k p ∉ S.sidePts k u v β →
        S'.mate k p = S.mate k p := by
  classical
  induction hd : ((S.sidePts k u v β).filter fun p => S.mate k p ≠ S.acrossMate k t p).card
    using Nat.strong_induction_on generalizing S with
  | _ d ih =>
  set bad := (S.sidePts k u v β).filter fun p => S.mate k p ≠ S.acrossMate k t p with hbad
  rcases bad.eq_empty_or_nonempty with he | hne
  · refine ⟨S, rfl, hS, fun _ _ => rfl, fun p hp => ?_, fun _ _ _ _ => rfl⟩
    by_contra hne
    exact Finset.notMem_empty p (he ▸ Finset.mem_filter.2 ⟨hp, hne⟩)
  -- an innermost carried chord that is missing
  let inner : Point n → Finset (Point n) := fun a =>
    (R.levelPts S.pts k).filter fun q => q ≠ a ∧ q ≠ S.acrossMate k t a ∧
      R.side a (S.acrossMate k t a) q ≠ R.side a (S.acrossMate k t a) u
  obtain ⟨a, ha, hmin⟩ := bad.exists_min_image (fun a => (inner a).card) hne
  obtain ⟨ha', hab⟩ := Finset.mem_filter.1 ha
  set b := S.acrossMate k t a with hb
  have hb' : b ∈ S.sidePts k u v β := h.acrossMate_mem ha'
  have mem : ∀ {q}, q ∈ S.sidePts k u v β →
      q ∈ R.levelPts S.pts k ∧ q ≠ u ∧ q ≠ v ∧ R.side u v q = β := fun {q} hq => by
    simpa [sidePts] using hq
  have mt : ∀ {q}, q ∈ S.sidePts k u v β → ∀ s, R.Meets q s := fun {q} hq =>
    h.free q (mem hq).1 (mem hq).2.1 (mem hq).2.2.1 (mem hq).2.2.2
  obtain ⟨ham, hau, hav, has⟩ := mem ha'
  obtain ⟨hbm, hbu, hbv, hbs⟩ := mem hb'
  have hba : S.acrossMate k t b = a := (acrossMate_spec ham (mt ha' t)).2.1
  have hne_ab : b ≠ a := (acrossMate_spec ham (mt ha' t)).2.2
  -- the points inside are paired as carried
  have hin : ∀ q ∈ inner a, q ∈ S.sidePts k u v β ∧ S.mate k q = S.acrossMate k t q ∧
      S.acrossMate k t q ∈ inner a := by
    intro q hq
    obtain ⟨hqm, hqa, hqb, hqs⟩ := Finset.mem_filter.1 hq
    have hqu : q ≠ u := by rintro rfl; exact hqs rfl
    have hqv : q ≠ v := by
      rintro rfl
      have := side_acrossMate ham (mt ha' t) h.mem h.meets hau.symm hbu.symm
      rw [h.eq] at this
      exact hqs this
    have hside : R.side u v q = β := by
      by_contra hne
      exact hqs (R.side_eq_of_side has hbs (by revert hne; cases β <;> simp) hau hav hbu hbv hqu hqv
        hqa hqb)
    have hq' : q ∈ S.sidePts k u v β := by simp [sidePts, hqm, hqu, hqv, hside]
    obtain ⟨⟨hcm, -⟩, hcc, hcne⟩ := acrossMate_spec hqm (mt hq' t)
    have hc' := h.acrossMate_mem hq'
    have hcin : S.acrossMate k t q ∈ inner a := by
      refine Finset.mem_filter.2 ⟨hcm, fun e => hqb ?_, fun e => hqa ?_, ?_⟩
      · rw [← hcc, e]
      · rw [← hcc, e, hba]
      · rw [side_acrossMate ham (mt ha' t) hqm (mt hq' t) hqa hqb]; exact hqs
    refine ⟨hq', by_contra fun hqbad => ?_, hcin⟩
    have hlt : (inner q).card < (inner a).card := by
      refine Finset.card_lt_card ⟨fun r hr => ?_, fun hsub =>
        (Finset.mem_filter.1 (hsub hq)).2.1 rfl⟩
      obtain ⟨hrm, hrq, hrc, hrs⟩ := Finset.mem_filter.1 hr
      obtain ⟨-, hca, hcb, hcs⟩ := Finset.mem_filter.1 hcin
      by_cases hra : r = a ∨ r = b
      · exfalso
        have key : R.side q (S.acrossMate k t q) a = R.side q (S.acrossMate k t q) b :=
          (side_acrossMate hqm (mt hq' t) ham (mt ha' t) hqa.symm hca.symm).symm
        have hu : R.side q (S.acrossMate k t q) u = R.side q (S.acrossMate k t q) a := by
          refine R.side_eq_of_side (β := !R.side a b u) ?_ ?_ ?_ hqa hqb hca hcb hau.symm hbu.symm
            hqu.symm (mem hc').2.1.symm
          · revert hqs; cases R.side a b q <;> cases R.side a b u <;> simp
          · revert hcs; cases R.side a b (S.acrossMate k t q) <;> cases R.side a b u <;> simp
          · simp [hb]
        rcases hra with rfl | rfl
        · exact hrs hu.symm
        · exact hrs (key.symm.trans hu.symm)
      obtain ⟨hra, hrb⟩ := not_or.1 hra
      refine Finset.mem_filter.2 ⟨hrm, hra, hrb, fun e => hrs ?_⟩
      have hr' : R.side q (S.acrossMate k t q) r = R.side q (S.acrossMate k t q) a := by
        refine R.side_eq_of_side (β := !R.side a b u) ?_ ?_ ?_ hqa hqb hca hcb hra hrb hrq hrc
        · revert hqs; cases R.side a b q <;> cases R.side a b u <;> simp
        · revert hcs; cases R.side a b (S.acrossMate k t q) <;> cases R.side a b u <;> simp
        · simp [e, hb]
      have hu : R.side q (S.acrossMate k t q) u = R.side q (S.acrossMate k t q) a := by
        refine R.side_eq_of_side (β := !R.side a b u) ?_ ?_ ?_ hqa hqb hca hcb hau.symm hbu.symm
          hqu.symm (mem hc').2.1.symm
        · revert hqs; cases R.side a b q <;> cases R.side a b u <;> simp
        · revert hcs; cases R.side a b (S.acrossMate k t q) <;> cases R.side a b u <;> simp
        · simp [hb]
      rw [hr', hu]
    exact (hmin q (Finset.mem_filter.2 ⟨hq', hqbad⟩)).not_gt hlt
  -- no chord separates the two ends
  have hout : ∀ q ∈ R.levelPts S.pts k, q ≠ a → q ≠ b → q ∉ inner a →
      R.side a b q = R.side a b u := fun q hq hqa hqb hqi => by
    by_contra hne
    exact hqi (Finset.mem_filter.2 ⟨hq, hqa, hqb, hne⟩)
  have hmate_out : ∀ q ∈ R.levelPts S.pts k, q ∉ inner a → S.mate k q ∉ inner a :=
    fun q hq hqi hmi => hqi (by
      obtain ⟨-, e, hi⟩ := hin _ hmi
      rwa [← e, S.mate_mate k q hq] at hi)
  have hmb : S.mate k b ≠ a := fun e => hab (by rw [← e, S.mate_mate k b hbm])
  have ha_in : a ∉ inner a := fun e => (Finset.mem_filter.1 e).2.1 rfl
  have hb_in : b ∉ inner a := fun e => (Finset.mem_filter.1 e).2.2.1 rfl
  have hband : S.CanBand k a b := by
    refine ⟨ham, hbm, mt ha', mt hb', hne_ab.symm, hab, fun q hq h₁ h₂ h₃ h₄ => ?_, ?_⟩
    · have m₁ : S.mate k q ≠ a := fun e => h₃ (by rw [← e, S.mate_mate k q hq])
      have m₂ : S.mate k q ≠ b := fun e => h₄ (by rw [← e, S.mate_mate k q hq])
      by_cases hqi : q ∈ inner a
      · obtain ⟨hq', e, -⟩ := hin q hqi
        rw [e]
        exact side_acrossMate ham (mt ha' t) hq (mt hq' t) h₁ h₂
      · rw [hout q hq h₁ h₂ hqi, hout _ (S.mate_mem k q hq) m₁ m₂ (hmate_out q hq hqi)]
    · rw [hout _ (S.mate_mem k a ham) (S.mate_ne k a ham) hab (hmate_out a ham ha_in),
        hout _ (S.mate_mem k b hbm) hmb (S.mate_ne k b hbm) (hmate_out b hbm hb_in)]
  set T := S.band k a b hband with hT
  set φ : R.Flag S.pts := ⟨(k, a, t), ham, mt ha' t⟩
  set ψ : R.Flag S.pts := ⟨(k, b, t), hbm, mt hb' t⟩
  have hTS : T.IsSpherical := isSpherical_band hS hband (φ := φ) (ψ := ψ) rfl rfl
    (changeEnd_changeSide_acrossMate rfl rfl)
  have h2 : 2 ≤ n := by
    have := R.loMate_ne ⟨0, NeZero.pos n⟩
    by_contra hlt
    exact this (Fin.ext (by omega))
  have hk₁ : k + 1 ≠ k ∧ k - 1 ≠ k := by
    have : Fact (1 < n) := ⟨h2⟩
    exact ⟨by simp, by simp⟩
  have hacr : T.acrossMate k t = S.acrossMate k t := funext fun p => by
    cases t <;>
      simp [acrossMate, hT, CanBand.bandMate_of_ne (S := S) (k := k) (a := a) (b := b)
        (fun e => absurd e hk₁.1), CanBand.bandMate_of_ne (S := S) (k := k) (a := a) (b := b)
        (fun e => absurd e hk₁.2)]
  have hTsh : T.Sheltered k t u v β := ⟨h.mem, h.meets, hacr ▸ h.eq, h.free⟩
  have hside : T.sidePts k u v β = S.sidePts k u v β := rfl
  obtain ⟨v₁, v₂, v₃, v₄⟩ := hband.bandMate_apply
  have hgood : ∀ p ∈ R.levelPts S.pts k, p ≠ a → p ≠ b →
      S.mate k p = S.acrossMate k t p → p ∈ S.sidePts k u v β →
        T.mate k p = S.acrossMate k t p := by
    intro p hp hpa hpb e hp'
    rw [hT]
    show S.bandMate k a b k p = _
    rw [CanBand.bandMate_of_ne fun _ => ⟨hpa, hpb, ?_, ?_⟩, e]
    · rintro rfl
      rw [S.mate_mate k a ham] at e
      have := (acrossMate_spec (S.mate_mem k a ham) (mt hp' t)).2.1
      rw [← e] at this
      exact hab this.symm
    · rintro rfl
      rw [S.mate_mate k b hbm] at e
      have := (acrossMate_spec (S.mate_mem k b hbm) (mt hp' t)).2.1
      rw [← e, hba] at this
      exact hmb this.symm
  have hlt : ((T.sidePts k u v β).filter fun p => T.mate k p ≠ T.acrossMate k t p).card < d := by
    rw [← hd, hacr, hside]
    refine Finset.card_lt_card ⟨fun p hp => ?_, fun hsub => ?_⟩
    · obtain ⟨hp', hne⟩ := Finset.mem_filter.1 hp
      refine Finset.mem_filter.2 ⟨hp', fun e => hne ?_⟩
      by_cases hpa : p = a
      · subst hpa; exact v₁
      by_cases hpb : p = b
      · subst hpb; rw [hba]; exact v₂
      exact hgood p (mem hp').1 hpa hpb e hp'
    · exact (Finset.mem_filter.1 (hsub ha)).2 v₁
  obtain ⟨S', hpts, hsph, hlev, hcopy, hkeep⟩ := ih _ hlt hTS hTsh rfl
  refine ⟨S', hpts, hsph, fun k' hk' => (hlev k' hk').trans ?_, fun p hp => ?_,
    fun p hp hp₁ hp₂ => ?_⟩
  · exact funext fun p => CanBand.bandMate_of_ne fun e => absurd e hk'
  · rw [hcopy p hp, hacr]
  · have hne : p ≠ a ∧ p ≠ b ∧ p ≠ S.mate k a ∧ p ≠ S.mate k b := by
      refine ⟨fun e => hp₁ (e ▸ ha'), fun e => hp₁ (e ▸ hb'), fun e => hp₂ ?_, fun e => hp₂ ?_⟩
      · rw [e, S.mate_mate k a ham]; exact ha'
      · rw [e, S.mate_mate k b hbm]; exact hb'
    have e : T.mate k p = S.mate k p := CanBand.bandMate_of_ne fun _ => hne
    rw [hkeep p hp hp₁ (e ▸ hp₂), e]

/-- **Copying a side with its chord.**  If both ends are met on both sides, one more band copies the
carried chord too. -/
theorem exists_copy_chord [NeZero n] (hS : S.IsSpherical) (h : S.Sheltered k t u v β)
    (hu : ∀ b, R.Meets u b) (hv : ∀ b, R.Meets v b) :
    ∃ S' : Sheet R, S'.pts = S.pts ∧ S'.IsSpherical ∧ (∀ k', k' ≠ k → S'.mate k' = S.mate k') ∧
      S'.mate k u = v ∧ (∀ p ∈ S.sidePts k u v β, S'.mate k p = S.acrossMate k t p) ∧
      ∀ p ∈ R.levelPts S.pts k, p ∉ S.sidePts k u v β → p ≠ u → p ≠ v →
        S.mate k p ∉ S.sidePts k u v β → S.mate k p ≠ u → S.mate k p ≠ v →
          S'.mate k p = S.mate k p := by
  obtain ⟨T, hpts, hT, hlev, hcopy, hkeep⟩ := exists_copy hS h
  have hum : u ∈ R.levelPts T.pts k := hpts.symm ▸ h.mem
  obtain ⟨⟨hvm, -⟩, -, hne⟩ := acrossMate_spec h.mem h.meets
  rw [h.eq] at hvm hne
  have hvT : v ∈ R.levelPts T.pts k := hpts.symm ▸ hvm
  have hout : ∀ q ∈ R.levelPts T.pts k, q ∉ S.sidePts k u v β →
      T.mate k q ∉ S.sidePts k u v β := fun q hq hqs hm => hqs (by
    have := hcopy _ hm
    rw [T.mate_mate k q hq] at this
    rw [this]
    exact h.acrossMate_mem hm)
  by_cases huv : T.mate k u = v
  · exact ⟨T, hpts, hT, hlev, huv, hcopy,
      fun p hp hp₁ _ _ hp₂ _ _ => hkeep p hp hp₁ hp₂⟩
  have mem : ∀ {q}, q ∈ R.levelPts T.pts k → q ≠ u → q ≠ v → q ∉ S.sidePts k u v β →
      R.side u v q = !β := fun {q} hq h₁ h₂ h₃ => by
    rw [hpts] at hq
    simp only [sidePts, Finset.mem_filter, not_and] at h₃
    have := h₃ hq h₁ h₂
    revert this
    cases R.side u v q <;> cases β <;> simp
  have huS : u ∉ S.sidePts k u v β := by simp [sidePts]
  have hvS : v ∉ S.sidePts k u v β := by simp [sidePts]
  have hb : T.CanBand k u v := by
    refine ⟨hum, hvT, hu, hv, hne.symm, huv, fun q hq h₁ h₂ h₃ h₄ => ?_, ?_⟩
    · have m₁ : T.mate k q ≠ u := fun e => h₃ (by rw [← e, T.mate_mate k q hq])
      have m₂ : T.mate k q ≠ v := fun e => h₄ (by rw [← e, T.mate_mate k q hq])
      by_cases hqs : q ∈ S.sidePts k u v β
      · have := h.acrossMate_mem hqs
        rw [← hcopy q hqs] at this
        rw [(Finset.mem_filter.1 hqs).2.2.2, (Finset.mem_filter.1 this).2.2.2]
      · rw [mem hq h₁ h₂ hqs, mem (T.mate_mem k q hq) m₁ m₂ (hout q hq hqs)]
    · have hvu : T.mate k v ≠ u := fun e => huv (by rw [← e, T.mate_mate k v hvT])
      rw [mem (T.mate_mem k u hum) (T.mate_ne k u hum) huv (hout u hum huS),
        mem (T.mate_mem k v hvT) hvu (T.mate_ne k v hvT) (hout v hvT hvS)]
  set φ : R.Flag T.pts := ⟨(k, u, t), hum, hu t⟩
  set ψ : R.Flag T.pts := ⟨(k, v, t), hvT, hv t⟩
  have hk : k + 1 ≠ k ∧ k - 1 ≠ k := by
    have : Fact (1 < n) := ⟨by
      have := R.loMate_ne ⟨0, NeZero.pos n⟩
      by_contra hlt
      exact this (Fin.ext (by omega))⟩
    exact ⟨by simp, by simp⟩
  have hacr : T.acrossMate k t u = v := by
    rw [← h.eq]
    cases t <;> simp [acrossMate, hlev _ hk.1, hlev _ hk.2]
  refine ⟨T.band k u v hb, hpts, isSpherical_band hT hb (φ := φ) (ψ := ψ) rfl rfl
    (changeEnd_changeSide_acrossMate rfl (by rw [hacr])), fun k' hk' => ?_,
    hb.bandMate_apply.1, fun p hp => ?_, fun p hp hp₁ hpu hpv hp₂ hmu hmv => ?_⟩
  · exact (funext fun p => CanBand.bandMate_of_ne fun e => absurd e hk').trans (hlev k' hk')
  · show T.bandMate k u v k p = _
    obtain ⟨hpm, hpu, hpv, -⟩ := Finset.mem_filter.1 hp
    rw [CanBand.bandMate_of_ne fun _ => ⟨hpu, hpv, fun e => hout u hum huS (e ▸ hp),
      fun e => hout v hvT hvS (e ▸ hp)⟩, hcopy p hp]
  · show T.bandMate k u v k p = _
    have e := hkeep p hp hp₁ hp₂
    have hp' : p ∈ R.levelPts T.pts k := hpts.symm ▸ hp
    rw [CanBand.bandMate_of_ne fun _ => ⟨hpu, hpv, fun e' => hmu ?_, fun e' => hmv ?_⟩, e]
    · rw [← e, e', T.mate_mate k u hum]
    · rw [← e, e', T.mate_mate k v hvT]

end Sheet

end LowDimensionalTopology.Matching
