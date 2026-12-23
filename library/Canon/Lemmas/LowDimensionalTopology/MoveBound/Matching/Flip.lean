/-
A point with three partners gets two by exchanging levels and copying.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.CommuteGrid
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.EulerCount
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridMoves.MovesWithin
import Mathlib.Data.Nat.Find

/-!
# Three partners become two

An interior point has three partners, on three intervals of levels, and the chord to the middle one
separates the other two.  Exchanging levels of that interval, each exchange a commutation of the
grid diagram, puts first the arcs on the side of the partner that comes afterwards.  Then the chord
to the partner before the interval is copied over the first levels and the one to the partner after
it over the last ones, so only two partners remain.

## Main definitions

* `LowDimensionalTopology.Matching.Rim.HasEndOn`: a start or a stop of a level on one side of two points.

## Main results

* `LowDimensionalTopology.Matching.Sheet.exists_sorted`: the exchanges of levels.
* `LowDimensionalTopology.Matching.Sheet.exists_copy_run`: a chord copied over successive levels.
* `LowDimensionalTopology.Matching.Sheet.exists_two_partners`: the sheet with two partners.
-/

namespace LowDimensionalTopology.Matching

open Equiv Grid Grid.Diagram GridMoves Finset

variable {n : ℕ}

/-- Numbers below `n` have different residues. -/
theorem add_natCast_inj {k : ZMod n} {i j : ℕ} (hi : i < n) (hj : j < n)
    (h : k + (i : ZMod n) = k + j) : i = j := by
  have := congrArg ZMod.val (add_left_cancel h)
  rwa [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at this

/-- Two neighbouring summands replaced by smaller ones lower a sum. -/
theorem sum_lt_sum_of_exchange {f g : ℕ → ℕ} {i t : ℕ} (hit : i + 1 < t)
    (heq : ∀ j < t, j ≠ i → j ≠ i + 1 → f j = g j) (h₀ : f i = 0) (h₁ : f (i + 1) < g i) :
    ∑ j ∈ range t, f j < ∑ j ∈ range t, g j := by
  have hi : i ∈ range t := mem_range.2 (by omega)
  have hi' : i + 1 ∈ (range t).erase i := mem_erase.2 ⟨by omega, mem_range.2 hit⟩
  have hrest : ∑ j ∈ ((range t).erase i).erase (i + 1), f j =
      ∑ j ∈ ((range t).erase i).erase (i + 1), g j := sum_congr rfl fun j hj => heq j
    (mem_range.1 (mem_of_mem_erase (mem_of_mem_erase hj)))
    (ne_of_mem_erase (mem_of_mem_erase hj)) (ne_of_mem_erase hj)
  rw [← add_sum_erase _ f hi, ← add_sum_erase _ g hi, ← add_sum_erase _ f hi',
    ← add_sum_erase _ g hi']
  omega

namespace Rim

variable (R : Rim n)

/-- A start or a stop of the level `k` lies on the side `β` of two interior points. -/
def HasEndOn (k : ZMod n) (u v : Fin n × ℤ) (β : Bool) : Prop :=
  ∃ s, ((R.lo s : ZMod n) = k ∨ (R.hi s : ZMod n) = k) ∧
    R.side (.inl u) (.inl v) (.inr (s, 0)) = β

variable {R}

/-- Exchanging two levels exchanges their ends. -/
theorem hasEndOn_swapLevels {k : ZMod n} (h : R.Apart k) (j : ZMod n) (u v : Fin n × ℤ)
    (β : Bool) : (R.swapLevels k h).HasEndOn j u v β ↔
      R.HasEndOn (Equiv.swap k (k + 1) j) u v β := by
  refine exists_congr fun s => and_congr_left' ?_
  simp only [Rim.swapLevels, shiftLevel_cast, Equiv.swap_apply_eq_iff]

/-- Three points and a point across from the third: it lies with the second beside the pair of
the first and third. -/
theorem side_eq_of_side_ne {u v w q : Point n} (h : R.side u v q ≠ R.side u v w) (hvu : v ≠ u)
    (hwu : w ≠ u) (hwv : w ≠ v) (hqu : q ≠ u) (hqv : q ≠ v) (hqw : q ≠ w) :
    R.side u w q = R.side u w v := by
  have h₁ := R.key_injective.ne hvu
  have h₂ := R.key_injective.ne hwu
  have h₃ := R.key_injective.ne hwv
  have h₄ := R.key_injective.ne hqu
  have h₅ := R.key_injective.ne hqv
  have h₆ := R.key_injective.ne hqw
  simp only [side] at h ⊢
  grind

end Rim

namespace Sheet

variable {R : Rim n} {S : Sheet R}

/-- The ends of the arc of a level lie on one side of a chord of that level. -/
theorem side_eq_of_hasEndOn {k : ZMod n} {u v : Fin n × ℤ} {β : Bool} (hu : u ∈ S.pts)
    (huv : S.mate k (.inl u) = .inl v) (h : R.HasEndOn k u v β) {t : Fin n}
    (ht : (R.lo t : ZMod n) = k ∨ (R.hi t : ZMod n) = k) :
    R.side (.inl u) (.inl v) (.inr (t, 0)) = β := by
  obtain ⟨s, hs, hside⟩ := h
  replace hside := fun l => (R.side_inr u v s l).trans hside
  have hum := (R.inl_mem_levelPts S.pts k).2 hu
  rcases hs with hs | hs <;> rcases ht with ht | ht
  · rcases R.eq_or_eq_of_lo s t (ht.trans hs.symm) with rfl | rfl
    · rw [← R.side_inr u v t (R.lo t)]; exact hside _
    · have := S.side_mate hum (S.startPt_mem_iff.2 hs) (by simp [Rim.startPt])
        (by simp [Rim.startPt, huv])
      rw [huv, ← hs, S.mate_start] at this
      rw [← R.side_inr u v _ (R.lo (R.loMate s))]
      exact this.trans (hside _)
  · exact absurd (hs.trans ht.symm) (R.lo_ne_hi s t)
  · exact absurd (ht.trans hs.symm) (R.lo_ne_hi t s)
  · rcases R.eq_or_eq_of_hi s t (ht.trans hs.symm) with rfl | rfl
    · rw [← R.side_inr u v t (R.hi t)]; exact hside _
    · have := S.side_mate hum (S.endPt_mem_iff.2 hs) (by simp [Rim.endPt])
        (by simp [Rim.endPt, huv])
      rw [huv, ← hs, S.mate_end] at this
      rw [← R.side_inr u v _ (R.hi (R.hiMate s))]
      exact this.trans (hside _)

open Classical in
/-- **Sorting an interval of levels along a chord.**  Exchanges of successive levels, each a
commutation, leave first the levels without an end on the side `α` and then those without one on
the other side. -/
theorem exists_sorted [NeZero n] {u v : Fin n × ℤ} (α : Bool) {k₁ : ZMod n} {K : Fin n}
    (hK : ((K.val : ℕ) : ZMod n) = k₁) {t : ℕ} (ht : t ≤ n) {H : Diagram n} (hS : S.IsSpherical)
    (hu : u ∈ S.pts) (huv : ∀ i < t, S.mate (k₁ + i) (.inl u) = .inl v)
    (hR : R.IsRimOf (relabelRows H (finCycle K))) :
    ∃ (R' : Rim n) (S' : Sheet R') (H' : Diagram n) (s : ℕ),
      R'.IsRimOf (relabelRows H' (finCycle K)) ∧ CommutesWithin (n ^ 2) H H' ∧
      S'.pts = S.pts ∧ S'.IsSpherical ∧
      (∀ i < n, t ≤ i → S'.mate (k₁ + i) = S.mate (k₁ + i)) ∧ s ≤ t ∧
      (∀ i < s, ¬ R'.HasEndOn (k₁ + i) u v α) ∧
      ∀ i < t, s ≤ i → ¬ R'.HasEndOn (k₁ + i) u v (!α) := by
  let Φ : Rim n → ℕ := fun R =>
    ∑ i ∈ range t, if R.HasEndOn (k₁ + i) u v α then t - i else 0
  have hΦ : Φ R ≤ n ^ 2 := (sum_le_card_nsmul _ _ n fun i _ => by split <;> omega).trans (by
    simpa [sq] using Nat.mul_le_mul_right n ht)
  suffices key : ∀ (d : ℕ) {R : Rim n} (S : Sheet R) (H : Diagram n), Φ R = d → S.IsSpherical →
      u ∈ S.pts → (∀ i < t, S.mate (k₁ + i) (.inl u) = .inl v) →
      R.IsRimOf (relabelRows H (finCycle K)) →
      ∃ (R' : Rim n) (S' : Sheet R') (H' : Diagram n) (s : ℕ),
        R'.IsRimOf (relabelRows H' (finCycle K)) ∧ CommutesWithin d H H' ∧
        S'.pts = S.pts ∧ S'.IsSpherical ∧
        (∀ i < n, t ≤ i → S'.mate (k₁ + i) = S.mate (k₁ + i)) ∧ s ≤ t ∧
        (∀ i < s, ¬ R'.HasEndOn (k₁ + i) u v α) ∧
        ∀ i < t, s ≤ i → ¬ R'.HasEndOn (k₁ + i) u v (!α) by
    obtain ⟨R', S', H', s, h₁, h₂, h⟩ := key _ S H rfl hS hu huv hR
    exact ⟨R', S', H', s, h₁, h₂.mono hΦ, h⟩
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro R S H hd hS hu huv hR
    by_cases hpair : ∃ i, i + 1 < t ∧ R.HasEndOn (k₁ + i) u v α ∧
        ¬ R.HasEndOn (k₁ + ((i + 1 : ℕ) : ZMod n)) u v α
    swap
    · -- nothing is left to exchange
      push Not at hpair
      have hex : ∃ i, t ≤ i ∨ R.HasEndOn (k₁ + (i : ℕ)) u v α := ⟨t, Or.inl le_rfl⟩
      refine ⟨R, S, H, Nat.find hex, hR, .refl d H, rfl, hS, fun _ _ _ => rfl,
        Nat.find_min' hex (Or.inl le_rfl), fun i hi hE => Nat.find_min hex hi (Or.inr hE),
        fun i hi hsi hE => ?_⟩
      have hstep : ∀ j, Nat.find hex + j < t →
          R.HasEndOn (k₁ + ((Nat.find hex + j : ℕ) : ZMod n)) u v α := fun j => by
        induction j with
        | zero => exact fun h => (Nat.find_spec hex).resolve_left (by omega)
        | succ j ihj => exact fun h => hpair _ (by omega) (ihj (by omega))
      have hα := hstep (i - Nat.find hex) (by omega)
      rw [Nat.add_sub_cancel' hsi] at hα
      obtain ⟨s, hs, hβ⟩ := hE
      rw [side_eq_of_hasEndOn hu (huv i hi) hα hs] at hβ
      simp at hβ
    obtain ⟨i, hit, hi₀, hi₁⟩ := hpair
    have hk : k₁ + ((i + 1 : ℕ) : ZMod n) = k₁ + i + 1 := by push_cast; ring
    rw [hk] at hi₁
    have hsplit : S.Split (k₁ + i) u v α := ⟨hu, huv i (by omega), hk ▸ huv (i + 1) hit,
      fun s hs => side_eq_of_hasEndOn hu (huv i (by omega)) hi₀ hs,
      fun s hs => by
        have : R.side (.inl u) (.inl v) (.inr (s, 0)) ≠ α := fun e => hi₁ ⟨s, hs, e⟩
        revert this
        cases R.side (.inl u) (.inl v) (.inr (s, 0)) <;> cases α <;> simp⟩
    obtain ⟨S', H', hpts, hsph, hR', hcomm, hm, hm', hlev⟩ := hsplit.exists_commute_grid hS hR
      (i := (⟨i, by omega⟩ : Fin n)) (i' := ⟨i + 1, by omega⟩) rfl
      (by rw [hK]; exact add_comm _ _)
    have hoff : ∀ j < n, j ≠ i → j ≠ i + 1 →
        k₁ + (j : ZMod n) ≠ k₁ + i ∧ k₁ + (j : ZMod n) ≠ k₁ + i + 1 := fun j hj h₀ h₁ =>
      ⟨fun e => h₀ (add_natCast_inj hj (by omega) e),
        fun e => h₁ (add_natCast_inj hj (by omega) (e.trans hk.symm))⟩
    have huv' : ∀ j < t, S'.mate (k₁ + j) (.inl u) = .inl v := fun j hj => by
      by_cases h₀ : j = i
      · subst h₀; exact hm
      by_cases h₁ : j = i + 1
      · subst h₁; rw [hk]; exact hm'
      obtain ⟨a, b⟩ := hoff j (by omega) h₀ h₁
      rw [hlev _ a b]
      exact huv j hj
    -- the measure falls
    have hlt : Φ (R.swapLevels (k₁ + i) hsplit.apart) < d := by
      rw [← hd]
      refine sum_lt_sum_of_exchange hit (fun j hj h₀ h₁ => ?_) ?_ ?_
      · obtain ⟨a, b⟩ := hoff j (by omega) h₀ h₁
        simp only [Rim.hasEndOn_swapLevels, Equiv.swap_apply_of_ne_of_ne a b]
      · simp only [Rim.hasEndOn_swapLevels, Equiv.swap_apply_left, hi₁, if_false]
      · simp only [hk, Rim.hasEndOn_swapLevels, Equiv.swap_apply_right, hi₀, if_true]
        omega
    obtain ⟨R'', S'', H'', s, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
      ih _ hlt S' H' rfl hsph (hpts ▸ hu) huv' hR'
    refine ⟨R'', S'', H'', s, h₁, (CommutesWithin.step hcomm h₂).mono hlt, h₃.trans hpts, h₄,
      fun j hj htj => ?_, h₆⟩
    obtain ⟨a, b⟩ := hoff j hj (by omega) (by omega)
    rw [h₅ j hj htj, hlev _ a b]

/-- **One level gets the partner of a neighbouring one**, if its arc lies across from that partner
of a third point. -/
theorem exists_copy_partner [NeZero n] (hS : S.IsSpherical) {k : ZMod n} {b : Bool}
    {x v w : Fin n × ℤ} (hx : x ∈ S.pts) (hw : S.acrossMate k b (.inl x) = .inl w)
    (hvx : v ≠ x) (hwx : w ≠ x) (hwv : w ≠ v)
    (hk : ¬ R.HasEndOn k x v (R.side (.inl x) (.inl v) (.inl w))) :
    ∃ S' : Sheet R, S'.pts = S.pts ∧ S'.IsSpherical ∧ (∀ k', k' ≠ k → S'.mate k' = S.mate k') ∧
      S'.mate k (.inl x) = .inl w := by
  have hsh : S.Sheltered k b (.inl x) (.inl w) (!R.side (.inl x) (.inl w) (.inl v)) := by
    refine ⟨(R.inl_mem_levelPts _ _).2 hx, R.meets_inl _ _, hw, fun q hq hqu hqv hs b' => ?_⟩
    by_contra hb
    rcases q with y | ⟨s, l⟩
    · exact hb (R.meets_inl y b')
    have hl := ((R.inr_mem_levelPts S.pts k).1 hq).2
    have hend : (R.lo s : ZMod n) = k ∨ (R.hi s : ZMod n) = k := by
      cases b' <;> simp [Rim.Meets] at hb <;> subst hb
      exacts [Or.inl hl, Or.inr hl]
    rw [Rim.side_eq_of_side_ne (v := .inl v) (fun e => hk ⟨s, hend, by rw [← R.side_inr, e]⟩)
      (by simpa using hvx) (by simpa using hwx) (by simpa using hwv) hqu (by simp) hqv] at hs
    simp at hs
  obtain ⟨S', hpts, hsph, hlev, hmate, -⟩ :=
    exists_copy_chord hS hsh (R.meets_inl x) (R.meets_inl w)
  exact ⟨S', hpts, hsph, hlev, hmate⟩

/-- **A chord is copied over successive levels**, upwards or downwards from a level, while their
arcs lie across from it. -/
theorem exists_copy_run [NeZero n] (hS : S.IsSpherical) (b : Bool) {x v w : Fin n × ℤ}
    (hx : x ∈ S.pts) (hvx : v ≠ x) (hwx : w ≠ x) (hwv : w ≠ v) (f : ℕ → ZMod n) (s : ℕ)
    (hf : ∀ j, f j = if b then f (j + 1) + 1 else f (j + 1) - 1)
    (h₀ : S.mate (f 0) (.inl x) = .inl w)
    (hends : ∀ j < s, ¬ R.HasEndOn (f (j + 1)) x v (R.side (.inl x) (.inl v) (.inl w))) :
    ∃ S' : Sheet R, S'.pts = S.pts ∧ S'.IsSpherical ∧
      (∀ j ≤ s, S'.mate (f j) (.inl x) = .inl w) ∧
      ∀ l, (∀ j, 0 < j → j ≤ s → l ≠ f j) → S'.mate l = S.mate l := by
  induction s with
  | zero => exact ⟨S, rfl, hS, fun j hj => by rw [Nat.le_zero.1 hj, h₀], fun _ _ => rfl⟩
  | succ s ih =>
    obtain ⟨T, hpts, hT, hall, hkeep⟩ := ih fun j hj => hends j (by omega)
    have hacr : T.acrossMate (f (s + 1)) b (.inl x) = .inl w := by
      have := hf s
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at this <;>
        simp [acrossMate, ← this, hall s le_rfl]
    obtain ⟨S', h₁, h₂, h₃, h₄⟩ := exists_copy_partner hT (hpts ▸ hx) hacr hvx hwx hwv
      (hends s (by omega))
    refine ⟨S', h₁.trans hpts, h₂, fun j hj => ?_, fun l hl => ?_⟩
    · by_cases e : f j = f (s + 1)
      · rw [e, h₄]
      rw [h₃ _ e]
      rcases hj.eq_or_lt with rfl | hlt
      exacts [absurd rfl e, hall j (by omega)]
    · rw [h₃ l (hl (s + 1) (by omega) le_rfl), hkeep l fun j hj hjs => hl j hj (by omega)]

/-- **Three partners become two.**  A point has the partners `p`, `q`, `r` on three intervals of
levels, and the chord to the first separates the others.  After at most `n ^ 2` commutations and
two cyclic permutations of the grid diagram only `q` and `r` are its partners, and the levels
outside the first interval stay as they are. -/
theorem exists_two_partners [NeZero n] {G : Diagram n} (hR : R.IsRimOf G) (hS : S.IsSpherical)
    {x p q r : Fin n × ℤ} (hx : x ∈ S.pts) {k₁ : ZMod n} {t e : ℕ} (ht : 0 < t) (hte : t < e)
    (hen : e < n)
    (hmate : ∀ i < n, S.mate (k₁ + i) (.inl x) =
      if i < t then .inl p else if i < e then .inl q else .inl r)
    (hpx : p ≠ x) (hqx : q ≠ x) (hrx : r ≠ x) (hqp : q ≠ p) (hrp : r ≠ p)
    (hsep : R.side (.inl x) (.inl p) (.inl q) ≠ R.side (.inl x) (.inl p) (.inl r)) :
    ∃ (R' : Rim n) (G' : Diagram n) (S' : Sheet R'), R'.IsRimOf G' ∧ S'.pts = S.pts ∧
      S'.IsSpherical ∧ MovesWithin n (n ^ 2) 2 0 G G' ∧
      (∀ k, S'.mate k (.inl x) = .inl q ∨ S'.mate k (.inl x) = .inl r) ∧ S'.valence x < 4 ∧
      ∀ i < n, t ≤ i → S'.mate (k₁ + i) = S.mate (k₁ + i) := by
  set α := R.side (.inl x) (.inl p) (.inl r) with hα
  set K : Fin n := ⟨k₁.val, ZMod.val_lt k₁⟩
  have hK : ((K.val : ℕ) : ZMod n) = k₁ := ZMod.natCast_zmod_val k₁
  set H := relabelRows G (finCycle (-K))
  have hHG : relabelRows H (finCycle K) = G := by
    have : finCycle K * finCycle (-K) = 1 := Equiv.ext fun i => by simp [add_assoc]
    ext1 <;> simp [H, relabelRows, ← mul_assoc, this]
  have h0 : finCycle (0 : Fin n) = 1 := Equiv.ext fun i => by simp
  obtain ⟨R', T, H', s, hR', hcomm, hpts, hT, hkeep, hst, hfst, hsnd⟩ :=
    exists_sorted (u := x) (v := p) α hK (by omega : t ≤ n) hS hx
      (fun i hi => by rw [hmate i (by omega), if_pos hi]) (hHG ▸ hR)
  have hlast : k₁ + ((n - 1 : ℕ) : ZMod n) = k₁ - 1 := by
    rw [Nat.cast_sub (NeZero.pos n), ZMod.natCast_self, Nat.cast_one, zero_sub, sub_eq_add_neg]
  -- the partner before the interval upwards
  obtain ⟨T₁, hpts₁, hT₁, hall₁, hkeep₁⟩ := exists_copy_run hT false (x := x) (v := p) (w := r)
    (hpts.symm ▸ hx) hpx hrx hrp (fun j => k₁ + (j : ZMod n) - 1) s
    (fun j => by simp only [Bool.false_eq_true, if_false]; push_cast; ring)
    (by
      simp only [Nat.cast_zero, add_zero]
      rw [← hlast, hkeep _ (by omega) (by omega), hmate _ (by omega), if_neg (by omega),
        if_neg (by omega)])
    (fun j hj => by
      simp only [Nat.cast_add, Nat.cast_one, ← add_assoc, add_sub_cancel_right]
      exact hfst j hj)
  have hne : ∀ i < n, s ≤ i → ∀ j, 0 < j → j ≤ s →
      k₁ + (i : ZMod n) ≠ k₁ + (j : ZMod n) - 1 := fun i hi hsi j hj hjs h => by
    rw [add_sub_assoc, ← Nat.cast_one, ← Nat.cast_sub hj] at h
    have := add_natCast_inj hi (by omega) h
    omega
  -- the partner after the interval downwards
  have hqside : R.side (.inl x) (.inl p) (.inl q) = !α := by
    revert hsep
    cases R.side (.inl x) (.inl p) (.inl q) <;> cases α <;> simp
  obtain ⟨T₂, hpts₂, hT₂, hall₂, hkeep₂⟩ := exists_copy_run hT₁ true (x := x) (v := p) (w := q)
    (hpts₁.symm ▸ hpts.symm ▸ hx) hpx hqx hqp (fun j => k₁ + (t : ZMod n) - j) (t - s)
    (fun j => by simp only [if_true]; push_cast; ring)
    (by
      simp only [Nat.cast_zero, sub_zero]
      rw [hkeep₁ _ (hne t (by omega) hst), hkeep _ (by omega) le_rfl, hmate _ (by omega),
        if_neg (lt_irrefl t), if_pos hte])
    (fun j hj => by
      rw [add_sub_assoc, ← Nat.cast_sub (by omega : j + 1 ≤ t)]
      exact fun h => hsnd (t - (j + 1)) (by omega) (by omega) (hqside ▸ h))
  have hout : ∀ i < n, (i < s ∨ t ≤ i) → T₂.mate (k₁ + i) = T₁.mate (k₁ + i) := fun i hi hor =>
    hkeep₂ _ fun j hj hjs h => by
      rw [add_sub_assoc, ← Nat.cast_sub (by omega : j ≤ t)] at h
      have := add_natCast_inj hi (by omega) h
      omega
  have houter : ∀ i < n, t ≤ i → T₂.mate (k₁ + i) = S.mate (k₁ + i) := fun i hi hti => by
    rw [hout i hi (Or.inr hti), hkeep₁ _ (hne i hi (by omega)), hkeep i hi hti]
  have hval : ∀ i < n, T₂.mate (k₁ + i) (.inl x) =
      if s ≤ i ∧ i < e then .inl q else .inl r := fun i hi => by
    by_cases h₁ : i < s
    · have hz : k₁ + (((i + 1 : ℕ) : ZMod n)) - 1 = k₁ + (i : ZMod n) := by push_cast; ring
      rw [if_neg (by omega), hout i hi (Or.inl h₁), ← hz]
      exact hall₁ (i + 1) h₁
    by_cases h₂ : i < t
    · have hz : k₁ + (t : ZMod n) - ((t - i : ℕ) : ZMod n) = k₁ + (i : ZMod n) := by
        rw [Nat.cast_sub h₂.le]; ring
      rw [if_pos ⟨by omega, by omega⟩, ← hz]
      exact hall₂ (t - i) (by omega)
    rw [houter i hi (by omega), hmate i hi, if_neg h₂]
    exact if_congr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩ rfl rfl
  have hrep : ∀ k : ZMod n, k₁ + (((k - k₁).val : ℕ) : ZMod n) = k := fun k => by
    rw [ZMod.natCast_zmod_val, add_sub_cancel]
  refine ⟨R', relabelRows H' (finCycle K), T₂, hR', hpts₂.trans (hpts₁.trans hpts), hT₂, ?_,
    fun k => ?_, ?_, houter⟩
  · refine (((MovesWithin.of_isCyclicPermutation le_rfl (G' := H) ⟨-K, 0, ?_, ?_⟩).trans
      (MovesWithin.of_commutesWithin le_rfl hcomm)).trans
      (MovesWithin.of_isCyclicPermutation le_rfl ⟨K, 0, ?_, ?_⟩)).mono (by omega) le_rfl le_rfl <;>
      simp [H, relabelRows, h0]
  · rw [← hrep k, hval _ (ZMod.val_lt _)]
    split
    exacts [Or.inl rfl, Or.inr rfl]
  · refine lt_of_le_of_lt (card_le_card (t := {k₁ + (s : ZMod n) - 1, k₁ + (e : ZMod n) - 1,
      k₁ - 1}) fun k hk => ?_) (lt_of_le_of_lt card_le_three (by norm_num))
    replace hk := (mem_filter.1 hk).2
    simp only [IsBigon, next_inl] at hk
    simp only [mem_insert, mem_singleton]
    set j := (k - k₁).val with hj
    have hjn : j < n := ZMod.val_lt _
    have hkj : k₁ + (j : ZMod n) = k := hrep k
    by_cases hlastj : j + 1 = n
    · exact Or.inr (Or.inr (by rw [← hlast, ← hkj, show n - 1 = j by omega]))
    by_contra hc
    push Not at hc
    refine hk ?_
    have e₁ : k + 1 = k₁ + ((j + 1 : ℕ) : ZMod n) := by rw [← hkj]; push_cast; ring
    have hs : j + 1 ≠ s := fun h => hc.1 (by rw [← h, ← e₁, add_sub_cancel_right])
    have he : j + 1 ≠ e := fun h => hc.2.1 (by rw [← h, ← e₁, add_sub_cancel_right])
    rw [e₁, ← hkj, hval _ (by omega), hval _ hjn]
    have hiff : (s ≤ j + 1 ∧ j + 1 < e) ↔ (s ≤ j ∧ j < e) := by omega
    simp only [hiff]
    split <;> rfl

end Sheet

end LowDimensionalTopology.Matching
