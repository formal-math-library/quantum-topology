import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.SideTubes
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.Stars

/-!
# A row of blocks

Blocks at different places of a row lie apart, and each of their arcs leaves upright along strands
of the sides of its block. So the arcs of a row of blocks continue along the legs, and their
ribbon tubes are above the blocks the tubes of the strands along the sides.

## Main definitions

* `Canon.CraneYetter.blockPoint`: a point of the tube of an arc of a block;
* `Canon.CraneYetter.IsBlockRow.rowArcs`: the arcs of the row.

## Main results

* `Canon.CraneYetter.IsBlockRow.blockPoint_meet`,
  `Canon.CraneYetter.IsBlockRow.exists_blockPoint_eq`.
-/

open Set Real Topology Filter
open scoped ContDiff

noncomputable section

namespace Canon.CraneYetter

open ChainMail

attribute [local instance high] instBEqOfDecidableEq

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {σ : Type} [DecidableEq σ] {ν : Type*}

/-- A point of the tube of an arc of the block at a place. -/
def blockPoint (place : ν → ℕ) (B : ν → BlockArcs) (z : ν × Fin 10) (s : ℝ) (e : ℂ) : E :=
  blockShift (place z.1) + ribbonTube ((B z.1).arc z.2) (s, e)

/-- The side and the strand at an end of an arc of a row. -/
def blockEnd (B : ν → BlockArcs) (side : ν → Fin 5 → σ × Bool) (z : ν × Fin 10) (e : Bool) :
    (σ × Bool) × Fin 4 :=
  (side z.1 ((B z.1).endAt z.2 e).1, ((B z.1).endAt z.2 e).2)

theorem ribbonTube_zero (γ : ℝ → E) (s : ℝ) : ribbonTube γ (s, 0) = γ s := by
  simp [ribbonTube]

variable (place : ν → ℕ) (B : ν → BlockArcs)

omit [DecidableEq σ] in
theorem blockPoint_zero (z : ν × Fin 10) (s : ℝ) :
    blockPoint place B z s 0 = blockShift (place z.1) + (B z.1).arc z.2 s := by
  rw [blockPoint, ribbonTube_zero]

/-- A ribbon keeps near its curve. -/
theorem abs_ribbonTube_sub_le_of_le (γ : ℝ → E) (s : ℝ) {e : ℂ} (he : ‖e‖ ≤ 3 / 2) (i : Fin 3) :
    |ribbonTube γ (s, e) i - γ s i| ≤ 3 / 250 := by
  have h := abs_ribbonTube_sub_le γ s (e := 2 / 3 * e)
    (by rw [norm_mul, norm_div, RCLike.norm_ofNat, RCLike.norm_ofNat]; linarith) i
  have e1 : ribbonTube γ (s, 2 / 3 * e) i - γ s i = 2 / 3 * (ribbonTube γ (s, e) i - γ s i) := by
    simp [ribbonTube]
    ring
  rw [e1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)] at h
  linarith

/-- Where the arcs run upright they lie over the fingers, at heights from `45/2` on. -/
theorem arc_bounds (B : BlockArcs) (a : Fin 10) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 2) :
    B.arc a s 0 ∈ Icc (-5) 69 ∧ B.arc a s 1 < 47 / 2 := by
  have fin : ∀ e : Bool, ∀ q : ℝ, q ∈ Ioo (45 / 2) (47 / 2 : ℝ) → ∀ w : ℝ,
      (!₂[16 * ((B.endAt a e).1 : ℕ) + (strandPlace (B.endAt a e).2).1, q, w] : E) 0 ∈ Icc (-5) 69 ∧
      (!₂[16 * ((B.endAt a e).1 : ℕ) + (strandPlace (B.endAt a e).2).1, q, w] : E) 1 < 47 / 2 :=
    fun e q hq w => by
    have hk : (((B.endAt a e).1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast Fin.is_le (B.endAt a e).1
    have hk0 : (0 : ℝ) ≤ ((B.endAt a e).1 : ℕ) := Nat.cast_nonneg _
    obtain ⟨u0, u1⟩ := abs_le.1 (abs_strandPlace_le (B.endAt a e).2).1
    simp
    exact ⟨⟨by linarith, by linarith⟩, hq.2⟩
  rcases lt_or_ge s 0 with h0 | h0
  · rw [B.arc_before a s h0.le]
    exact fin false _ ⟨by linarith, by linarith [hs.1]⟩ _
  rcases le_or_gt s 1 with h1 | h1
  · obtain ⟨hx, hy, -⟩ := B.arc_mem a s ⟨h0, h1⟩
    exact ⟨hx, by linarith [hy.2]⟩
  · rw [B.arc_after a s h1.le]
    exact fin true _ ⟨by linarith, by linarith [hs.2]⟩ _

variable {place B} {L L' : List (σ × Bool)} {dir : Fin 4 → Bool} {side : ν → Fin 5 → σ × Bool}

/-- The tubes of blocks at different places are apart, those of one block meet only at one point. -/
theorem IsBlockRow.blockPoint_meet (R : IsBlockRow L L' dir place B side) {z z' : ν × Fin 10}
    {s t : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 2) (ht : t ∈ Ioo (-1 : ℝ) 2) {e e' : ℂ} (he : ‖e‖ ≤ 3 / 2)
    (he' : ‖e'‖ ≤ 3 / 2) (h : blockPoint place B z s e = blockPoint place B z' t e') :
    z = z' ∧ s = t ∧ e = e' := by
  obtain ⟨ξ, a⟩ := z
  obtain ⟨η, b⟩ := z'
  obtain ⟨x0, x1⟩ := (arc_bounds (B ξ) a hs).1
  obtain ⟨y0, y1⟩ := (arc_bounds (B η) b ht).1
  obtain ⟨p0, p1⟩ := abs_le.1 (abs_ribbonTube_sub_le_of_le ((B ξ).arc a) s he 0)
  obtain ⟨q0, q1⟩ := abs_le.1 (abs_ribbonTube_sub_le_of_le ((B η).arc b) t he' 0)
  obtain rfl : ξ = η := R.injective_place (by
    have h0 := congrArg (fun p : E => p 0) h
    simp [blockPoint, blockShift] at h0
    rcases lt_trichotomy (place ξ) (place η) with c | c | c
    · have : (place ξ : ℝ) + 1 ≤ place η := by exact_mod_cast c
      linarith
    · exact c
    · have : (place η : ℝ) + 1 ≤ place ξ := by exact_mod_cast c
      linarith)
  obtain ⟨rfl, hp⟩ := (B ξ).ribbonTube_inj a b _ _ he he' (add_left_cancel h)
  exact ⟨rfl, congrArg Prod.fst hp, congrArg Prod.snd hp⟩

/-- Above its block the tube of an arc is that of its strand. -/
theorem IsBlockRow.blockPoint_eq_strandPoint (R : IsBlockRow L L' dir place B side) (z : ν × Fin 10)
    {s : ℝ} (e : ℂ) :
    (s ∈ Ioo (-1 : ℝ) 0 → blockPoint place B z s e = strandPoint L L' dir
        (blockEnd B side z false).1 (blockEnd B side z false).2 (45 / 2 - s) e) ∧
      (s ∈ Ioo (1 : ℝ) 2 → blockPoint place B z s e = strandPoint L L' dir
        (blockEnd B side z true).1 (blockEnd B side z true).2 (43 / 2 + s) e) := by
  obtain ⟨ξ, a⟩ := z
  have h25 := twentyFive_le_stepStart L'.length
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · rw [blockPoint, ((B ξ).ribbonTube_eq a s e).1 hs.2.le, strandPoint,
      sideCurve_of_le _ (by simp; linarith [hs.1]), rowLeg_of_le _ (by simp; linarith [hs.1])]
    simp only [blockEnd, R.sideForward_endAt, R.idxOf_side]
    ext i
    fin_cases i <;> simp [blockShift]
    ring
  · rw [blockPoint, ((B ξ).ribbonTube_eq a s e).2 hs.1.le, strandPoint,
      sideCurve_of_le _ (by simp; linarith [hs.2]), rowLeg_of_le _ (by simp; linarith [hs.2])]
    simp only [blockEnd, R.sideForward_endAt, R.idxOf_side]
    ext i
    fin_cases i <;> simp [blockShift] <;> ring

/-- Low on a side the tube of a strand is that of an arc above its block. -/
theorem IsBlockRow.exists_blockPoint_eq (R : IsBlockRow L L' dir place B side) (x : σ × Bool)
    (m : Fin 4) {h : ℝ} (hh : h ∈ Ioo (45 / 2) (47 / 2 : ℝ)) :
    ∃ z, ∃ s ∈ Ioo (-1 : ℝ) 0 ∪ Ioo 1 2, ∀ e,
      strandPoint L L' dir x m h e = blockPoint place B z s e := by
  obtain ⟨ξ, k, rfl⟩ := R.exists_side x
  obtain ⟨⟨a, c⟩, hac⟩ := (B ξ).bijective_endAt.2 (k, m)
  have hend : blockEnd B side (ξ, a) c = (side ξ k, m) := by
    simp only at hac
    simp [blockEnd, hac]
  cases c
  · refine ⟨(ξ, a), 45 / 2 - h, .inl ⟨by linarith [hh.2], by linarith [hh.1]⟩, fun e => ?_⟩
    rw [(R.blockPoint_eq_strandPoint (ξ, a) e).1
      ⟨by linarith [hh.2], by linarith [hh.1]⟩, hend, sub_sub_cancel]
  · refine ⟨(ξ, a), h - 43 / 2, .inr ⟨by linarith [hh.1], by linarith [hh.2]⟩, fun e => ?_⟩
    rw [(R.blockPoint_eq_strandPoint (ξ, a) e).2
      ⟨by linarith [hh.1], by linarith [hh.2]⟩, hend, add_sub_cancel]

/-- Between its ends the core of an arc and its tube keep low. -/
theorem blockPoint_apply_one_le (z : ν × Fin 10) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {e : ℂ}
    (he : ‖e‖ ≤ 3 / 2) : blockPoint place B z s e 1 ≤ 45 / 2 + 3 / 250 := by
  have := (abs_le.1 (abs_ribbonTube_sub_le_of_le ((B z.1).arc z.2) s he 1)).2
  have := ((B z.1).arc_mem z.2 s hs).2.1.2
  simp [blockPoint, blockShift]
  linarith

theorem strandPoint_zero_of_le (x : σ × Bool) (m : Fin 4) {h : ℝ} (hh : h ≤ 25) :
    strandPoint L L' dir x m h 0 = rowStrand L L' x m h := by
  have := twentyFive_le_stepStart L'.length
  rw [strandPoint_zero, sideStrand, sideCurve_of_le x (by simp; linarith)]
  simp [rowStrand]

/-- The arcs of a row of blocks, continued along the strands of the sides. -/
def IsBlockRow.rowArcs (R : IsBlockRow L L' dir place B side) :
    RowArcs L L' dir (ν × Fin 10) where
  arc z s := blockShift (place z.1) + (B z.1).arc z.2 s
  left z := blockEnd B side z false
  right z := blockEnd B side z true
  forward _ := true
  contDiff z := contDiff_const.add ((B z.1).contDiff_arc z.2)
  deriv_ne_zero z s e := by
    rw [deriv_const_add] at e
    rcases (B z.1).shadow_regular z.2 s with h | h <;> simp [e] at h
  eq_left z s hs := by
    rw [← blockPoint_zero, (R.blockPoint_eq_strandPoint z 0).1 hs,
      strandPoint_zero_of_le _ _ (by linarith [hs.1])]
  eq_right z s hs := by
    rw [← blockPoint_zero, (R.blockPoint_eq_strandPoint z 0).2 hs,
      strandPoint_zero_of_le _ _ (by linarith [hs.2])]
  forward_left z := by simp [blockEnd, R.sideForward_endAt]
  forward_right z := by simp [blockEnd, R.sideForward_endAt]
  apply_one_le z s hs := by
    simpa [blockShift] using ((B z.1).arc_mem z.2 s hs).2.1.2
  middle_inj z z' s hs t ht e := by
    have := R.blockPoint_meet (z := z) (z' := z') (s := s) (t := t) (e := 0) (e' := 0)
      ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩
      (by norm_num) (by norm_num) (by rwa [blockPoint_zero, blockPoint_zero])
    exact ⟨this.1, this.2.1⟩
  exists_end w := by
    obtain ⟨ξ, k, hk⟩ := R.exists_side w.1
    obtain ⟨⟨a, c⟩, hac⟩ := (B ξ).bijective_endAt.2 (k, w.2)
    simp only at hac
    exact ⟨(ξ, a), by cases c <;> simp [blockEnd, hac, hk]⟩

end Canon.CraneYetter

end
