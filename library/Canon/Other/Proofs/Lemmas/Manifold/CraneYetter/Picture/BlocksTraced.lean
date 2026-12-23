import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.TracedSort
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.BlockRow
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.BlockTraced

/-!
# The row of blocks traced

A link along the arcs of a row of blocks and the legs over them has below the height `25` only the
points of the arcs continued up to that height, and blocks at different places have shadows apart.
So in each block it has exactly the crossings of the block, and the curves of the arcs, taken
against them in a negative block, trace the block.

## Main definitions

* `Canon.CraneYetter.blockCurve`: an arc in its place, in the sense in which it is traced;
* `Canon.CraneYetter.rowTime`: the times of the crossings along it.

## Main results

* `Canon.CraneYetter.IsBlockRow.isBlockTrace`, `Canon.CraneYetter.IsBlockRow.map_blockEnds`;
* `Canon.CraneYetter.IsBlockRow.exists_crossing`, `Canon.CraneYetter.IsBlockRow.crossings_nodup`:
  the crossings below the height `25`, each once.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Canon.CraneYetter

open ChainMail

attribute [local instance high] instBEqOfDecidableEq

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A path that agrees on a nondegenerate set with a followed one run at unit speed is followed. -/
theorem follows_of_eqOn {K : Link} {d e : Bool} {c p : ℝ → E} {I J : Set ℝ}
    (h : K.Follows d c I) (hp : Differentiable ℝ p) {a : ℝ}
    (hJ : UniqueDiffOn ℝ J) (hI : ∀ s ∈ J, a + dirSign e * s ∈ I)
    (he : ∀ s ∈ J, p s = c (a + dirSign e * s)) : K.Follows (d == e) p J := by
  intro t ht
  obtain ⟨i, u, r, hr, hu, hd⟩ := h _ (hI t ht)
  refine ⟨i, u, r, hr, hu.trans (he t ht).symm, (hp t).hasDerivAt.congr_deriv ?_⟩
  have hd' := hd.scomp t (((hasDerivAt_id' t).const_mul (dirSign e)).const_add a)
  have := (hJ t ht).eq_deriv _ (hp t).hasDerivAt.hasDerivWithinAt
    (hd'.hasDerivWithinAt.congr (fun s hs => he s hs) (he t ht))
  rw [this]
  cases d <;> cases e <;> simp [dirSign]

/-- The parameter of an arc at a time of the curve along which it is traced. -/
def traceTime (b : Bool) (s : ℝ) : ℝ := if b then s else 1 - s

theorem traceTime_traceTime (b : Bool) (s : ℝ) : traceTime b (traceTime b s) = s := by
  cases b <;> simp [traceTime]

theorem traceTime_injective (b : Bool) : Function.Injective (traceTime b) := fun s t h => by
  simpa [traceTime_traceTime] using congrArg (traceTime b) h

theorem traceTime_mem_Icc (b : Bool) {s : ℝ} (hs : s ∈ Icc (-5 / 2 : ℝ) (7 / 2)) :
    traceTime b s ∈ Icc (-5 / 2 : ℝ) (7 / 2) := by
  cases b <;> simp only [traceTime, Bool.false_eq_true, if_false, if_true]
  · exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · exact hs

theorem traceTime_mem_Ioo (b : Bool) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    traceTime b s ∈ Ioo (0 : ℝ) 1 := by
  cases b <;> simp only [traceTime, Bool.false_eq_true, if_false, if_true]
  · exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · exact hs

namespace HasBlockShadow

variable {b : Bool} {B : BlockArcs}

theorem mem_arcVisits_iff (j k : Fin 10) :
    k ∈ arcVisits j ↔ j = (arcCrossing k).1 ∨ j = (arcCrossing k).2 := by
  revert j k; decide

theorem arcCrossing_ne (k : Fin 10) : (arcCrossing k).1 ≠ (arcCrossing k).2 := by
  revert k; decide

theorem sublist_arcVisits (j k k' : Fin 10) (hk : k ∈ arcVisits j) (hk' : k' ∈ arcVisits j)
    (h : k ≠ k') : [k, k'].Sublist (arcVisits j) ∨ [k', k].Sublist (arcVisits j) := by
  revert j k k'; decide

variable (h : HasBlockShadow b B)

/-- The parameter of an arc at a crossing on it. -/
def param (j k : Fin 10) : ℝ :=
  if j = (arcCrossing k).1 then (h.crossing k).choose else (h.crossing k).choose_spec.choose

/-- The upper and the lower arc at a crossing. -/
theorem param_spec (k : Fin 10) :
    h.param (arcCrossing k).1 k ∈ Ioo (0 : ℝ) 1 ∧ h.param (arcCrossing k).2 k ∈ Ioo (0 : ℝ) 1 ∧
    groundPoint (B.arc (arcCrossing k).1 (h.param (arcCrossing k).1 k)) =
      groundPoint (B.arc (arcCrossing k).2 (h.param (arcCrossing k).2 k)) ∧
    B.arc (arcCrossing k).2 (h.param (arcCrossing k).2 k) 2 <
      B.arc (arcCrossing k).1 (h.param (arcCrossing k).1 k) 2 ∧
    (0 < Link.planeCross
        (deriv (fun r => groundPoint (B.arc (arcCrossing k).1 r)) (h.param (arcCrossing k).1 k))
        (deriv (fun r => groundPoint (B.arc (arcCrossing k).2 r)) (h.param (arcCrossing k).2 k)) ↔
      crossingLeft b k = true) ∧
    Link.planeCross
        (deriv (fun r => groundPoint (B.arc (arcCrossing k).1 r)) (h.param (arcCrossing k).1 k))
        (deriv (fun r => groundPoint (B.arc (arcCrossing k).2 r)) (h.param (arcCrossing k).2 k)) ≠
      0 := by
  simp only [param, if_true, if_neg (arcCrossing_ne k).symm]
  exact (h.crossing k).choose_spec.choose_spec

theorem param_mem {j k : Fin 10} (hk : k ∈ arcVisits j) : h.param j k ∈ Ioo (0 : ℝ) 1 := by
  rcases (mem_arcVisits_iff j k).1 hk with rfl | rfl
  exacts [(h.param_spec k).1, (h.param_spec k).2.1]

/-- At a crossing an arc meets another one. -/
theorem exists_param_meet {j k : Fin 10} (hk : k ∈ arcVisits j) :
    ∃ i, (arcCrossing k = (j, i) ∨ arcCrossing k = (i, j)) ∧
      groundPoint (B.arc j (h.param j k)) = groundPoint (B.arc i (h.param i k)) := by
  rcases (mem_arcVisits_iff j k).1 hk with rfl | rfl
  · exact ⟨_, .inl rfl, (h.param_spec k).2.2.1⟩
  · exact ⟨_, .inr rfl, (h.param_spec k).2.2.1.symm⟩

/-- The crossings on an arc come in their order. -/
theorem param_lt {j k k' : Fin 10} (hs : [k, k'].Sublist (arcVisits j)) :
    traceTime b (h.param j k) < traceTime b (h.param j k') := by
  obtain ⟨i, hi, e⟩ := h.exists_param_meet (j := j) (k := k) (hs.subset (by simp))
  obtain ⟨i', hi', e'⟩ := h.exists_param_meet (j := j) (k := k') (hs.subset (by simp))
  have := h.ordered j k k' hs i i' _ _ _ _ hi hi' e e'
  cases b <;> simp only [traceTime, Bool.false_eq_true, if_false, if_true] at this ⊢ <;> linarith

theorem param_inj {j k k' : Fin 10} (hk : k ∈ arcVisits j) (hk' : k' ∈ arcVisits j)
    (e : h.param j k = h.param j k') : k = k' := by
  by_contra hne
  rcases sublist_arcVisits j k k' hk hk' hne with hs | hs <;>
    exact (h.param_lt hs).ne (by rw [e])

include h in
/-- Two arcs lie over one another only in themselves and at their crossing. -/
theorem meet {j j' : Fin 10} {s t : ℝ}
    (e : groundPoint (B.arc j s) = groundPoint (B.arc j' t)) :
    (j = j' ∧ s = t) ∨ ∃ k, k ∈ arcVisits j ∧ k ∈ arcVisits j' ∧ j ≠ j' ∧
      s = h.param j k ∧ t = h.param j' k := by
  rcases h.only j j' s t e with he | ⟨k, hk, -⟩
  · exact .inl he
  refine .inr ⟨k, ?_⟩
  have hne := arcCrossing_ne k
  obtain ⟨-, -, hg, -⟩ := h.param_spec k
  rcases hk with hk | hk <;> simp only [hk] at hne hg <;>
    refine ⟨(mem_arcVisits_iff _ _).2 (by simp [hk]), (mem_arcVisits_iff _ _).2 (by simp [hk]), ?_⟩
  · exact ⟨hne, h.unique j j' _ _ _ _ hne e hg⟩
  · exact ⟨hne.symm, h.unique j j' _ _ _ _ hne.symm e hg.symm⟩

end HasBlockShadow

variable {ν : Type*} (place : ν → ℕ) (B : ν → BlockArcs) (sign : ν → Bool)

/-- An arc in its place, taken against its sense in a negative block. -/
def blockCurve (ξ : ν) (j : Fin 10) (s : ℝ) : E :=
  blockShift (place ξ) + (B ξ).arc j (traceTime (sign ξ) s)

variable {place B sign}

/-- The times of the crossings along the curves of a block. -/
def rowTime (hB : ∀ ξ, HasBlockShadow (sign ξ) (B ξ)) (ξ : ν) (j k : Fin 10) : ℝ :=
  traceTime (sign ξ) ((hB ξ).param j k)

theorem groundPoint_blockShift_add (p : ℕ) (q : E) :
    groundPoint (blockShift p + q) = (80 * (p : ℝ) + q 0, q 1) := by
  simp [groundPoint, blockShift]

theorem blockShift_add_apply_two (p : ℕ) (q : E) : (blockShift p + q) 2 = q 2 := by
  simp [blockShift]

/-- The velocity in the plane of a curve of a block. -/
theorem hasDerivAt_groundPoint_blockCurve (ξ : ν) (j : Fin 10) (s : ℝ) :
    HasDerivAt (fun r => groundPoint (blockCurve place B sign ξ j r))
      (dirSign (sign ξ) •
        deriv (fun r => groundPoint ((B ξ).arc j r)) (traceTime (sign ξ) s)) s := by
  have hd := Link.hasDerivAt_groundPoint
    (((B ξ).contDiff_arc j).differentiable (by simp) (traceTime (sign ξ) s)).hasDerivAt
  have hφ : HasDerivAt (traceTime (sign ξ)) (dirSign (sign ξ)) s := by
    cases sign ξ <;> simp only [dirSign, Bool.false_eq_true, if_false, if_true]
    · exact ((hasDerivAt_id' s).const_sub 1).congr_of_eventuallyEq
        (.of_forall fun r => by simp [traceTime])
    · exact (hasDerivAt_id' s).congr_of_eventuallyEq (.of_forall fun r => by simp [traceTime])
  rw [hd.deriv]
  refine ((hd.scomp s hφ).const_add ((80 * (place ξ : ℝ)), (0 : ℝ))).congr_of_eventuallyEq
    (.of_forall fun r => ?_)
  simp only [blockCurve, groundPoint_blockShift_add]
  simp [groundPoint]

variable {σ : Type} [DecidableEq σ] {L L' : List (σ × Bool)} {dir : Fin 4 → Bool}
  {side : ν → Fin 5 → σ × Bool}

namespace IsBlockRow

variable (R : IsBlockRow L L' dir place B side)
include R

/-- Out of the block an arc is upright over a strand of a side. -/
theorem arc_eq_rowStrand (ξ : ν) (a : Fin 10) (s : ℝ) :
    (s ≤ 0 → 45 / 2 - s ≤ 25 → blockShift (place ξ) + (B ξ).arc a s =
        rowStrand L L' (blockEnd B side (ξ, a) false).1 (blockEnd B side (ξ, a) false).2
          (45 / 2 - s)) ∧
      (1 ≤ s → 43 / 2 + s ≤ 25 → blockShift (place ξ) + (B ξ).arc a s =
        rowStrand L L' (blockEnd B side (ξ, a) true).1 (blockEnd B side (ξ, a) true).2
          (43 / 2 + s)) := by
  have key : ∀ (c : Bool) (h : ℝ), h ≤ 25 →
      blockShift (place ξ) + !₂[16 * (((B ξ).endAt a c).1 : ℕ) +
          (strandPlace ((B ξ).endAt a c).2).1, h, (strandPlace ((B ξ).endAt a c).2).2] =
        rowStrand L L' (blockEnd B side (ξ, a) c).1 (blockEnd B side (ξ, a) c).2 h :=
    fun c h hh => by
    rw [rowStrand, rowLeg_of_le _ hh]
    simp only [blockEnd, R.idxOf_side]
    ext i
    fin_cases i <;> simp [blockShift]
    ring
  constructor <;> intro h0 h1
  · rw [(B ξ).arc_before a s h0, key false _ h1]
  · rw [(B ξ).arc_after a s h0, ← key true _ h1]
    congr 2
    ring_nf

omit R in
/-- An arc and its lines keep to the place of the block and below the height `25`. -/
theorem arc_low (ξ : ν) (a : Fin 10) {s : ℝ} (hs : s ∈ Icc (-5 / 2 : ℝ) (7 / 2)) :
    (B ξ).arc a s 0 ∈ Icc (-5) 69 ∧ (B ξ).arc a s 1 ≤ 25 := by
  have fin : ∀ e : Bool, ∀ q : ℝ, q ≤ 25 → ∀ w : ℝ,
      (!₂[16 * (((B ξ).endAt a e).1 : ℕ) + (strandPlace ((B ξ).endAt a e).2).1, q, w] : E) 0 ∈
          Icc (-5) 69 ∧
      (!₂[16 * (((B ξ).endAt a e).1 : ℕ) + (strandPlace ((B ξ).endAt a e).2).1, q, w] : E) 1 ≤
          25 := fun e q hq w => by
    have hk : ((((B ξ).endAt a e).1 : ℕ) : ℝ) ≤ 4 := by
      exact_mod_cast Fin.is_le ((B ξ).endAt a e).1
    have hk0 : (0 : ℝ) ≤ (((B ξ).endAt a e).1 : ℕ) := Nat.cast_nonneg _
    obtain ⟨u0, u1⟩ := abs_le.1 (abs_strandPlace_le ((B ξ).endAt a e).2).1
    simp
    exact ⟨⟨by linarith, by linarith⟩, hq⟩
  rcases lt_or_ge s 0 with h0 | h0
  · rw [(B ξ).arc_before a s h0.le]
    exact fin false _ (by linarith [hs.1]) _
  rcases le_or_gt s 1 with h1 | h1
  · obtain ⟨hx, hy, -⟩ := (B ξ).arc_mem a s ⟨h0, h1⟩
    exact ⟨hx, by linarith [hy.2]⟩
  · rw [(B ξ).arc_after a s h1.le]
    exact fin true _ (by linarith [hs.2]) _

/-- Arcs of different blocks lie apart in the plane. -/
theorem eq_of_groundPoint {ξ η : ν} {a c : Fin 10} {s t : ℝ}
    (hs : s ∈ Icc (-5 / 2 : ℝ) (7 / 2)) (ht : t ∈ Icc (-5 / 2 : ℝ) (7 / 2))
    (e : groundPoint (blockShift (place ξ) + (B ξ).arc a s) =
      groundPoint (blockShift (place η) + (B η).arc c t)) :
    ξ = η ∧ groundPoint ((B ξ).arc a s) = groundPoint ((B η).arc c t) := by
  rw [groundPoint_blockShift_add, groundPoint_blockShift_add, Prod.mk.injEq] at e
  obtain ⟨x0, x1⟩ := (arc_low (B := B) ξ a hs).1
  obtain ⟨y0, y1⟩ := (arc_low (B := B) η c ht).1
  obtain rfl : ξ = η := R.injective_place (by
    rcases lt_trichotomy (place ξ) (place η) with h | h | h
    · have : (place ξ : ℝ) + 1 ≤ place η := by exact_mod_cast h
      linarith [e.1]
    · exact h
    · have : (place η : ℝ) + 1 ≤ place ξ := by exact_mod_cast h
      linarith [e.1])
  exact ⟨rfl, Prod.ext (by simp [groundPoint]; linarith [e.1]) (by simpa [groundPoint] using e.2)⟩

variable {K : Link} (hK : R.rowArcs.IsRowLink K)
include hK

/-- The link runs along an arc up to the height `25` on both sides. -/
theorem follows_arc_low (ξ : ν) (a : Fin 10) :
    K.Follows true (fun s => blockShift (place ξ) + (B ξ).arc a s)
      (Icc (-5 / 2) (7 / 2)) := by
  have hp : Differentiable ℝ fun s => blockShift (place ξ) + (B ξ).arc a s :=
    (contDiff_const.add ((B ξ).contDiff_arc a)).differentiable (by simp)
  have h25 := twentyFive_le_stepStart L'.length
  have mem : ∀ (x : σ × Bool) (m : Fin 4) (u : ℝ), 45 / 2 < u → u ≤ 25 →
      u ∈ rowInterval L' x m := fun x m u h₀ h₁ => ⟨h₀, by
    have := (rowRadius_mem (L' := L') x m).2
    simp only [archHeight]
    linarith⟩
  intro s hs
  rcases le_or_gt s (-1) with h | h
  · have hl := follows_of_eqOn (e := false) (a := 45 / 2)
      (hK.follows_leg (blockEnd B side (ξ, a) false).1 (blockEnd B side (ξ, a) false).2) hp
      (J := Icc (-5 / 2) (-1 / 2)) (uniqueDiffOn_Icc (by norm_num))
      (fun u hu => mem _ _ _ (by simp [dirSign]; linarith [hu.2])
        (by simp [dirSign]; linarith [hu.1]))
      fun u hu => by
        simp only [(R.arc_eq_rowStrand ξ a u).1 (by linarith [hu.2])
          (by linarith [hu.1])]
        simp [dirSign, sub_eq_add_neg]
    rw [show sideForward dir (blockEnd B side (ξ, a) false).1 (blockEnd B side (ξ, a) false).2 =
      false from R.sideForward_endAt ξ a false] at hl
    exact hl s ⟨hs.1, by linarith⟩
  rcases lt_or_ge s 2 with h' | h'
  · exact hK.follows_arc (ξ, a) s ⟨h, h'⟩
  · have hl := follows_of_eqOn (e := true) (a := 43 / 2)
      (hK.follows_leg (blockEnd B side (ξ, a) true).1 (blockEnd B side (ξ, a) true).2) hp
      (J := Icc (3 / 2) (7 / 2)) (uniqueDiffOn_Icc (by norm_num))
      (fun u hu => mem _ _ _ (by simp [dirSign]; linarith [hu.1])
        (by simp [dirSign]; linarith [hu.2]))
      fun u hu => by
        simp only [(R.arc_eq_rowStrand ξ a u).2 (by linarith [hu.1])
          (by linarith [hu.2])]
        simp [dirSign]
    rw [show sideForward dir (blockEnd B side (ξ, a) true).1 (blockEnd B side (ξ, a) true).2 =
      true from R.sideForward_endAt ξ a true] at hl
    exact hl s ⟨by linarith, hs.2⟩

/-- Below the height `25` the link has only the points of the arcs. -/
theorem exists_eq_arc {q : E} (hq : q ∈ K.image) (h25 : q 1 ≤ 25) :
    ∃ ξ a, ∃ s ∈ Icc (-5 / 2 : ℝ) (7 / 2), q = blockShift (place ξ) + (B ξ).arc a s := by
  have hst := twentyFive_le_stepStart L'.length
  rcases lt_or_ge (45 / 2) (q 1) with h | h
  · obtain ⟨x, m, e⟩ := hK.exists_eq_rowStrand_of_mid hq h (h25.trans hst)
    obtain ⟨ξ, k, rfl⟩ := R.exists_side x
    obtain ⟨⟨a, c⟩, hac⟩ := (B ξ).bijective_endAt.2 (k, m)
    have hend : blockEnd B side (ξ, a) c = (side ξ k, m) := by
      simp only at hac
      simp [blockEnd, hac]
    cases c
    · refine ⟨ξ, a, 45 / 2 - q 1, ⟨by linarith, by linarith⟩, e.trans ?_⟩
      rw [(R.arc_eq_rowStrand ξ a _).1 (by linarith) (by linarith), hend,
        sub_sub_cancel]
    · refine ⟨ξ, a, q 1 - 43 / 2, ⟨by linarith, by linarith⟩, e.trans ?_⟩
      rw [(R.arc_eq_rowStrand ξ a _).2 (by linarith) (by linarith), hend,
        add_sub_cancel]
  · rcases hK.pieces hq with
      ⟨x, m, u, hu, rfl⟩ | ⟨c, m, t, ht, rfl⟩ | ⟨c, θ, rfl⟩ | ⟨⟨ξ, a⟩, t, ht, rfl⟩
    · rw [rowStrand_apply_one] at h
      linarith [hu.1]
    · rw [rowArch_apply_one] at h
      obtain ⟨r0, r1⟩ := rowRadius_mem (L' := L') ((c, true) : σ × Bool) m
      have := neg_three_halves_le_archRise (t := t) (abs_le.2 ⟨ht.1.le, ht.2.le⟩)
      simp only [archHeight] at h
      nlinarith
    · simp [pairMeridian, joinHeight] at h
      linarith [Real.neg_one_le_sin θ]
    · exact ⟨ξ, a, t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩

variable (hB : ∀ ξ, HasBlockShadow (sign ξ) (B ξ))
include hB

/-- What lies over a curve of a block is itself or, at a crossing, the other curve there. -/
theorem eq_or_crossing {ξ : ν} {j : Fin 10} {s : ℝ} (hs : s ∈ Icc (-5 / 2 : ℝ) (7 / 2)) {q : E}
    (hq : q ∈ K.image) (e : groundPoint q = groundPoint (blockCurve place B sign ξ j s)) :
    q = blockCurve place B sign ξ j s ∨
      ∃ k ∈ arcVisits j, s = rowTime hB ξ j k := by
  have hu := traceTime_mem_Icc (sign ξ) hs
  have h25 : q 1 ≤ 25 := by
    have e1 := congrArg Prod.snd e
    rw [blockCurve, groundPoint_blockShift_add] at e1
    simp [groundPoint] at e1
    linarith [(arc_low (B := B) ξ j hu).2]
  obtain ⟨η, a, u, hu', rfl⟩ := R.exists_eq_arc hK hq h25
  obtain ⟨rfl, eg⟩ := R.eq_of_groundPoint hu' hu e
  rcases (hB η).meet eg with ⟨rfl, eu⟩ | ⟨k, -, hk, -, -, ek⟩
  · exact .inl (by rw [blockCurve, eu])
  · exact .inr ⟨k, hk, by rw [rowTime, ← ek, traceTime_traceTime]⟩

/-- The curves of a block meet as the trace of the block asks. -/
theorem isBlockTrace (ξ : ν) :
    IsBlockTrace K (sign ξ) (blockCurve place B sign ξ) (rowTime hB ξ) where
  follows j := by
    cases hs : sign ξ
    · have := follows_of_eqOn (e := false) (a := 1) (p := blockCurve place B sign ξ j)
        (J := Icc (-5 / 2) (7 / 2)) (R.follows_arc_low hK ξ j)
        (by
          unfold blockCurve
          simp only [traceTime, hs, Bool.false_eq_true, if_false]
          exact (contDiff_const.add (((B ξ).contDiff_arc j).comp
            (contDiff_const.sub contDiff_id))).differentiable (by simp))
        (uniqueDiffOn_Icc (by norm_num))
        (fun u hu => ⟨by simp [dirSign]; linarith [hu.2], by simp [dirSign]; linarith [hu.1]⟩)
        fun u _ => by simp [blockCurve, traceTime, hs, dirSign, sub_eq_add_neg]
      simpa using this
    · have e : blockCurve place B sign ξ j = fun s => blockShift (place ξ) + (B ξ).arc j s :=
        funext fun s => by simp [blockCurve, traceTime, hs]
      rw [e]
      exact R.follows_arc_low hK ξ j
  injOn j := fun s _ t _ e => by
    refine traceTime_injective (sign ξ) (congrArg Prod.fst
      ((B ξ).ribbonTube_inj j j (_, 0) (_, 0) (by norm_num) (by norm_num) ?_).2)
    rw [ribbonTube_zero, ribbonTube_zero]
    exact add_left_cancel e
  simple j s hs hne := Link.isSimplePoint_of_forall fun q hq e =>
    (R.eq_or_crossing hK hB hs hq e).resolve_right fun ⟨k, hk, ek⟩ => hne k hk ek
  time_mem j k hk := traceTime_mem_Ioo (sign ξ) ((hB ξ).param_mem hk)
  ordered j := List.pairwise_map.2
    (List.pairwise_iff_forall_sublist.2 fun hs => (hB ξ).param_lt hs)
  ground_eq k := by
    simp only [blockCrossingPair, blockCurve, rowTime, traceTime_traceTime,
      groundPoint_blockShift_add]
    have e := ((hB ξ).param_spec k).2.2.1
    simp only [groundPoint, Prod.mk.injEq] at e
    simp [e]
  height_lt k := by
    simp only [blockCrossingPair, blockCurve, rowTime, traceTime_traceTime,
      blockShift_add_apply_two]
    exact ((hB ξ).param_spec k).2.2.2.1
  cross k := by
    obtain ⟨-, -, -, -, hiff, hne⟩ := (hB ξ).param_spec k
    refine ⟨_, _, hasDerivAt_groundPoint_blockCurve ξ _ _,
      hasDerivAt_groundPoint_blockCurve ξ _ _, ?_⟩
    simp only [rowTime, traceTime_traceTime]
    have flip : ∀ x y : ℝ × ℝ, Link.planeCross (dirSign (sign ξ) • x) (dirSign (sign ξ) • y) =
        Link.planeCross x y := fun x y => by
      cases sign ξ <;> simp [dirSign, Link.planeCross]
    rw [flip]
    by_cases hc : crossingLeft (sign ξ) k = true
    · rw [if_pos hc]
      exact hiff.2 hc
    · rw [if_neg hc]
      exact lt_of_le_of_ne (not_lt.1 fun h => hc (hiff.1 h)) hne

/-- Every double point below the height `25` is a crossing of a block. -/
theorem exists_crossing {q : E} (hq : q ∈ K.image) (h25 : q 1 ≤ 25)
    (hd : ¬K.IsSimplePoint q) :
    ∃ ξ k, q = (blockCrossingPair (blockCurve place B sign ξ) (rowTime hB ξ) k).1 ∨
      q = (blockCrossingPair (blockCurve place B sign ξ) (rowTime hB ξ) k).2 := by
  obtain ⟨ξ, a, u, hu, rfl⟩ := R.exists_eq_arc hK hq h25
  have e : blockShift (place ξ) + (B ξ).arc a u =
      blockCurve place B sign ξ a (traceTime (sign ξ) u) := by
    rw [blockCurve, traceTime_traceTime]
  rw [e] at hd ⊢
  by_cases hne : ∀ k ∈ arcVisits a, traceTime (sign ξ) u ≠ rowTime hB ξ a k
  · exact absurd ((R.isBlockTrace hK hB ξ).simple a _ (traceTime_mem_Icc _ hu) hne) hd
  push Not at hne
  obtain ⟨k, hk, ek⟩ := hne
  refine ⟨ξ, k, ?_⟩
  rw [ek]
  rcases (HasBlockShadow.mem_arcVisits_iff a k).1 hk with rfl | rfl
  exacts [.inl rfl, .inr rfl]

omit hK

omit R in
/-- The crossings of the blocks are below the height `45/2`. -/
theorem crossing_le (ξ : ν) (k : Fin 10) :
    (groundPoint (blockCrossingPair (blockCurve place B sign ξ) (rowTime hB ξ) k).1).2 ≤
      45 / 2 := by
  simp only [blockCrossingPair, blockCurve, rowTime, traceTime_traceTime,
    groundPoint_blockShift_add]
  exact ((B ξ).arc_mem _ _ (Ioo_subset_Icc_self ((hB ξ).param_spec k).1)).2.1.2

/-- The crossings of the blocks are in different places. -/
theorem crossings_nodup {νs : List ν} (hνs : νs.Nodup) :
    ((νs.flatMap fun ξ => (List.finRange 10).map
      (blockCrossingPair (blockCurve place B sign ξ) (rowTime hB ξ))).map
        fun z => groundPoint z.1).Nodup := by
  have key : ∀ ξ η k k',
      groundPoint (blockCrossingPair (blockCurve place B sign ξ) (rowTime hB ξ) k).1 =
        groundPoint (blockCrossingPair (blockCurve place B sign η) (rowTime hB η) k').1 →
      ξ = η ∧ k = k' := by
    intro ξ η k k' e
    simp only [blockCrossingPair, blockCurve, rowTime, traceTime_traceTime] at e
    obtain ⟨p0, p1⟩ := ((hB ξ).param_spec k).1
    obtain ⟨q0, q1⟩ := ((hB η).param_spec k').1
    obtain ⟨rfl, eg⟩ := R.eq_of_groundPoint ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ e
    refine ⟨rfl, ?_⟩
    have hk := (HasBlockShadow.mem_arcVisits_iff (arcCrossing k).1 k).2 (.inl rfl)
    have hk' := (HasBlockShadow.mem_arcVisits_iff (arcCrossing k').1 k').2 (.inl rfl)
    rcases (hB ξ).meet eg with ⟨ej, et⟩ | ⟨l, hl, hl', -, el, el'⟩
    · exact (hB ξ).param_inj hk (ej ▸ hk') (et.trans (congrArg ((hB ξ).param · k') ej.symm))
    · exact ((hB ξ).param_inj hk hl el).trans ((hB ξ).param_inj hk' hl' el').symm
  rw [List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun ξ _ => ?_, hνs.imp fun {ξ η} hne p hp hp' => ?_⟩
  · rw [List.map_map]
    exact (List.nodup_finRange 10).map fun k k' e => (key ξ ξ k k' e).2
  · simp only [List.map_map, List.mem_map, Function.comp_apply] at hp hp'
    obtain ⟨k, -, rfl⟩ := hp
    obtain ⟨k', -, e⟩ := hp'
    exact hne (key ξ η k k' e.symm).1

end IsBlockRow

/-- The places on the top line of a block as ends of the arcs, from the left. -/
theorem map_blockEnds_arcEnd (b : Bool) :
    (blockEnds b).map (fun p => arcEnd b p.1 (p.2 == b)) =
      (List.finRange 5).flatMap fun k => List.ofFn fun m => (k, m) := by
  revert b; decide

/-- The ends of the curves of a block are the strands of its sides at the height `25`. -/
theorem IsBlockRow.map_blockEnds (R : IsBlockRow L L' dir place B side) (ξ : ν)
    (hend : (B ξ).endAt = arcEnd (sign ξ)) :
    (blockEnds (sign ξ)).map (endPoint (blockCurve place B sign ξ)) =
      (rowStrands (List.ofFn (side ξ))).map fun z => rowStrand L L' z.1 z.2 25 := by
  have hs : ∀ p, endPoint (blockCurve place B sign ξ) p =
      (fun km : Fin 5 × Fin 4 => rowStrand L L' (side ξ km.1) km.2 25)
        (arcEnd (sign ξ) p.1 (p.2 == sign ξ)) := fun ⟨j, e⟩ => by
    obtain ⟨hl, hr⟩ := And.intro ((R.arc_eq_rowStrand ξ j (-5 / 2)).1
      (by norm_num) (by norm_num)) ((R.arc_eq_rowStrand ξ j (7 / 2)).2
      (by norm_num) (by norm_num))
    norm_num [blockEnd, hend] at hl hr
    cases e <;> cases hb : sign ξ <;> norm_num [endPoint, blockCurve, traceTime, hb] at hl hr ⊢ <;>
      assumption
  have := congrArg (List.map fun km : Fin 5 × Fin 4 => rowStrand L L' (side ξ km.1) km.2 25)
    (map_blockEnds_arcEnd (sign ξ))
  rw [List.map_map] at this
  refine (List.map_congr_left fun p _ => hs p).trans (this.trans ?_)
  simp [rowStrands, List.finRange_succ]

end Canon.CraneYetter

end
