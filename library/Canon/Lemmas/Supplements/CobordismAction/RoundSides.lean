import Canon.Lemmas.Supplements.CobordismAction.FlatSlabs
import Canon.Lemmas.Supplements.CobordismAction.RoundStrand

/-!
# The sides of the framed annulus

The framed plane with the round times is one part of `ℝ³`, and over the inner intervals of the first
direction a plane cuts it into two sides.  There both sides are idle in the first direction.

## Main definitions

* `Supplements.roundHalves`: the two sides.

## Main results

* `Supplements.framed_slabTuple_eq_roundPlane`: the plane as one part.
* `Supplements.framed_roundSides`: the framed bordisms under the two sides with a strand.
* `Supplements.isIdle_roundHalfTuple`: the sides are idle.
-/

open scoped ContDiff Topology
open HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {l n : ℕ} {k len : Fin 3 → ℕ} {g : ∀ i, Fin (k i + 1) →o Fin (roundLength n i + 1)}

/-- The round times over selected intervals. -/
theorem isTimeMap_round_univ (hg : IsRoundSelection g) :
    IsTimeMap (fun i => (roundIntervals n l i).reindex (g i)) roundTime Set.univ :=
  isTimeMap_round hg isOpen_univ fun _ _ => trivial

/-- The plane without cuts is one part. -/
theorem framed_slabTuple_eq_roundPlane (hg : IsRoundSelection g) :
    (slabTuple (isTimeMap_round_univ (l := l) hg) monotone_bot_top missesPlanes_bot_top).framed =
      roundPlane l hg := by
  refine Subtype.ext (Prod.ext rfl (funext fun β => ?_))
  refine (StrSimplex.graphInf_flat _ _).trans (Eq.trans ?_ (StrSimplex.graphInf_flat _ _).symm)
  obtain rfl := Subsingleton.elim β 0
  have h : slab ![⊥, ⊤] (0 : Fin 1) = (Set.univ : Set (SpacePoint l)) :=
    Set.eq_univ_of_forall fun q => ⟨EReal.bot_lt_coe _, EReal.coe_lt_top _⟩
  change {z | ∃ q ∈ timeDomain _ _ (slab ![⊥, ⊤] (0 : Fin 1)), _} = _
  rw [h]
  rfl

/-- The planes that cut the annulus into its two sides. -/
theorem monotone_bot_zero_top : Monotone (![⊥, ((0 : ℝ) : EReal), ⊤] : Fin 3 → EReal) :=
  Fin.monotone_iff_le_succ.2 fun i => by
    fin_cases i
    exacts [bot_le, le_top]

/-- The points over the inner intervals are not on the middle plane. -/
theorem IsInnerSelection.ne_zero (hg : IsInnerSelection g) {q : SpacePoint l}
    (hq : flatTime roundTime q ∈ boxFamily fun i => (roundIntervals n l i).reindex (g i)) :
    q.1 1 ≠ 0 := by
  obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 (hg.mem_planeSides hq)
  match β with
  | 0 => exact (show 0 < q.1 1 from hβ).ne'
  | 1 => exact (show q.1 1 < 0 from hβ).ne

/-- The middle plane has no points over the inner intervals. -/
theorem IsInnerSelection.missesPlanes (hg : IsInnerSelection g) :
    MissesPlanes (fun i => (roundIntervals n l i).reindex (g i)) roundTime
      ![⊥, ((0 : ℝ) : EReal), ⊤] := fun q hq j hj => by
  fin_cases j
  exacts [EReal.coe_ne_bot _ hj, hg.ne_zero hq (neg_eq_zero.1 (EReal.coe_injective hj)),
    EReal.coe_ne_top _ hj]

/-- The two sides of the annulus, as data. -/
def roundHalfTuple (l : ℕ) (hg : IsInnerSelection g) :
    FlatTuple (Cell.standard fun _ => 0) 2 k l 3 :=
  slabTuple (isTimeMap_round_univ (l := l) hg.isRoundSelection) monotone_bot_zero_top
    hg.missesPlanes

/-- The two sides of the annulus. -/
def roundHalves (l : ℕ) (hg : IsInnerSelection g) : FramedTuple 2 k l :=
  (roundHalfTuple l hg).framed

/-- **The two sides are idle** in the first direction. -/
theorem isIdle_roundHalfTuple (hg : IsInnerSelection g) : (roundHalfTuple l hg).IsIdle 0 :=
  fun _ hq w =>
    let ⟨v, hv⟩ := exists_fderiv_roundTime_eq (hg.ne_zero hq.2) w
    ⟨v, fun j _ => hv j⟩

/-- The framed bordisms under the two sides with a strand. -/
theorem framed_roundSides {a b : ℕ} (ha : a < len 0) (hb : b < len 1)
    {g : ∀ i, Fin (k i + 1) →o Fin (roundLength (len 2) i + 1)} (hg : IsInnerSelection g) :
    (roundSides ha hb hg).1.2.1 = roundHalves 0 hg := by
  refine FlatTuple.framed_congr rfl (fun β => Set.ext fun q => and_congr_left fun _ => ?_)
    fun _ _ => .of_forall fun _ => ⟨rfl, rfl⟩
  match β with
  | 0 => exact ⟨fun h => ⟨EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.2 (neg_neg_of_pos h)⟩,
      fun h => neg_neg_iff_pos.1 (EReal.coe_lt_coe_iff.1 h.2)⟩
  | 1 => exact ⟨fun h => ⟨EReal.coe_lt_coe_iff.2 (neg_pos_of_neg h), EReal.coe_lt_top _⟩,
      fun h => neg_pos.1 (EReal.coe_lt_coe_iff.1 h.1)⟩

end Supplements
