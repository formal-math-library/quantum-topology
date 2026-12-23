/-
Legs at a wall that are graphs over the distance from it.
-/
import Canon.Lemmas.Skein.SLnCut.Vertical
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Staged legs

A staged leg is a graph over the distance `x` from the wall: near the wall it follows given
functions `Y` and `H` for its position along the wall and its height, then it moves along the
wall to its line and finally descends to height `0`.  Legs with constant `Y` and `H` are level.

## Main definitions

* `Skein.WallTangle.stagedTangle`, `Skein.WallTangle.levelTangle`: tangles of staged legs.

## Main results

* `Skein.WallTangle.isTangle_staged`: when staged legs form a tangle.
* `Skein.WallTangle.frames_staged`: their oriented framed points.
-/

open scoped Manifold ContDiff Topology
open Set Real

noncomputable section

namespace Skein

namespace WallTangle

open WebPicture

variable {n k : ℕ}

/-- The position along the wall of a staged leg at the distance `x`. -/
def stageY (Y : ℝ → ℝ) (l x : ℝ) : ℝ :=
  Y x + (l - Y x) * smoothTransition (x - 1)

/-- The height of a staged leg at the distance `x`. -/
def stageH (H : ℝ → ℝ) (x : ℝ) : ℝ :=
  H x * smoothTransition (5 / 2 - x)

/-- The point of a staged leg at the distance `x`. -/
def stagePoint (Y H : ℝ → ℝ) (l x : ℝ) : ModelVec :=
  (!₂[x, stageY Y l x], stageH H x)

/-- The velocity of a staged leg with respect to the distance. -/
def stageVelocity (Y H : ℝ → ℝ) (l x : ℝ) : ModelVec :=
  (!₂[1, deriv (stageY Y l) x], deriv (stageH H) x)

/-- The staged legs with the functions `Y i`, `H i`, the lines `line i` and the states `st i` at
the wall, the end `side i` of the leg `i` being on the wall. -/
def stagedTangle (side : Fin k → Bool) (line : Fin k → ℝ) (Y H : Fin k → ℝ → ℝ)
    (st : Fin k → Fin n) : Data n k 0 :=
  vertical (Sum.elim (fun i τ => stagePoint (Y i) (H i) (line i) (4 * depth (side i) τ))
    fun a => a.elim0) (Sum.elim (fun i _ => st i) fun a => a.elim0)

/-- The legs at the constant positions `a` along the wall and heights `h` near it. -/
def levelTangle (side : Fin k → Bool) (line a h : Fin k → ℝ) (st : Fin k → Fin n) : Data n k 0 :=
  stagedTangle side line (fun i _ => a i) (fun i _ => h i) st

/-- Up to distance `1` a staged leg follows the given position along the wall. -/
theorem stageY_of_le {Y : ℝ → ℝ} {l x : ℝ} (hx : x ≤ 1) : stageY Y l x = Y x := by
  simp [stageY, smoothTransition.zero_of_nonpos (sub_nonpos.2 hx)]

/-- From distance `2` on a staged leg is on its line. -/
theorem stageY_of_ge {Y : ℝ → ℝ} {l x : ℝ} (hx : 2 ≤ x) : stageY Y l x = l := by
  simp [stageY, smoothTransition.one_of_one_le (show 1 ≤ x - 1 by linarith)]

/-- Up to distance `3 / 2` a staged leg follows the given height. -/
theorem stageH_of_le {H : ℝ → ℝ} {x : ℝ} (hx : x ≤ 3 / 2) : stageH H x = H x := by
  simp [stageH, smoothTransition.one_of_one_le (show 1 ≤ 5 / 2 - x by linarith)]

/-- From distance `5 / 2` on a staged leg has height `0`. -/
theorem stageH_of_ge {H : ℝ → ℝ} {x : ℝ} (hx : 5 / 2 ≤ x) : stageH H x = 0 := by
  simp [stageH, smoothTransition.zero_of_nonpos (sub_nonpos.2 hx)]

/-- The position of a staged leg along the wall is smooth if the given one is. -/
theorem contDiff_stageY {Y : ℝ → ℝ} (hY : ContDiff ℝ ∞ Y) (l : ℝ) :
    ContDiff ℝ ∞ (stageY Y l) :=
  hY.add ((contDiff_const.sub hY).mul
    (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))

/-- The height of a staged leg is smooth if the given one is. -/
theorem contDiff_stageH {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (stageH H) :=
  hH.mul (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

/-- A staged leg is a smooth curve in the distance from the wall. -/
theorem contDiff_stagePoint {Y H : ℝ → ℝ} (hY : ContDiff ℝ ∞ Y) (hH : ContDiff ℝ ∞ H) (l : ℝ) :
    ContDiff ℝ ∞ (stagePoint Y H l) := by
  refine ContDiff.prodMk ?_ (contDiff_stageH hH)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_id
  · exact contDiff_stageY hY l

/-- The velocity of a staged leg is the derivative of its point by the distance. -/
theorem hasDerivAt_stagePoint {Y H : ℝ → ℝ} (hY : ContDiff ℝ ∞ Y) (hH : ContDiff ℝ ∞ H)
    (l x : ℝ) : HasDerivAt (stagePoint Y H l) (stageVelocity Y H l x) x := by
  have hy := ((contDiff_stageY hY l).differentiable (by simp) x).hasDerivAt
  have hh := ((contDiff_stageH hH).differentiable (by simp) x).hasDerivAt
  refine HasDerivAt.prodMk ?_ hh
  have h : HasDerivAt (fun u => ![u, stageY Y l u]) ![1, deriv (stageY Y l) x] x :=
    hasDerivAt_pi.2 (Fin.forall_fin_two.2 ⟨hasDerivAt_id x, hy⟩)
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.hasFDerivAt.comp_hasDerivAt x h

/-- Four times the depth has derivative `4` or `-4` by the time, by the end. -/
theorem hasDerivAt_depth (b : Bool) (τ : ℝ) :
    HasDerivAt (fun τ => 4 * depth b τ) (bif b then (-4 : ℝ) else 4) τ := by
  cases b
  · simpa [depth] using (hasDerivAt_id τ).const_mul (4 : ℝ)
  · simpa [depth] using ((hasDerivAt_id τ).const_sub 1).const_mul (4 : ℝ)

/-- The derivative of a staged leg by the time of the piece, by the chain rule. -/
theorem hasDerivAt_stagedLeg {Y H : ℝ → ℝ} (hY : ContDiff ℝ ∞ Y) (hH : ContDiff ℝ ∞ H) (l : ℝ)
    (b : Bool) (τ : ℝ) :
    HasDerivAt (fun τ => stagePoint Y H l (4 * depth b τ))
      ((bif b then (-4 : ℝ) else 4) • stageVelocity Y H l (4 * depth b τ)) τ :=
  (hasDerivAt_stagePoint hY hH l _).scomp τ (hasDerivAt_depth b τ)

/-- The depth of a time in the unit interval is in the unit interval. -/
theorem depth_mem {b : Bool} {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : depth b τ ∈ Icc (0 : ℝ) 1 := by
  cases b
  · exact hτ
  · exact ⟨sub_nonneg.2 hτ.2, by simp only [depth, cond_true]; linarith [hτ.1]⟩

/-- The depth from an end determines the time. -/
theorem depth_injective (b : Bool) : Function.Injective (depth b) := by
  intro s t h
  cases b <;> simpa [depth] using h

/-- Staged legs form a tangle if their lines are different, their heights on the wall are
different, and for `x ≤ 2` two legs differ in `H` or are ordered in `Y` as their lines are. -/
theorem isTangle_staged {side : Fin k → Bool} {line : Fin k → ℝ} {Y H : Fin k → ℝ → ℝ}
    {st : Fin k → Fin n} (hY : ∀ i, ContDiff ℝ ∞ (Y i)) (hH : ∀ i, ContDiff ℝ ∞ (H i))
    (hl : ∀ i, |line i| ≤ 3) (hYb : ∀ i, ∀ x ∈ Icc (0 : ℝ) 2, |Y i x| ≤ 3)
    (hHb : ∀ i, ∀ x ∈ Icc (0 : ℝ) 3, |H i x| ≤ 3) (hline : Function.Injective line)
    (hwall : Function.Injective fun i => H i 0)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ Icc (0 : ℝ) 2,
      H i x ≠ H j x ∨ 0 < (Y i x - Y j x) * (line i - line j)) :
    IsTangle side line (stagedTangle side line Y H st) := by
  have hx : ∀ i τ, (stagePoint (Y i) (H i) (line i) (4 * depth (side i) τ)).1 0 =
      4 * depth (side i) τ := fun i τ => rfl
  refine isTangle_vertical (fun a => ?_) (fun a t ht => ?_) (fun a t ht => ?_) (fun i t ht hd => ?_)
    (fun i t ht hd => ?_) (fun a => a.elim0) (fun a a' t ht t' ht' he => ?_) (fun x hx' => ?_)
    fun x y hx' hy he => ?_
  · rcases a with i | a
    · exact fun τ hτ => ((contDiff_stagePoint (hY i) (hH i) (line i)).comp (contDiff_const.mul
        (show ContDiff ℝ ∞ (depth (side i)) by
          cases side i
          · exact contDiff_id
          · exact contDiff_const.sub contDiff_id))).contDiffAt.contDiffWithinAt
    · exact a.elim0
  · rcases a with i | a
    · simp only [Sum.elim_inl]
      rw [(hasDerivAt_stagedLeg (hY i) (hH i) (line i) (side i) t).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc one_pos t ht)]
      intro h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
      cases hs : side i <;> simp [stageVelocity, hs] at h0
    · exact a.elim0
  · rcases a with i | a
    · show 0 < 4 * depth (side i) t
      cases side i <;> simp [depth] <;> linarith [ht.1, ht.2]
    · exact a.elim0
  · show stagePoint _ _ _ _ = _
    rw [stagePoint, stageY_of_ge (by linarith), stageH_of_ge (by linarith)]
  · show stagePoint _ _ _ _ ∈ box
    set x := 4 * depth (side i) t with hxd
    have hx0 : 0 ≤ x := by linarith [(depth_mem (b := side i) ht).1]
    have hx3 : x ≤ 3 := by linarith
    have hs := smoothTransition.nonneg (x - 1)
    have hs' := smoothTransition.le_one (x - 1)
    refine ⟨hx0, fun l => ?_, ?_⟩
    · fin_cases l
      · show |x| ≤ 3
        rwa [abs_of_nonneg hx0]
      · show |stageY (Y i) (line i) x| ≤ 3
        rcases le_total x 2 with h2 | h2
        · have ha := abs_le.1 (hYb i x ⟨hx0, h2⟩)
          have hb := abs_le.1 (hl i)
          rw [abs_le, stageY]
          constructor <;> nlinarith
        · rw [stageY_of_ge h2]
          exact hl i
    · show |H i x * _| ≤ 3
      rw [abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (smoothTransition.le_one _)).trans
        (hHb i x ⟨hx0, hx3⟩)
  · rcases a with i | a
    swap
    · exact a.elim0
    rcases a' with j | a'
    swap
    · exact a'.elim0
    simp only [Sum.elim_inl] at he
    obtain ⟨h1, h3⟩ := Prod.ext_iff.1 he
    have hxx : 4 * depth (side i) t = 4 * depth (side j) t' :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h1
    have h2 : stageY (Y i) (line i) (4 * depth (side i) t) =
        stageY (Y j) (line j) (4 * depth (side i) t) := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1
      rw [hxx]
      simpa [stagePoint, hxx] using this
    have h4 : stageH (H i) (4 * depth (side i) t) = stageH (H j) (4 * depth (side i) t) := by
      simpa [stagePoint, hxx] using h3
    by_cases hij : i = j
    · subst hij
      exact ⟨rfl, depth_injective _ (mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0) hxx)⟩
    exfalso
    set x := 4 * depth (side i) t
    have hx0 : 0 ≤ x := mul_nonneg (by norm_num) (depth_mem ht).1
    rcases le_total 2 x with hx2 | hx2
    · rw [stageY_of_ge hx2, stageY_of_ge hx2] at h2
      exact hij (hline h2)
    · have hpos : 0 < smoothTransition (5 / 2 - x) :=
        smoothTransition.pos_of_pos (by linarith)
      have hHe : H i x = H j x := mul_right_cancel₀ hpos.ne' h4
      have hp := (hsep i j hij x ⟨hx0, hx2⟩).resolve_left fun h => h hHe
      have hs := smoothTransition.nonneg (x - 1)
      have hs' := smoothTransition.le_one (x - 1)
      have hl2 : 0 < (line i - line j) ^ 2 := by
        have hne : line i - line j ≠ 0 := sub_ne_zero.2 fun h => hij (hline h)
        positivity
      simp only [stageY] at h2
      have heq : (Y i x - Y j x) * (1 - smoothTransition (x - 1)) +
          (line i - line j) * smoothTransition (x - 1) = 0 := by linear_combination h2
      have h5 : (Y i x - Y j x) * (line i - line j) * (1 - smoothTransition (x - 1)) +
          (line i - line j) ^ 2 * smoothTransition (x - 1) = 0 := by
        linear_combination (line i - line j) * heq
      rcases hs.lt_or_eq with hs0 | hs0
      · nlinarith [mul_pos hl2 hs0, mul_nonneg hp.le (sub_nonneg.2 hs')]
      · rw [← hs0] at h5
        linarith
  · obtain ⟨i | a, b⟩ := x
    · obtain rfl : b = side i := hx'
      show 4 * depth (side i) (endTime (side i)) = 0
      rw [depth_endTime, mul_zero]
    · exact a.elim0
  · obtain ⟨i | a, b⟩ := x
    swap
    · exact a.elim0
    obtain ⟨j | a', b'⟩ := y
    swap
    · exact a'.elim0
    obtain rfl : b = side i := hx'
    obtain rfl : b' = side j := hy
    simp only [Sum.elim_inl, stagePoint, depth_endTime, mul_zero,
      stageH_of_le (show (0 : ℝ) ≤ 3 / 2 by norm_num)] at he
    obtain rfl := hwall he
    rfl

/-- The oriented framed points of staged legs. -/
theorem frames_staged {side : Fin k → Bool} {line : Fin k → ℝ} {Y H : Fin k → ℝ → ℝ}
    {st : Fin k → Fin n} (hY : ∀ i, ContDiff ℝ ∞ (Y i)) (hH : ∀ i, ContDiff ℝ ∞ (H i)) :
    frames (stagedTangle side line Y H st) = ⋃ i, ⋃ x ∈ Icc (0 : ℝ) 4,
      upPairs (stagePoint (Y i) (H i) (line i) x)
        ((bif side i then (-1 : ℝ) else 1) • stageVelocity (Y i) (H i) (line i) x) := by
  rw [stagedTangle, frames_vertical
    (pos' := Sum.elim (fun i τ => (bif side i then (-4 : ℝ) else 4) •
      stageVelocity (Y i) (H i) (line i) (4 * depth (side i) τ)) fun a => a.elim0)
    (fun a t ht => ?_) (fun a t ht => ?_)]
  · have key : ∀ i : Fin k, (⋃ τ ∈ Icc (0 : ℝ) 1,
        upPairs (stagePoint (Y i) (H i) (line i) (4 * depth (side i) τ))
          ((bif side i then (-4 : ℝ) else 4) •
            stageVelocity (Y i) (H i) (line i) (4 * depth (side i) τ))) =
        ⋃ x ∈ Icc (0 : ℝ) 4, upPairs (stagePoint (Y i) (H i) (line i) x)
          ((bif side i then (-1 : ℝ) else 1) • stageVelocity (Y i) (H i) (line i) x) := by
      intro i
      have hscale : ∀ p v : ModelVec, upPairs p ((bif side i then (-4 : ℝ) else 4) • v) =
          upPairs p ((bif side i then (-1 : ℝ) else 1) • v) := fun p v => by
        rw [← upPairs_smul p ((bif side i then (-1 : ℝ) else 1) • v) (by norm_num : (0 : ℝ) < 4),
          smul_smul]
        cases side i <;> norm_num
      simp only [hscale]
      refine subset_antisymm (iUnion₂_subset fun τ hτ => ?_) (iUnion₂_subset fun x hx => ?_)
      · exact fun p hp => mem_iUnion₂.2 ⟨_, ⟨mul_nonneg (by norm_num) (depth_mem hτ).1,
          by linarith [(depth_mem (b := side i) hτ).2]⟩, hp⟩
      · refine fun p hp => mem_iUnion₂.2 ⟨bif side i then 1 - x / 4 else x / 4, ?_, ?_⟩
        · cases side i <;> simp <;> constructor <;> linarith [hx.1, hx.2]
        · have he : 4 * depth (side i) (bif side i then 1 - x / 4 else x / 4) = x := by
            cases side i <;> simp only [depth, cond_true, cond_false] <;> ring
          rw [he]
          exact hp
    rw [iUnion_sum, iUnion_of_empty (s := fun a : Fin 0 => _), union_empty]
    simp only [Sum.elim_inl]
    exact iUnion_congr key
  · rcases a with i | a
    · exact (hasDerivAt_stagedLeg (hY i) (hH i) (line i) (side i) t).hasDerivWithinAt
    · exact a.elim0
  · rcases a with i | a
    · exact mul_nonneg (by norm_num) (depth_mem ht).1
    · exact a.elim0

/-- The end points of staged legs with the state `l`. -/
theorem states_staged {side : Fin k → Bool} {line : Fin k → ℝ} {Y H : Fin k → ℝ → ℝ}
    {st : Fin k → Fin n} (l : Fin n) :
    states side (stagedTangle side line Y H st) l =
      {p | ∃ i, st i = l ∧ p = modelPoint (!₂[0, Y i 0], H i 0)} := by
  have hp : ∀ i, stagePoint (Y i) (H i) (line i) (4 * depth (side i) (endTime (side i))) =
      (!₂[0, Y i 0], H i 0) := fun i => by
    rw [depth_endTime, mul_zero, stagePoint, stageY_of_le zero_le_one,
      stageH_of_le (by norm_num)]
  ext p
  constructor
  · rintro ⟨⟨i | a, b⟩, hb, -, rfl, rfl⟩
    · obtain rfl : b = side i := hb
      exact ⟨i, rfl, congrArg modelPoint (hp i)⟩
    · exact a.elim0
  · rintro ⟨i, rfl, rfl⟩
    refine ⟨(.inl i, side i), rfl, ?_, congrArg modelPoint (hp i), rfl⟩
    show 4 * depth (side i) (endTime (side i)) = 0
    rw [depth_endTime, mul_zero]

/-- Staged legs have no vertices. -/
theorem vertices_staged {side : Fin k → Bool} {line : Fin k → ℝ} {Y H : Fin k → ℝ → ℝ}
    {st : Fin k → Fin n} : vertices side (stagedTangle side line Y H st) = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun p ⟨⟨a, b⟩, hb, hpos, _⟩ => ?_
  rcases a with i | a
  · obtain rfl : b = side i := hb
    change 0 < 4 * depth (side i) (endTime (side i)) at hpos
    rw [depth_endTime, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  · exact a.elim0

end WallTangle

end Skein
