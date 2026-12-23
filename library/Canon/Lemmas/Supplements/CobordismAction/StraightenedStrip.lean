import Canon.Lemmas.Supplements.CobordismAction.StrandPlaces

/-!
# Straightening a strip with a strand

The first side of the middle part of the round plane is a strip with a strand.  On it the round
times can be moved to the coordinates of `ℝ³`, as the second time increases with the second
coordinate all the way.

## Main definitions

* `Supplements.straightenTuple`: the path.
* `Supplements.roundStrip`: the strip.

## Main results

* `Supplements.straightenTuple_zero`: the path begins at the strip.
-/

open scoped ContDiff Simplicial
open CategoryTheory HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {l n a b : ℕ} {k len : Fin 3 → ℕ}

section Straighten

/-- The times on the way from the round ones to the coordinates. -/
def straightenTime (q : (Fin 3 → ℝ) × (Fin (1 + 1) → ℝ)) : Fin 3 → ℝ :=
  ![(1 + ramp q.2) / 2 * q.1 0,
    (1 - ramp q.2) * (q.1 0 ^ 2 + q.1 1 ^ 2 - 1) + ramp q.2 * q.1 1, q.1 2]

/-- These times are smooth. -/
theorem contDiff_straightenTime : ContDiff ℝ ∞ straightenTime := by
  have h : ∀ i, ContDiff ℝ ∞ fun q : (Fin 3 → ℝ) × (Fin (1 + 1) → ℝ) => q.1 i := fun i =>
    (contDiff_apply ℝ ℝ i).comp contDiff_fst
  have ht : ContDiff ℝ ∞ fun q : (Fin 3 → ℝ) × (Fin (1 + 1) → ℝ) => ramp q.2 :=
    contDiff_ramp.comp contDiff_snd
  refine contDiff_pi.2 fun i => ?_
  match i with
  | 0 => exact ((contDiff_const.add ht).div_const 2).mul (h 0)
  | 1 => exact ((contDiff_const.sub ht).mul ((((h 0).pow 2).add ((h 1).pow 2)).sub
      contDiff_const)).add (ht.mul (h 1))
  | 2 => exact h 2

/-- The derivative of these times in a direction of `ℝ³`. -/
theorem fderiv_straightenTime (q : (Fin 3 → ℝ) × (Fin (1 + 1) → ℝ)) (v : Fin 3 → ℝ) :
    fderiv ℝ straightenTime q (v, 0) = ![(1 + ramp q.2) / 2 * v 0,
      (1 - ramp q.2) * (2 * q.1 0 * v 0 + 2 * q.1 1 * v 1) + ramp q.2 * v 1,
      v 2] := by
  have h := hasFDerivAt_pi'.1 ((contDiff_straightenTime.differentiable (by simp)) q).hasFDerivAt
  have h' := fun i => (h i).comp q.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 q.2)
  have p : ∀ i, HasFDerivAt (fun u : Fin 3 → ℝ => u i) (ContinuousLinearMap.proj i) q.1 :=
    fun i => hasFDerivAt_apply (𝕜 := ℝ) i q.1
  funext i
  match i with
  | 0 => exact DFunLike.congr_fun ((h' 0).unique ((p 0).const_mul ((1 + ramp q.2) / 2))) v
  | 1 => exact (DFunLike.congr_fun ((h' 1).unique ((((((p 0).pow 2).add ((p 1).pow 2)).sub_const
      1).const_mul (1 - ramp q.2)).add ((p 1).const_mul (ramp q.2)))) v).trans (by
        simp
        ring)
  | 2 => exact DFunLike.congr_fun ((h' 2).unique (p 2)) v

/-- The intervals over which the strip is cut when its times are the coordinates. -/
def flatIntervals (n l : ℕ) : ∀ i : Fin 3, IntSimplex (roundLength n i) l
  | 0 => (.constant ![-4, -11 / 16, -1 / 4, 2] ![-2, -5 / 8, 1 / 4, 4]
      (by norm_num [Fin.forall_fin_succ])
      (Fin.monotone_iff_le_succ.2 (by norm_num [Fin.forall_fin_succ]))
      (Fin.monotone_iff_le_succ.2 (by norm_num [Fin.forall_fin_succ])) : IntSimplex 3 l)
  | 1 => (.constant ![0, 1 / 2, 2] ![1 / 4, 1, 3] (by norm_num [Fin.forall_fin_succ])
      (Fin.monotone_iff_le_succ.2 (by norm_num [Fin.forall_fin_succ]))
      (Fin.monotone_iff_le_succ.2 (by norm_num [Fin.forall_fin_succ])) : IntSimplex 2 l)
  | 2 => HigherTangle.standardIntervals n l

/-- The weights with which the intervals move. -/
abbrev pathWeights : Fin (1 + 1) → ℝ :=
  fun i => ((i : ℕ) : ℝ)

/-- The intervals on the way. -/
def straightenIntervals (n : ℕ) (i : Fin 3) : IntSimplex (roundLength n i) 1 :=
  IntSimplex.conv pathWeights (roundIntervals n 1 i) (flatIntervals n 1 i)

variable {g : ∀ i, Fin (k i + 1) →o Fin (roundLength n i + 1)} {q : SpacePoint 1}

/-- The points of the strip on the way. -/
theorem mem_straighten (hg : IsInnerSelection g) (hq : flatTime straightenTime q ∈
      boxFamily fun i => (straightenIntervals n i).reindex (g i)) (h₀ : 0 ≤ q.1 1) :
    q.1 0 ∈ Set.Ioo (-11 / 16 : ℝ) (1 / 4) ∧ q.1 1 ∈ Set.Ioo (0 : ℝ) 3 ∧
      q.1 2 ∈ Set.Ioo (-3 : ℝ) (4 * n - 1) := by
  obtain ⟨ht₀, ht₁⟩ : ramp q.2.1 ∈ Set.Icc (0 : ℝ) 1 := ramp_mem_Icc _
  have h₁ : (1 - ramp q.2.1) * (-11 / 32) + ramp q.2.1 * (-11 / 16) <
      (1 + ramp q.2.1) / 2 * q.1 0 :=
    ((straightenIntervals n 0).a_mono 1 _ hg.1 q.2).trans_lt (hq 0).1
  have h₂ : (1 + ramp q.2.1) / 2 * q.1 0 <
      (1 - ramp q.2.1) * (1 / 8) + ramp q.2.1 * (1 / 4) :=
    (hq 0).2.trans_le ((straightenIntervals n 0).b_mono _ 2 hg.2.1 q.2)
  have h₃ : (1 - ramp q.2.1) * (-1 / 2) + ramp q.2.1 * (1 / 2) <
      (1 - ramp q.2.1) * (q.1 0 ^ 2 + q.1 1 ^ 2 - 1) + ramp q.2.1 * q.1 1 :=
    ((straightenIntervals n 1).a_mono (1 : Fin 3) _ (Fin.one_le_of_ne_zero hg.2.2)
      q.2).trans_lt (hq 1).1
  have h₄ : (1 - ramp q.2.1) * (q.1 0 ^ 2 + q.1 1 ^ 2 - 1) + ramp q.2.1 * q.1 1 <
      (1 - ramp q.2.1) * 3 + ramp q.2.1 * 3 :=
    (hq 1).2.trans_le ((straightenIntervals n 1).b_mono _ _ (Fin.le_last _) q.2)
  have h₅ : (1 - ramp q.2.1) * (4 * (((0 : Fin (n + 1)) : ℕ) : ℝ) - 3) +
      ramp q.2.1 * (4 * (((0 : Fin (n + 1)) : ℕ) : ℝ) - 3) < q.1 2 :=
    ((straightenIntervals n 2).a_mono _ _ (Fin.zero_le _) q.2).trans_lt (hq 2).1
  have h₆ : q.1 2 < (1 - ramp q.2.1) * (4 * (((Fin.last n : Fin (n + 1)) : ℕ) : ℝ) - 1) +
      ramp q.2.1 * (4 * (((Fin.last n : Fin (n + 1)) : ℕ) : ℝ) - 1) :=
    (hq 2).2.trans_le ((straightenIntervals n 2).b_mono _ _ (Fin.le_last _) q.2)
  rw [Fin.val_zero, Nat.cast_zero] at h₅
  rw [Fin.val_last] at h₆
  generalize ramp q.2.1 = t at *
  have h₇ : -11 / 16 < q.1 0 := by nlinarith
  have h₈ : q.1 0 < 1 / 4 := by nlinarith
  refine ⟨⟨h₇, h₈⟩, ⟨?_, ?_⟩, by linarith, by linarith⟩
  · refine h₀.lt_of_ne fun h => ?_
    rw [← h] at h₃
    nlinarith
  · by_contra h
    have h₉ : 0 ≤ q.1 0 ^ 2 + q.1 1 ^ 2 - 1 - 3 := by nlinarith [sq_nonneg (q.1 0)]
    linarith [mul_nonneg (sub_nonneg.2 ht₁) h₉, mul_nonneg ht₀ (sub_nonneg.2 (not_lt.1 h))]

/-- The times of the strip on the way are independent. -/
theorem isTimeMap_straighten (hg : IsInnerSelection g) :
    IsTimeMap (fun i => (straightenIntervals n i).reindex (g i)) straightenTime
      (planeSides 1 0) where
  smooth := contDiff_straightenTime
  isOpen := isOpen_planeSides 0
  isClosed q hq hbox := by
    have h : planeSides 1 0 ⊆ {q | 0 ≤ q.1 1} := fun q (hq : 0 < q.1 1) => hq.le
    exact (mem_straighten hg hbox (closure_minimal h (isClosed_le continuous_const
      ((continuous_apply 1).comp continuous_fst)) hq)).2.1.1
  bounded := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin 3 → ℝ)) (r := 4 * n + 3)).subset ?_
    rintro _ ⟨q, ⟨hq, hbox⟩, rfl⟩
    obtain ⟨⟨h₀, h₁⟩, ⟨h₂, h₃⟩, h₄, h₅⟩ := mem_straighten hg hbox (le_of_lt hq)
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    exact fun i => match i with
      | 0 => abs_le.2 ⟨by linarith, by linarith⟩
      | 1 => abs_le.2 ⟨by linarith, by linarith⟩
      | 2 => abs_le.2 ⟨by linarith, by linarith⟩
  cut i j q hq _ _ w := by
    obtain ⟨ht₀, ht₁⟩ : ramp q.2.1 ∈ Set.Icc (0 : ℝ) 1 := ramp_mem_Icc _
    have h₁ : 0 < q.1 1 := hq.1
    have h₂ : 0 < (1 - ramp q.2.1) * (2 * q.1 1) + ramp q.2.1 := by
      rcases ht₀.eq_or_lt with h | h
      · rw [← h]
        linarith
      · have := mul_nonneg (sub_nonneg.2 ht₁) h₁.le
        linarith
    have h₃ : 0 < (1 + ramp q.2.1) / 2 := by linarith
    simp only [fderiv_straightenTime]
    refine ⟨![w 0 / ((1 + ramp q.2.1) / 2), (w 1 - (1 - ramp q.2.1) * (2 * q.1 0 *
      (w 0 / ((1 + ramp q.2.1) / 2)))) / ((1 - ramp q.2.1) * (2 * q.1 1) +
        ramp q.2.1), w 2], fun j' _ => ?_⟩
    match j' with
    | 0 => exact mul_div_cancel₀ _ h₃.ne'
    | 1 =>
      have key : ∀ t x y r s u : ℝ, (1 - t) * (2 * y) + t ≠ 0 →
          s = (r - (1 - t) * (2 * x * u)) / ((1 - t) * (2 * y) + t) →
            (1 - t) * (2 * x * u + 2 * y * s) + t * s = r := fun t x y r s u h hs => by
        have h' := (eq_div_iff h).1 hs
        linarith
      exact key _ _ _ _ _ _ h₂.ne' rfl
    | 2 => rfl

/-- The strand avoids the cuts on the way. -/
theorem straighten_avoids (hq : q ∈ strandTube (1 / 8) fun i _ => sidePlace i) {i : Fin 3}
    (hi : i ≠ 2) (x : Fin (roundLength n i + 1)) :
    ¬ ((straightenIntervals n i).a x q.2 ≤ straightenTime (q.1, q.2.1) i ∧
      straightenTime (q.1, q.2.1) i ≤ (straightenIntervals n i).b x q.2) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨ht₀, ht₁⟩ : ramp q.2.1 ∈ Set.Icc (0 : ℝ) 1 := ramp_mem_Icc _
  obtain ⟨⟨h₃, h₄⟩, h₅, h₆⟩ := mem_strandTube_sidePlace hq
  match i with
  | 0 =>
    rcases le_or_gt x (1 : Fin 4) with hx | hx
    · have h : (1 + ramp q.2.1) / 2 * q.1 0 ≤
          (1 - ramp q.2.1) * (-5 / 16) + ramp q.2.1 * (-5 / 8) :=
        h₂.trans ((straightenIntervals n 0).b_mono x 1 hx q.2)
      nlinarith
    · have h : (1 - ramp q.2.1) * (-1 / 8) + ramp q.2.1 * (-1 / 4) ≤
          (1 + ramp q.2.1) / 2 * q.1 0 :=
        ((straightenIntervals n 0).a_mono 2 x (Fin.add_one_le_of_lt hx) q.2).trans h₁
      nlinarith
  | 1 =>
    have h₇ : |q.1 1 - 3 / 2| < 1 / 8 := hq.2
    rw [abs_lt] at h₇
    rcases le_or_gt x (1 : Fin 3) with hx | hx
    · have h : (1 - ramp q.2.1) * (q.1 0 ^ 2 + q.1 1 ^ 2 - 1) + ramp q.2.1 * q.1 1 ≤
          (1 - ramp q.2.1) * (1 / 2) + ramp q.2.1 * 1 :=
        h₂.trans ((straightenIntervals n 1).b_mono x 1 hx q.2)
      nlinarith
    · have h : (1 - ramp q.2.1) * 2 + ramp q.2.1 * 2 ≤
          (1 - ramp q.2.1) * (q.1 0 ^ 2 + q.1 1 ^ 2 - 1) + ramp q.2.1 * q.1 1 :=
        ((straightenIntervals n 1).a_mono 2 x (Fin.add_one_le_of_lt hx) q.2).trans h₁
      nlinarith
  | 2 => exact hi rfl

end Straighten

/-- The data of the strip on the way. -/
def straightenTuple (ha : a < len 0) (hb : b < len 1)
    {g : ∀ i, Fin (k i + 1) →o Fin (roundLength (len 2) i + 1)} (hg : IsInnerSelection g) :
    FlatTuple (Cell.standard len) 1 k 1 3 :=
  have hU : (⋃ _ : Fin 1, planeSides 1 0) = planeSides 1 0 := Set.iUnion_const _
  have h := isTimeMap_straighten hg
  { op := toVertex len 1
    I := fun i => (straightenIntervals (len 2) i).reindex (g i)
    time := straightenTime
    place := Prod.fst
    read := Prod.fst
    coord := strandCoord a b (1 / 8) (fun i _ => sidePlace i) Prod.fst
    tube := strandTube (1 / 8) fun i _ => sidePlace i
    part := fun _ => planeSides 1 0
    isOpen_part := fun _ => isOpen_planeSides 0
    disjoint := Subsingleton.pairwise
    isTimeMap := by rwa [hU]
    isPositionMap := by
      rw [hU]
      exact h.isPositionMap
    isStraightPicture := by
      have hε : (0 : ℝ) < 1 / 8 := by norm_num
      have hc : ∀ i : Fin 2, ContDiff ℝ ∞ fun _ : Fin (1 + 1) → ℝ => sidePlace i := fun _ =>
        contDiff_const
      rw [hU, ← gapTube_strandCoord (a := a) (b := b) (χ := Prod.fst) hε]
      exact isStraightPicture_gap_of_time _ ha hb (contDiff_strandCoord hc contDiff_fst) rfl
        (fun q _ i hi => (coordinateSlope_strandCoord hc _ hi).symm ▸ inv_pos.2 hε)
        contDiff_straightenTime (fun _ => rfl) (g 2)
        (congrArg (IntSimplex.reindex (g 2)) (IntSimplex.conv_self _ _)) fun q hq i hi j =>
          straighten_avoids (gapTube_strandCoord (a := a) (b := b) (χ := Prod.fst) hε ▸ hq.2) hi
            (g i j) }

section Ends

variable (ha : a < len 0) (hb : b < len 1)
  {g : ∀ i, Fin (k i + 1) →o Fin (roundLength (len 2) i + 1)} (hg : IsInnerSelection g)

/-- The first side alone, a strip with the strand. -/
def roundStrip : PictureTuple (Cell.standard len) 1 k 0 :=
  (roundSides ha hb hg).gamma ![0, 1, 0]

/-- The path begins at the strip. -/
theorem straightenTuple_zero {f : Fin (0 + 1) →o Fin (1 + 1)} (hf : f 0 = 0) :
    ((straightenTuple ha hb hg).spatial f).toTuple = roundStrip ha hb hg := by
  have ht : ∀ s : ExtSimplex 0, ramp (ExtSimplex.pushforward f s.1) = 0 := fun s => by
    rw [ramp_vertex, hf]
    exact Nat.cast_zero
  refine Eq.trans ?_ (FlatTuple.toTuple_gamma _ _)
  refine FlatTuple.toTuple_congr rfl (funext fun i => ?_) (fun u s => ?_) (fun _ _ => rfl)
    (fun i t s => ?_) (fun β => congrArg _ ?_) fun _ _ _ => Iff.rfl
  · exact congrArg (IntSimplex.reindex (g i)) ((IntSimplex.conv_spatial f _ _ _).trans
      ((IntSimplex.conv_eq_left (fun j => by
        rw [Function.comp_apply, Subsingleton.elim (α := Fin 1) j 0, hf]
        exact Nat.cast_zero) _ _).trans (roundIntervals_spatial f i)))
  · change ![(1 + ramp (ExtSimplex.pushforward f s.1)) / 2 * u 0,
      (1 - ramp (ExtSimplex.pushforward f s.1)) * (u 0 ^ 2 + u 1 ^ 2 - 1) +
        ramp (ExtSimplex.pushforward f s.1) * u 1, u 2] =
      ![u 0 / 2, u 0 ^ 2 + u 1 ^ 2 - 1, u 2]
    rw [ht]
    congr 1
    · ring
    · congr 1
      ring
  · match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  · obtain rfl := Subsingleton.elim β 0
    refine Set.ext fun q => ⟨fun hq => Set.mem_iUnion₂.2 ⟨0, rfl, hq⟩, fun hq => ?_⟩
    obtain ⟨γ, hγ, hq⟩ := Set.mem_iUnion₂.1 hq
    match γ with
    | 0 => exact hq
    | 1 => exact absurd hγ (by decide)

end Ends

end Supplements
