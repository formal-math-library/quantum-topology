import Canon.Lemmas.Supplements.CobordismAction.FlatCones
import Canon.Lemmas.Supplements.CobordismAction.StrandPlaces

/-!
# Paths between flat discs with a strand

The disc with a strand in its middle, half of the first coordinate as its first time and the square
of the distance from the strand, up to a constant, as its second time is joined to the flat disc
whose first time is constant.

## Main definitions

* `Supplements.discPath`: the path.

## Main results

* `Supplements.π₀_flatDisc`: the two discs are in one component.
-/

open scoped ContDiff Simplicial
open CategoryTheory Opposite CobordismSingularities HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {len : Fin 3 → ℕ}

/-- The selection of the intervals beyond the disc and of one interval of the last direction. -/
structure IsDiscSelection (j : Fin (len 2 + 1))
    (g : ∀ i, Fin ((morphismIndex 3 2 i).len + 1) →o Fin (roundLength (len 2) i + 1)) : Prop where
  /-- The first and the last interval of the first direction. -/
  fst : ∀ i, g 0 i = if (i : ℕ) = 0 then (0 : Fin 4) else (3 : Fin 4)
  /-- The first and the last interval of the second direction. -/
  snd : ∀ i, g 1 i = if (i : ℕ) = 0 then (0 : Fin 3) else (2 : Fin 3)
  /-- The interval `j` of the last direction. -/
  last : ∀ i, g 2 i = j

variable {v : GapStrand len}
  {g : ∀ i, Fin ((morphismIndex 3 2 i).len + 1) →o Fin (roundLength (len 2) i + 1)}

/-- The intervals of the path. -/
def discPathIntervals
    (g : ∀ i, Fin ((morphismIndex 3 2 i).len + 1) →o Fin (roundLength (len 2) i + 1)) (i : Fin 3) :
    IntSimplex (morphismIndex 3 2 i).len 1 :=
  .conv (fun i => ((i : ℕ) : ℝ)) ((roundIntervals (len 2) 1 i).reindex (g i))
    ((coneIntervals 3 1 i).spatial fun _ => 0)

/-- The times of the path. -/
def discPathTime (q : (Fin 3 → ℝ) × (Fin 2 → ℝ)) : Fin 3 → ℝ :=
  ![(1 - ramp q.2) * (q.1 0 / 2) + ramp q.2 * (1 / 2),
    (1 - ramp q.2) * (q.1 0 ^ 2 + q.1 1 ^ 2 - 1) +
      ramp q.2 * (1 / 2 + (q.1 0 ^ 2 + q.1 1 ^ 2) / 32), q.1 2]

/-- The times are smooth. -/
theorem contDiff_discPathTime : ContDiff ℝ ∞ discPathTime := by
  have hi : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) => q.1 i := fun i =>
    (contDiff_apply ℝ ℝ i).comp contDiff_fst
  have hσ : ContDiff ℝ ∞ fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) => ramp q.2 :=
    contDiff_ramp.comp contDiff_snd
  refine contDiff_pi.2 fun d => ?_
  have h₀ := hi 0
  have h₁ := hi 1
  have h₂ := hi 2
  fin_cases d
  · change ContDiff ℝ ∞ fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) =>
      (1 - ramp q.2) * (q.1 0 / 2) + ramp q.2 * (1 / 2)
    fun_prop
  · change ContDiff ℝ ∞ fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) =>
      (1 - ramp q.2) * (q.1 0 ^ 2 + q.1 1 ^ 2 - 1) +
        ramp q.2 * (1 / 2 + (q.1 0 ^ 2 + q.1 1 ^ 2) / 32)
    fun_prop
  · exact h₂

/-- The derivative of the times in a direction of `ℝ³`. -/
theorem fderiv_discPathTime (q : (Fin 3 → ℝ) × (Fin 2 → ℝ)) (v : Fin 3 → ℝ) :
    fderiv ℝ discPathTime q (v, 0) = ![(1 - ramp q.2) * (v 0 / 2),
      ((1 - ramp q.2) * 2 + ramp q.2 / 16) * (q.1 0 * v 0 + q.1 1 * v 1), v 2] := by
  obtain ⟨u, s⟩ := q
  have h := hasFDerivAt_pi'.1 ((contDiff_discPathTime.differentiable (by simp)) (u, s)).hasFDerivAt
  have hu : ∀ i, HasFDerivAt (fun u : Fin 3 → ℝ => u i) (ContinuousLinearMap.proj i) u := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt
  have hs := fun i => (h i).comp u (hasFDerivAt_prodMk_left (𝕜 := ℝ) u s)
  funext i
  fin_cases i
  · refine (DFunLike.congr_fun ((hs 0).unique ((((hu 0).mul_const 2⁻¹).const_mul
      (1 - ramp s)).add_const (ramp s * (1 / 2)))) v).trans ?_
    simp [div_eq_inv_mul]
  · refine (DFunLike.congr_fun ((hs 1).unique (((((hu 0).pow 2).add ((hu 1).pow 2)).sub_const
      1).const_mul (1 - ramp s) |>.add ((((((hu 0).pow 2).add ((hu 1).pow 2)).mul_const
        32⁻¹).const_add (1 / 2)).const_mul (ramp s)))) v).trans ?_
    simp
    ring
  · exact DFunLike.congr_fun ((hs 2).unique (hu 2)) v

section Intervals

variable (hg : IsDiscSelection v.2 g) {q : SpacePoint 1}

include hg

/-- The points over the box of the path. -/
theorem discPath_of_mem_box (hq : flatTime discPathTime q ∈ boxFamily (discPathIntervals g)) :
    (q.1 0 ^ 2 + q.1 1 ^ 2) * (1 - ramp q.2.1 + ramp q.2.1 / 32) <
        (1 - ramp q.2.1) * 4 + ramp q.2.1 / 2 ∧
      (1 - ramp q.2.1) * (4 * v.2 - 3) < q.1 2 ∧
        q.1 2 < (1 - ramp q.2.1) * (4 * v.2 - 1) + ramp q.2.1 := by
  let s : ExtSimplex 0 := ExtSimplex.map (fun _ => 0) q.2
  have h₁ := (hq 1).2
  have h₂ := hq 2
  change _ < (1 - ramp q.2.1) * (levelIntervals 1).b (g 1 (Fin.last _)) q.2 +
    ramp q.2.1 * (coneIntervals 3 1 1).b (Fin.last _) s at h₁
  change (1 - ramp q.2.1) * (4 * (((g 2 0 : Fin (len 2 + 1)) : ℕ) : ℝ) - 3) +
      ramp q.2.1 * (coneIntervals 3 1 2).a 0 s < q.1 2 ∧
    q.1 2 < (1 - ramp q.2.1) * (4 * (((g 2 (Fin.last _) : Fin (len 2 + 1)) : ℕ) : ℝ) - 1) +
      ramp q.2.1 * (coneIntervals 3 1 2).b (Fin.last _) s at h₂
  rw [(SingularityDatum.coneIntervals_span (n := 3) (k := 1) 2 _).1,
    (SingularityDatum.coneIntervals_span (n := 3) (k := 1) 2 _).2, hg.last, hg.last] at h₂
  rw [(SingularityDatum.coneIntervals_span (n := 3) (k := 1) 1 _).2, hg.snd] at h₁
  change (1 - ramp q.2.1) * (q.1 0 ^ 2 + q.1 1 ^ 2 - 1) +
    ramp q.2.1 * (1 / 2 + (q.1 0 ^ 2 + q.1 1 ^ 2) / 32) <
      (1 - ramp q.2.1) * 3 + ramp q.2.1 * 1 at h₁
  exact ⟨by linarith, by linarith [h₂.1], by linarith [h₂.2]⟩

/-- Of the first two directions the points over the box of the path meet only the outer interval of
the second, where they are away from the middle. -/
theorem discPath_of_mem_interval (hq : flatTime discPathTime q ∈ boxFamily (discPathIntervals g))
    {i : Fin 3} (hi : i ≠ 2) {j}
    (ha : (discPathIntervals g i).a j q.2 ≤ discPathTime (q.1, q.2.1) i)
    (hb : discPathTime (q.1, q.2.1) i ≤ (discPathIntervals g i).b j q.2) :
    i = 1 ∧ 3 ≤ q.1 0 ^ 2 + q.1 1 ^ 2 := by
  have h₁ := (discPath_of_mem_box hg hq).1
  let s : ExtSimplex 0 := ExtSimplex.map (fun _ => 0) q.2
  obtain ⟨h₂, h₃⟩ := ramp_mem_Icc q.2.1
  have h₄ : 0 ≤ q.1 0 ^ 2 := sq_nonneg _
  have h₅ : 0 ≤ q.1 1 ^ 2 := sq_nonneg _
  match i with
  | 0 =>
    change (1 - ramp q.2.1) * (crossIntervals 1).a (g 0 j) q.2 +
      ramp q.2.1 * (coneIntervals 3 1 0).a j s ≤
        (1 - ramp q.2.1) * (q.1 0 / 2) + ramp q.2.1 * (1 / 2) at ha
    change (1 - ramp q.2.1) * (q.1 0 / 2) + ramp q.2.1 * (1 / 2) ≤
      (1 - ramp q.2.1) * (crossIntervals 1).b (g 0 j) q.2 +
        ramp q.2.1 * (coneIntervals 3 1 0).b j s at hb
    generalize ramp q.2.1 = t at *
    rw [hg.fst] at ha hb
    change _ + t * (if (j : ℕ) = 0 then 0 else 3 / 4) ≤ _ at ha
    change _ ≤ _ + t * (if (j : ℕ) = 0 then 1 / 4 else 1) at hb
    have h₆ : 2 * (1 - t) + t / 2 ≤ |(1 - t) * q.1 0| := by
      split_ifs at ha hb
      · change _ ≤ (1 - t) * (-1) + _ at hb
        exact le_abs.2 (.inr (by linarith))
      · change (1 - t) * 1 + _ ≤ _ at ha
        exact le_abs.2 (.inl (by linarith))
    exfalso
    have h₇ : (2 * (1 - t) + t / 2) ^ 2 ≤ ((1 - t) * q.1 0) ^ 2 :=
      sq_le_sq' (by linarith [abs_nonneg ((1 - t) * q.1 0)]) h₆ |>.trans_eq (sq_abs _)
    have h₈ : 0 ≤ 1 - t := by linarith
    have h₉ := mul_le_mul_of_nonneg_left h₁.le h₈
    have h₁₀ : (1 - t) * ((1 - t) * q.1 0 ^ 2) ≤
        (1 - t) * ((q.1 0 ^ 2 + q.1 1 ^ 2) * (1 - t + t / 32)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) h₈
    obtain rfl : t = 0 := pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (by nlinarith [mul_nonneg h₈ h₂]) (sq_nonneg t))
    linarith
  | 1 =>
    change (1 - ramp q.2.1) * (levelIntervals 1).a (g 1 j) q.2 +
      ramp q.2.1 * (coneIntervals 3 1 1).a j s ≤ (1 - ramp q.2.1) * (q.1 0 ^ 2 + q.1 1 ^ 2 - 1) +
        ramp q.2.1 * (1 / 2 + (q.1 0 ^ 2 + q.1 1 ^ 2) / 32) at ha
    change (1 - ramp q.2.1) * (q.1 0 ^ 2 + q.1 1 ^ 2 - 1) +
        ramp q.2.1 * (1 / 2 + (q.1 0 ^ 2 + q.1 1 ^ 2) / 32) ≤
      (1 - ramp q.2.1) * (levelIntervals 1).b (g 1 j) q.2 +
        ramp q.2.1 * (coneIntervals 3 1 1).b j s at hb
    generalize ramp q.2.1 = t at *
    rw [hg.snd] at ha hb
    change _ + t * (if (j : ℕ) = 0 then 0 else 3 / 4) ≤ _ at ha
    change _ ≤ _ + t * (if (j : ℕ) = 0 then 1 / 4 else 1) at hb
    refine ⟨rfl, ?_⟩
    split_ifs at ha hb
    · change _ ≤ (1 - t) * (-2) + _ at hb
      nlinarith
    · change (1 - t) * 2 + _ ≤ _ at ha
      nlinarith
  | 2 => exact absurd rfl hi

/-- The times of the path. -/
theorem isTimeMap_discPath :
    IsTimeMap (discPathIntervals g) discPathTime (Set.univ : Set (SpacePoint 1)) where
  smooth := contDiff_discPathTime
  isOpen := isOpen_univ
  isClosed _ _ _ := Set.mem_univ _
  bounded := by
    refine (Metric.isBounded_closedBall (x := 0) (r := 4 * len 2 + 4)).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨h₁, h₂, h₃⟩ := discPath_of_mem_box hg hq.2
    obtain ⟨h₄, h₅⟩ := ramp_mem_Icc q.2.1
    have h₆ : ((v.2 : ℕ) : ℝ) ≤ len 2 := by exact_mod_cast Nat.lt_succ_iff.1 v.2.2
    have h₇ : (0 : ℝ) ≤ ((v.2 : ℕ) : ℝ) := Nat.cast_nonneg _
    generalize ramp q.2.1 = t at *
    have h₈ : q.1 0 ^ 2 + q.1 1 ^ 2 < 16 := by
      by_contra! h
      nlinarith
    have h₉ : ∀ x y : ℝ, x ^ 2 + y ^ 2 < 16 → |x| ≤ 4 * len 2 + 4 := fun x y h =>
      (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg y] : x ^ 2 ≤ 4 ^ 2) zero_le_four).trans
        (by linarith)
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    exact fun i => match i with
      | 0 => h₉ _ _ h₈
      | 1 => h₉ _ _ ((add_comm _ _).trans_lt h₈)
      | 2 => abs_le.2 ⟨by nlinarith, by nlinarith⟩
  cut i j q hq ha hb w := by
    have hd := fun v => fderiv_discPathTime (q.1, q.2.1) v
    by_cases hi : i = 2
    · refine ⟨![0, 0, w 2], fun j' hj => ?_⟩
      obtain rfl : j' = 2 := by omega
      rw [hd]
      rfl
    · obtain ⟨rfl, h⟩ := discPath_of_mem_interval hg hq.2 hi ha hb
      obtain ⟨h₄, h₅⟩ := ramp_mem_Icc q.2.1
      have h₁ : 0 < (1 - ramp q.2.1) * 2 + ramp q.2.1 / 16 := by linarith
      have h₂ : 0 < q.1 0 ^ 2 + q.1 1 ^ 2 := by linarith
      let r := w 1 / (((1 - ramp q.2.1) * 2 + ramp q.2.1 / 16) * (q.1 0 ^ 2 + q.1 1 ^ 2))
      refine ⟨![r * q.1 0, r * q.1 1, w 2], fun j' hj => ?_⟩
      rw [hd]
      match j' with
      | 0 => exact absurd hj (by decide)
      | 1 =>
        change ((1 - ramp q.2.1) * 2 + ramp q.2.1 / 16) *
          (q.1 0 * (r * q.1 0) + q.1 1 * (r * q.1 1)) = w 1
        rw [← div_mul_cancel₀ (w 1) (mul_pos h₁ h₂).ne']
        ring
      | 2 => rfl

/-- The positions of the path. -/
theorem isPositionMap_discPath : IsPositionMap (discPathIntervals g) discPathTime
    (Set.univ : Set (SpacePoint 1)) (fun q => ![q.1 0, q.1 1, (1 - ramp q.2) * q.1 2])
    (fun e => ![e.1 0, e.1 1, e.2.1 2]) where
  le := le_rfl
  smooth := by
    have h : ∀ i, ContDiff ℝ ∞ fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) => q.1 i := fun i =>
      (contDiff_apply ℝ ℝ i).comp contDiff_fst
    have h₂ : ContDiff ℝ ∞ fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) => (1 - ramp q.2) * q.1 2 :=
      (contDiff_const.sub (contDiff_ramp.comp contDiff_snd)).mul (h 2)
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    exacts [h 0, h 1, h₂]
  bounded := by
    obtain ⟨r, hr⟩ := (isTimeMap_discPath hg).bounded.subset_closedBall 0
    refine (Metric.isBounded_closedBall (x := 0) (r := r)).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    have h := mem_closedBall_zero_iff.1 (hr ⟨q, hq, rfl⟩)
    have h₀ := (norm_nonneg _).trans h
    rw [pi_norm_le_iff_of_nonneg h₀] at h
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg h₀]
    obtain ⟨h₄, h₅⟩ := ramp_mem_Icc q.2.1
    exact fun i => match i with
      | 0 => h 0
      | 1 => h 1
      | 2 => by
        change ‖(1 - ramp q.2.1) * q.1 2‖ ≤ r
        rw [norm_mul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - ramp q.2.1)]
        nlinarith [h 2, norm_nonneg (q.1 2)]
  smooth_read := by
    have h : ∀ i, ContDiff ℝ ∞ fun e : Ambient 3 3 1 => e.1 i := fun i =>
      (contDiff_apply ℝ ℝ i).comp contDiff_fst
    have h₂ : ContDiff ℝ ∞ fun e : Ambient 3 3 1 => e.2.1 2 :=
      (contDiff_apply ℝ ℝ 2).comp contDiff_snd.fst
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    exacts [h 0, h 1, h₂]
  read q _ := funext fun i => by fin_cases i <;> rfl

end Intervals

/-- The slopes of the functions of the coordinates along the path. -/
def discPathSlope (s : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![8 - 7 * ramp s, 8 - 7 * ramp s, 1 - ramp s]

/-- The functions of the coordinates along the path. -/
def discPathCoord (v : GapStrand len) (i : Fin 3) (p : ℝ × (Fin 2 → ℝ)) : ℝ :=
  ![4 * (v.1.1 : ℝ), 4 * v.1.2, 4 * v.2 - 2 -
    (1 - ramp p.2) * ((1 - ramp p.2) * (4 * v.2 - 2) + ramp p.2 / 2)] i + discPathSlope p.2 i * p.1

/-- The functions are smooth. -/
theorem contDiff_discPathCoord (i : Fin 3) : ContDiff ℝ ∞ (discPathCoord v i) := by
  have hσ : ContDiff ℝ ∞ fun q : ℝ × (Fin 2 → ℝ) => ramp q.2 :=
    contDiff_ramp.comp contDiff_snd
  have h₁ : ∀ t : ℝ, ContDiff ℝ ∞ fun p : ℝ × (Fin 2 → ℝ) => t + (8 - 7 * ramp p.2) * p.1 :=
    fun t => by fun_prop
  have h₂ : ∀ t : ℝ, ContDiff ℝ ∞ fun p : ℝ × (Fin 2 → ℝ) =>
      t - (1 - ramp p.2) * ((1 - ramp p.2) * t + ramp p.2 / 2) + (1 - ramp p.2) * p.1 := fun t => by
    fun_prop
  fin_cases i
  exacts [h₁ _, h₁ _, h₂ _]

/-- The slopes. -/
theorem coordinateSlope_discPathCoord (q : (Fin 3 → ℝ) × (Fin 2 → ℝ)) :
    coordinateSlope (discPathCoord v) q = discPathSlope q.2 := by
  funext i
  have h₁ := ((contDiff_discPathCoord (v := v) i).differentiable (by simp)
    (q.1 i, q.2)).hasFDerivAt.comp (q.1 i) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (q.1 i) q.2)
  have h₂ := ((hasFDerivAt_id (𝕜 := ℝ) (q.1 i)).const_mul (discPathSlope q.2 i)).const_add
    (![4 * (v.1.1 : ℝ), 4 * v.1.2, 4 * v.2 - 2 -
      (1 - ramp q.2) * ((1 - ramp q.2) * (4 * v.2 - 2) + ramp q.2 / 2)] i)
  exact (DFunLike.congr_fun (h₁.unique h₂) 1).trans (mul_one _)

/-- The points on the strand are near the middle. -/
theorem add_sq_lt_of_mem_gapTube {q : SpacePoint 1}
    (hq : q ∈ gapTube v.1.1 v.1.2 (discPathCoord v)) : q.1 0 ^ 2 + q.1 1 ^ 2 < 2 := by
  obtain ⟨h₄, h₅⟩ := ramp_mem_Icc q.2.1
  have h : ∀ t u : ℝ, |t + (8 - 7 * ramp q.2.1) * u - t| < 1 → u ^ 2 < 1 := fun t u h => by
    rw [add_sub_cancel_left, ← sq_lt_one_iff_abs_lt_one, mul_pow] at h
    refine lt_of_le_of_lt (le_mul_of_one_le_left (sq_nonneg u) (one_le_pow₀ (by linarith))) h
  linarith [h _ _ hq.1, h _ _ hq.2]

/-- The path from the disc with half of the first coordinate as time to the flat disc. -/
def discPath (v : GapStrand len) (hg : IsDiscSelection v.2 g) :
    FlatTuple (Cell.standard len) 1 (fun i => (morphismIndex 3 2 i).len) 1 3 where
  op := toVertex len 1
  I := discPathIntervals g
  time := discPathTime
  place q := ![q.1 0, q.1 1, (1 - ramp q.2) * q.1 2]
  read e := ![e.1 0, e.1 1, e.2.1 2]
  coord := discPathCoord v
  tube := gapTube v.1.1 v.1.2 (discPathCoord v)
  part _ := Set.univ
  isOpen_part _ := isOpen_univ
  disjoint := Subsingleton.pairwise
  isTimeMap := by
    rw [Set.iUnion_const]
    exact isTimeMap_discPath hg
  isPositionMap := by
    rw [Set.iUnion_const]
    exact isPositionMap_discPath hg
  isStraightPicture := by
    rw [Set.iUnion_const]
    have hd := fun q v => fderiv_discPathTime q v
    have hσ := fun q : SpacePoint 1 => ramp_mem_Icc q.2.1
    have hs : ∀ q : SpacePoint 1, fderiv ℝ (discPathCoord v 2) (q.1 2, q.2.1) (1, 0) =
      1 - ramp q.2.1 := fun q => congrFun (coordinateSlope_discPathCoord (q.1, q.2.1)) 2
    have hmem : ∀ q ∈ timeDomain (discPathIntervals g) discPathTime Set.univ,
        4 * (v.2 : ℝ) - 3 < discPathCoord v 2 (q.1 2, q.2.1) ∧
          discPathCoord v 2 (q.1 2, q.2.1) < 4 * (v.2 : ℝ) - 1 := fun q hq => by
      obtain ⟨-, h₁, h₂⟩ := discPath_of_mem_box hg hq.2
      obtain ⟨h₃, h₄⟩ := hσ q
      change _ < 4 * (v.2 : ℝ) - 2 - (1 - ramp q.2.1) *
          ((1 - ramp q.2.1) * (4 * v.2 - 2) + ramp q.2.1 / 2) + (1 - ramp q.2.1) * q.1 2 ∧
        4 * (v.2 : ℝ) - 2 - (1 - ramp q.2.1) *
          ((1 - ramp q.2.1) * (4 * v.2 - 2) + ramp q.2.1 / 2) + (1 - ramp q.2.1) * q.1 2 < _
      generalize ramp q.2.1 = t at *
      constructor <;> nlinarith
    have h₁ : ((v.2 : ℕ) : ℝ) ≤ len 2 := by exact_mod_cast Nat.lt_succ_iff.1 v.2.2
    have h₂ : (0 : ℝ) ≤ ((v.2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hin : ∀ q ∈ timeDomain (discPathIntervals g) discPathTime Set.univ,
        InStandard (len 2) (discPathCoord v 2 (q.1 2, q.2.1)) := fun q hq =>
      ⟨v.2, (hmem q hq).1.le, (hmem q hq).2.le⟩
    refine isStraightPicture_gap _ v.1.1.2 v.1.2.2 contDiff_discPathCoord (fun q _ i hi => ?_)
      (fun q hq => ⟨by linarith [(hmem q hq).1], by linarith [(hmem q hq).2]⟩)
      (fun q _ => (hs q).symm ▸ sub_nonneg.2 (hσ q).2) (fun q hq _ => hin q hq)
      (fun q hq i hi j h => ?_) fun q hq j _ _ => ⟨hin q hq.1, fun w hw => ?_, ?_⟩
    · rw [coordinateSlope_discPathCoord]
      have h : 0 < 8 - 7 * ramp q.2.1 := by linarith [(hσ q).2]
      fin_cases i
      exacts [h, h, absurd rfl hi]
    · obtain ⟨-, h⟩ := discPath_of_mem_interval hg hq.1.2 hi h.1 h.2
      linarith [add_sq_lt_of_mem_gapTube hq.2]
    · rw [hd] at hw
      exact mul_eq_zero_of_right _ hw
    · rw [hd]
      exact one_ne_zero

/-- The selected intervals of the first two directions are beyond the disc. -/
theorem IsDiscSelection.isOuterSelection {j : Fin (len 2 + 1)} (hg : IsDiscSelection j g) :
    IsOuterSelection g :=
  ⟨fun i => (ite_eq_or_eq _ _ _).imp (hg.fst i).trans (hg.fst i).trans,
    fun i => (ite_eq_or_eq _ _ _).imp (hg.snd i).trans (hg.snd i).trans⟩

section Ends

variable (hg : IsDiscSelection v.2 g) {f : Fin (0 + 1) →o Fin (1 + 1)}

include hg

/-- The path starts at the disc with half of the first coordinate as its first time. -/
theorem discPath_spatial_of_eq_zero (hf : f 0 = 0) : ((discPath v hg).spatial f).toTuple =
    discStrand v.1.1.2 v.1.2.2 hg.isOuterSelection isInnerPlace_zero := by
  have hσ : ∀ s : ExtSimplex 0, ramp (ExtSimplex.pushforward f s.1) = 0 := fun s => by
    rw [ramp_vertex, hf]
    exact Nat.cast_zero
  have hc : ∀ i t, ∀ s : ExtSimplex 0, discPathCoord v i (t, ExtSimplex.pushforward f s.1) =
      strandCoord v.1.1 v.1.2 (1 / 8) (fun _ _ => 0) Prod.fst i (t, s.1) := fun i t s => by
    rw [discPathCoord, discPathSlope, hσ]
    match i with
    | 0 =>
      change 4 * (v.1.1 : ℝ) + (8 - 7 * 0) * t = 4 * v.1.1 + (1 / 8)⁻¹ * (t - 0)
      ring
    | 1 =>
      change 4 * (v.1.2 : ℝ) + (8 - 7 * 0) * t = 4 * v.1.2 + (1 / 8)⁻¹ * (t - 0)
      ring
    | 2 =>
      change 4 * (v.2 : ℝ) - 2 - (1 - 0) * ((1 - 0) * (4 * v.2 - 2) + 0 / 2) + (1 - 0) * t = t
      ring
  refine FlatTuple.toTuple_congr rfl (funext fun i => ?_) (fun u s => ?_) (fun u s => ?_)
    hc (fun _ => rfl) fun _ q _ => ?_
  · refine (IntSimplex.conv_spatial _ _ _ _).trans ((IntSimplex.conv_eq_left (fun j => ?_) _
      _).trans (congrArg (IntSimplex.reindex (g i)) (roundIntervals_spatial f i)))
    obtain rfl := Subsingleton.elim (α := Fin 1) j 0
    exact (congrArg (fun j : Fin 2 => ((j : ℕ) : ℝ)) hf).trans Nat.cast_zero
  · change discPathTime (u, ExtSimplex.pushforward f s.1) = roundTime (u, s.1)
    simp only [discPathTime, hσ, roundTime, sub_zero, one_mul, zero_mul, add_zero]
  · change ![u 0, u 1, (1 - ramp (ExtSimplex.pushforward f s.1)) * u 2] = u
    rw [hσ, sub_zero, one_mul]
    exact funext fun i => by fin_cases i <;> rfl
  · change |discPathCoord v 0 (q.1 0, ExtSimplex.pushforward f q.2.1) - 4 * v.1.1| < 1 ∧
      |discPathCoord v 1 (q.1 1, ExtSimplex.pushforward f q.2.1) - 4 * v.1.2| < 1 ↔
        q ∈ strandTube (1 / 8) fun _ _ => 0
    rw [hc, hc, ← gapTube_strandCoord (a := v.1.1) (b := v.1.2) (χ := Prod.fst) (by norm_num)]
    rfl

/-- The path ends at the flat disc. -/
theorem discPath_spatial_of_eq_one (hf : f 0 = 1) :
    ((discPath v hg).spatial f).toTuple = (flatDisc v).toTuple := by
  have hσ : ∀ s : ExtSimplex 0, ramp (ExtSimplex.pushforward f s.1) = 1 := fun s => by
    rw [ramp_vertex, hf]
    exact Nat.cast_one
  have hc : ∀ i t, ∀ s : ExtSimplex 0, discPathCoord v i (t, ExtSimplex.pushforward f s.1) =
      gapCoord v.1.1 v.1.2 (fun _ => 4 * v.2 - 2) i (t, s.1) := fun i t s => by
    rw [discPathCoord, discPathSlope, hσ]
    match i with
    | 0 =>
      change 4 * (v.1.1 : ℝ) + (8 - 7 * 1) * t = 4 * v.1.1 + t
      ring
    | 1 =>
      change 4 * (v.1.2 : ℝ) + (8 - 7 * 1) * t = 4 * v.1.2 + t
      ring
    | 2 =>
      change 4 * (v.2 : ℝ) - 2 - (1 - 1) * ((1 - 1) * (4 * v.2 - 2) + 1 / 2) + (1 - 1) * t =
        4 * v.2 - 2
      ring
  refine FlatTuple.toTuple_congr rfl (funext fun i => ?_) (fun u s => ?_) (fun u s => ?_)
    hc (fun _ => rfl) fun _ q _ => ?_
  · refine (IntSimplex.conv_spatial _ _ _ _).trans ((IntSimplex.conv_eq_right (fun j => ?_) _
      _).trans ((IntSimplex.spatial_comp _ _ _).symm.trans (Eq.trans (congrArg
        (fun f => (coneIntervals 3 1 i).spatial f) (funext fun j => ?_))
          (IntSimplex.spatial_id _))))
    · obtain rfl := Subsingleton.elim (α := Fin 1) j 0
      exact (congrArg (fun j : Fin 2 => ((j : ℕ) : ℝ)) hf).trans Nat.cast_one
    · exact Subsingleton.elim (α := Fin 1) _ _
  · refine Eq.trans ?_ (radialTime_one (u, s.1)).symm
    change discPathTime (u, ExtSimplex.pushforward f s.1) = _
    simp only [discPathTime, hσ, sub_self, one_mul, zero_mul, zero_add]
  · change ![u 0, u 1, (1 - ramp (ExtSimplex.pushforward f s.1)) * u 2] = radialPlace 1 (u, s.1)
    rw [hσ, sub_self, zero_mul]
    exact funext fun i => by fin_cases i <;> rfl
  · change |discPathCoord v 0 (q.1 0, ExtSimplex.pushforward f q.2.1) - 4 * v.1.1| < 1 ∧
      |discPathCoord v 1 (q.1 1, ExtSimplex.pushforward f q.2.1) - 4 * v.1.2| < 1 ↔
        q ∈ gapTube v.1.1 v.1.2 (gapCoord v.1.1 v.1.2 fun _ => 4 * v.2 - 2)
    rw [hc, hc]
    rfl

/-- The disc with half of the first coordinate as its first time and the flat disc are in one
component. -/
theorem π₀_flatDisc :
    SSet.π₀.mk (X := (pictureTuples (Cell.standard len) 1).obj (op (morphismIndex 3 2)))
        (discStrand v.1.1.2 v.1.2.2 hg.isOuterSelection isInnerPlace_zero) =
      SSet.π₀.mk (X := (pictureTuples (Cell.standard len) 1).obj (op (morphismIndex 3 2)))
        (flatDisc v).toTuple :=
  (congrArg _ (discPath_spatial_of_eq_zero hg rfl).symm).trans
    ((FlatTuple.π₀_mk_eq (K := op (morphismIndex 3 2)) (discPath v hg)).trans
      (congrArg _ (discPath_spatial_of_eq_one hg rfl)))

end Ends

end Supplements
