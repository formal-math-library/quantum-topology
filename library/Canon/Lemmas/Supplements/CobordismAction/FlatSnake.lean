import Canon.Lemmas.Supplements.CobordismAction.RoundSides
import Canon.Lemmas.Supplements.CobordismAction.SnakeProfile

/-!
# A flat strip that turns twice

The space `ℝ³` with half the first coordinate, a function of the first two coordinates whose levels
turn twice, and the last coordinate as its times is a strip, which enters at the beginning of the
first direction and leaves at its end.  Between the two turns it has three strands.  Up to the first
turn it looks like the round plane, apart from its first strand.  Between intervals before and after
both turns it can be straightened.  A sign exchanges the strip with its mirror image.

## Main definitions

* `Supplements.snakeTime δ c`: the times, `δ` being the sign and `c` the form of the strip.
* `Supplements.snakeIntervals`: intervals before, between and after the turns.

## Main results

* `Supplements.IsSnakeSelection.isTimeMap`: the times are independent at the cuts.
* `Supplements.framed_slabTuple_eq_round`: the first turn is round.
* `Supplements.spatial_straightForm`: a path that straightens the strip.
-/

open scoped ContDiff Topology
open HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {l m n : ℕ} {k : Fin 3 → ℕ} {δ : ℝ} {c : (Fin (l + 1) → ℝ) → ℝ}

/-- Times on `ℝ³` such that the levels of the second one turn twice when the form `c` is `1`. -/
def snakeTime (δ : ℝ) (c : (Fin (l + 1) → ℝ) → ℝ) (q : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ)) :
    Fin 3 → ℝ :=
  ![q.1 0 / 2, fallHeight (q.1 0) + snakeHeight (c q.2, δ * q.1 1), q.1 2]

/-- The times are smooth. -/
theorem contDiff_snakeTime (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ (snakeTime δ c) := by
  refine contDiff_pi.2 fun i => ?_
  have h : ∀ i, ContDiff ℝ ∞ fun q : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) => q.1 i := fun i =>
    (contDiff_apply ℝ ℝ i).comp contDiff_fst
  fin_cases i
  exacts [(h 0).div_const 2, (contDiff_fallHeight.comp (h 0)).add (contDiff_snakeHeight.comp
    ((hc.comp contDiff_snd).prodMk (contDiff_const.mul (h 1)))), h 2]

/-- The slope of the second function. -/
def snakeSlope (c w : ℝ) : ℝ :=
  deriv (fun w => snakeHeight (c, w)) w

/-- The derivative of the times in a direction of `ℝ³`. -/
theorem fderiv_snakeTime (hc : ContDiff ℝ ∞ c) (q : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ))
    (v : Fin 3 → ℝ) : fderiv ℝ (snakeTime δ c) q (v, 0) =
      ![v 0 / 2, deriv fallHeight (q.1 0) * v 0 + snakeSlope (c q.2) (δ * q.1 1) * (δ * v 1),
        v 2] := by
  have h := hasFDerivAt_pi'.1
    (IsPositionMap.hasFDerivAt_inl (contDiff_snakeTime (δ := δ) hc) q.1 q.2)
  have p := fun i : Fin 3 => hasFDerivAt_apply (𝕜 := ℝ) i q.1
  have hf : HasDerivAt fallHeight (deriv fallHeight (q.1 0)) (q.1 0) :=
    (contDiff_fallHeight.differentiable (by simp) _).hasDerivAt
  have hs : HasDerivAt (fun w => snakeHeight (c q.2, w)) (snakeSlope (c q.2) (δ * q.1 1))
      (δ * q.1 1) :=
    ((contDiff_snakeHeight.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
      _).hasDerivAt
  have h₁ := (HasDerivAt.comp_hasFDerivAt (f := fun u : Fin 3 → ℝ => u 0) q.1 hf (p 0)).fun_add
    (HasDerivAt.comp_hasFDerivAt (f := fun u : Fin 3 → ℝ => δ * u 1) q.1 hs ((p 1).const_mul δ))
  funext i
  fin_cases i
  · exact (DFunLike.congr_fun ((h 0).unique ((p 0).mul_const 2⁻¹)) v).trans (by
      simp [div_eq_inv_mul])
  · exact (DFunLike.congr_fun ((h 1).unique h₁) v).trans (by simp)
  · exact DFunLike.congr_fun ((h 2).unique (p 2)) v

/-- The times from a direction on are independent at a point, when it is not the first direction or
the second function has a slope there. -/
theorem exists_fderiv_snakeTime_eq (hc : ContDiff ℝ ∞ c) (hδ : δ ≠ 0)
    {q : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ)} {i : Fin 3}
    (hq : i = 0 → snakeSlope (c q.2) (δ * q.1 1) ≠ 0) (w : Fin 3 → ℝ) :
    ∃ v : Fin 3 → ℝ, ∀ j, i ≤ j → fderiv ℝ (snakeTime δ c) q (v, 0) j = w j := by
  simp only [fderiv_snakeTime hc]
  match i with
  | 0 =>
    refine ⟨![2 * w 0, (w 1 - deriv fallHeight (q.1 0) * (2 * w 0)) /
      (snakeSlope (c q.2) (δ * q.1 1) * δ), w 2], fun j _ => ?_⟩
    match j with
    | 0 => exact mul_div_cancel_left₀ (w 0) two_ne_zero
    | 1 =>
      change _ * (2 * w 0) + _ * (δ * (_ / _)) = w 1
      rw [← mul_assoc (snakeSlope _ _), mul_div_cancel₀ _ (mul_ne_zero (hq rfl) hδ)]
      ring
    | 2 => rfl
  | 1 =>
    refine ⟨![w 1 / deriv fallHeight (q.1 0), 0, w 2], fun j hj => ?_⟩
    match j with
    | 0 => exact absurd hj (by decide)
    | 1 =>
      change deriv fallHeight (q.1 0) * (w 1 / _) + _ * (δ * 0) = w 1
      rw [mul_div_cancel₀ _ (deriv_fallHeight_neg (q.1 0)).ne]
      ring
    | 2 => rfl
  | 2 =>
    refine ⟨![0, 0, w 2], fun j hj => ?_⟩
    match j with
    | 0 => exact absurd hj (by decide)
    | 1 => exact absurd hj (by decide)
    | 2 => rfl

/-- The numbers of the intervals. -/
abbrev snakeLength (n : ℕ) : Fin 3 → ℕ := ![2, 2, n]

/-- The intervals of the first direction: before, between and after the turns. -/
def turnIntervals (l : ℕ) : IntSimplex 2 l :=
  .constant ![-2, -11 / 32, 4] ![-1, -5 / 16, 5]
    (by norm_num [Fin.forall_fin_succ])
    (Fin.monotone_iff_le_succ.2 (by norm_num [Fin.forall_fin_succ]))
    (Fin.monotone_iff_le_succ.2 (by norm_num [Fin.forall_fin_succ]))

/-- The intervals of all directions. -/
def snakeIntervals (n l : ℕ) : ∀ i : Fin 3, IntSimplex (snakeLength n i) l
  | 0 => turnIntervals l
  | 1 => levelIntervals l
  | 2 => HigherTangle.standardIntervals n l

section Selection

variable {g : ∀ i, Fin (k i + 1) →o Fin (snakeLength n i + 1)} {q : SpacePoint l}

/-- The second times of the points over the last two intervals. -/
theorem level_mem_Ioo (hg : g 1 0 ≠ (0 : Fin 3))
    (hq : flatTime (snakeTime δ c) q ∈ boxFamily fun i => (snakeIntervals n l i).reindex (g i)) :
    fallHeight (q.1 0) + snakeHeight (c q.2.1, δ * q.1 1) ∈ Set.Ioo (-1 / 2 : ℝ) 3 :=
  ⟨((levelIntervals l).a_mono 1 _ (Fin.one_le_of_ne_zero hg) q.2).trans_lt (hq 1).1,
    (hq 1).2.trans_le ((levelIntervals l).b_mono _ _ (Fin.le_last _) q.2)⟩

end Selection

/-- The second function has no critical point over the intervals of the first direction. -/
theorem snakeSlope_ne_zero {c u w : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (h : fallHeight u + snakeHeight (c, w) ∈ Set.Ioo (-1 / 2 : ℝ) 3) {x : Fin 3}
    (hx : x ≠ 1 ∨ c = 1) {s : ExtSimplex l} (h₁ : (turnIntervals l).a x s ≤ u / 2)
    (h₂ : u / 2 ≤ (turnIntervals l).b x s) :
    snakeSlope c w ≠ 0 := by
  fin_cases x
  · change u / 2 ≤ -1 at h₂
    rw [fallHeight_of_le (by linarith)] at h
    have hw : w < -3 := by
      by_contra hw
      nlinarith [snakeHeight_nonneg hc (not_lt.1 hw), h.2]
    rw [snakeSlope, (hasDerivAt_snakeHeight_of_lt hw).deriv]
    exact one_ne_zero
  · obtain rfl := hx.resolve_left (not_not.2 rfl)
    change -11 / 32 ≤ u / 2 at h₁
    change u / 2 ≤ -5 / 16 at h₂
    rw [fallHeight_of_le (by linarith)] at h
    rcases lt_or_ge w (-3) with hw | hw
    · rw [snakeSlope, (hasDerivAt_snakeHeight_of_lt hw).deriv]
      exact one_ne_zero
    have hw' : -2 < w := by
      by_contra hw'
      nlinarith [four_le_snakeHeight hw (not_lt.1 hw'), h.2]
    rw [snakeSlope, (hasDerivAt_snakeHeight_of_gt hw').deriv]
    rintro h₀
    obtain rfl : w = 0 := by linarith
    rw [snakeHeight_of_ge (by norm_num)] at h
    nlinarith [h.1]
  · change 4 ≤ u / 2 at h₁
    rw [fallHeight_of_ge (by linarith)] at h
    have hw : 0 < w := by
      by_contra hw
      linarith [snakeHeight_le hc (not_lt.1 hw), h.1]
    rw [snakeSlope, (hasDerivAt_snakeHeight_of_gt (by linarith)).deriv]
    refine ne_of_gt ?_
    rcases hc.1.eq_or_lt with rfl | h₀
    · norm_num
    · exact add_pos_of_pos_of_nonneg (by positivity) (by linarith [hc.2])

/-- The conditions on selected intervals: the first interval of the second direction is left out,
and so is the middle one of the first direction unless the strip turns. -/
structure IsSnakeSelection (g : ∀ i, Fin (k i + 1) →o Fin (snakeLength n i + 1))
    (c : (Fin (l + 1) → ℝ) → ℝ) : Prop where
  /-- The form of the strip depends smoothly on the parameters. -/
  smooth : ContDiff ℝ ∞ c
  /-- The form is given by a number between `0` and `1`. -/
  mem_Icc : ∀ s, c s ∈ Set.Icc (0 : ℝ) 1
  /-- The first interval of the second direction is left out. -/
  level : g 1 0 ≠ (0 : Fin 3)
  /-- The middle interval of the first direction is left out unless the strip turns. -/
  turn : ∀ j s, g 0 j ≠ (1 : Fin 3) ∨ c s = 1

variable {g : ∀ i, Fin (k i + 1) →o Fin (snakeLength n i + 1)}

/-- The times over selected intervals are independent at the cuts. -/
theorem IsSnakeSelection.isTimeMap (h : IsSnakeSelection g c) (hδ : |δ| = 1) :
    IsTimeMap (fun i => (snakeIntervals n l i).reindex (g i)) (snakeTime δ c) Set.univ where
  smooth := contDiff_snakeTime h.smooth
  isOpen := isOpen_univ
  isClosed _ _ _ := trivial
  bounded := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin 3 → ℝ)) (r := 4 * n + 25)).subset ?_
    rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
    have h₀ : -2 < q.1 0 / 2 := ((turnIntervals l).a_mono _ _ (Fin.zero_le _) q.2).trans_lt (hq 0).1
    have h₁ : q.1 0 / 2 < 5 := (hq 0).2.trans_le ((turnIntervals l).b_mono _ _ (Fin.le_last _) q.2)
    have h₂ : 4 * (((0 : Fin (n + 1)) : ℕ) : ℝ) - 3 < q.1 2 :=
      ((snakeIntervals n l 2).a_mono _ _ (Fin.zero_le _) q.2).trans_lt (hq 2).1
    have h₃ : q.1 2 < 4 * (((Fin.last n : Fin (n + 1)) : ℕ) : ℝ) - 1 :=
      (hq 2).2.trans_le ((snakeIntervals n l 2).b_mono _ _ (Fin.le_last _) q.2)
    rw [Fin.val_zero, Nat.cast_zero] at h₂
    rw [Fin.val_last] at h₃
    have h₄ : fallHeight (q.1 0) ≤ 15 :=
      (strictAnti_fallHeight.antitone (show -4 ≤ q.1 0 by linarith)).trans_eq (by
        rw [fallHeight_of_le] <;> norm_num)
    have h₅ : -12 ≤ fallHeight (q.1 0) :=
      Eq.trans_le (by rw [fallHeight_of_ge] <;> norm_num)
        (strictAnti_fallHeight.antitone (show q.1 0 ≤ 10 by linarith))
    obtain ⟨h₆, h₇⟩ := level_mem_Ioo h.level hq
    have h₈ : |q.1 1| ≤ 25 := by
      have h₉ := abs_le_abs_snakeHeight (h.mem_Icc q.2.1) (v := δ * q.1 1)
      rw [abs_mul, hδ, one_mul] at h₉
      have : |snakeHeight (c q.2.1, δ * q.1 1)| ≤ 18 := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    exact fun i => match i with
      | 0 => abs_le.2 ⟨by linarith, by linarith⟩
      | 1 => h₈.trans (by linarith)
      | 2 => abs_le.2 ⟨by linarith, by linarith⟩
  cut i j q hq h₁ h₂ w := by
    refine exists_fderiv_snakeTime_eq h.smooth (abs_pos.1 (hδ ▸ one_pos)) (fun hi => ?_) w
    subst hi
    exact snakeSlope_ne_zero (s := q.2) (h.mem_Icc _) (level_mem_Ioo h.level hq.2) (h.turn j _)
      h₁ h₂

section Places

variable {q : SpacePoint l} (hg : g 1 0 ≠ (0 : Fin 3))

include hg

/-- Before the turns only the first strand has points. -/
theorem snake_lt_neg_three (hc : c q.2.1 ∈ Set.Icc (0 : ℝ) 1) (h₀ : g 0 (Fin.last _) ≤ (0 : Fin 3))
    (hq : flatTime (snakeTime δ c) q ∈ boxFamily fun i => (snakeIntervals n l i).reindex (g i)) :
    δ * q.1 1 < -3 := by
  have h₁ : q.1 0 / 2 < -1 := (hq 0).2.trans_le ((turnIntervals l).b_mono _ _ h₀ q.2)
  have h₂ := (level_mem_Ioo hg hq).2
  rw [fallHeight_of_le (by linarith)] at h₂
  by_contra h
  nlinarith [snakeHeight_nonneg hc (not_lt.1 h)]

/-- After the turns only the last strand has points. -/
theorem snake_pos (hc : c q.2.1 ∈ Set.Icc (0 : ℝ) 1) (h₀ : (2 : Fin 3) ≤ g 0 0)
    (hq : flatTime (snakeTime δ c) q ∈ boxFamily fun i => (snakeIntervals n l i).reindex (g i)) :
    0 < δ * q.1 1 := by
  have h₁ : 4 < q.1 0 / 2 := ((turnIntervals l).a_mono _ _ h₀ q.2).trans_lt (hq 0).1
  have h₂ := (level_mem_Ioo hg hq).1
  rw [fallHeight_of_ge (by linarith)] at h₂
  by_contra h
  linarith [snakeHeight_le hc (not_lt.1 h)]

/-- Up to the second interval the first strand is apart from the others. -/
theorem snake_lt_or_gt (hc : c q.2.1 = 1) (h₀ : g 0 (Fin.last _) ≤ (1 : Fin 3))
    (hq : flatTime (snakeTime δ c) q ∈ boxFamily fun i => (snakeIntervals n l i).reindex (g i)) :
    δ * q.1 1 < -3 ∨ -2 < δ * q.1 1 := by
  have h₁ : q.1 0 / 2 < -5 / 16 := (hq 0).2.trans_le ((turnIntervals l).b_mono _ _ h₀ q.2)
  have h₂ := (level_mem_Ioo hg hq).2
  rw [fallHeight_of_le (by linarith), hc] at h₂
  by_contra! h
  nlinarith [four_le_snakeHeight h.1 h.2]

/-- From the second interval on the last strand is apart from the others. -/
theorem snake_ne_zero (hc : c q.2.1 = 1) (h₀ : (1 : Fin 3) ≤ g 0 0)
    (hq : flatTime (snakeTime δ c) q ∈ boxFamily fun i => (snakeIntervals n l i).reindex (g i)) :
    δ * q.1 1 ≠ 0 := by
  have h₁ : -11 / 32 < q.1 0 / 2 := ((turnIntervals l).a_mono _ _ h₀ q.2).trans_lt (hq 0).1
  have h₂ := (level_mem_Ioo hg hq).1
  have h₃ := strictAnti_fallHeight (show -11 / 16 < q.1 0 by linarith)
  rw [fallHeight_of_le (x := -11 / 16) (by norm_num)] at h₃
  intro h
  rw [hc, h, snakeHeight_of_ge (by norm_num)] at h₂
  norm_num at h₂ h₃
  linarith

end Places

section Round

/-- Near points of the first turn the times are the round ones. -/
theorem eventually_snakeTime_eq (hδ : |δ| = 1) {u : Fin 3 → ℝ} (h₀ : u 0 < -5 / 8)
    (h₁ : -2 < δ * u 1) (s : Fin (l + 1) → ℝ) :
    ∀ᶠ v in 𝓝 u, snakeTime δ (fun _ => 1) (v, s) = roundTime (v, s) := by
  have hsq : δ ^ 2 = 1 := by rw [← sq_abs, hδ, one_pow]
  have h : ContinuousAt (fun v : Fin 3 → ℝ => δ * v 1) u :=
    (continuous_const.mul (continuous_apply 1)).continuousAt
  filter_upwards [(continuous_apply 0).continuousAt.eventually (eventually_lt_nhds h₀),
    h.eventually (eventually_gt_nhds h₁)] with v hv₀ hv₁
  have e : fallHeight (v 0) + snakeHeight (1, δ * v 1) = v 0 ^ 2 + v 1 ^ 2 - 1 := by
    rw [fallHeight_of_le hv₀.le, snakeHeight_of_ge hv₁.le, mul_pow, hsq]
    ring
  exact congrArg (![v 0 / 2, ·, v 2]) e

/-- **Up to the second interval the strip is round** apart from its first strand: planes that leave
this strand out cut it like the round times. -/
theorem framed_slabTuple_eq_round (hδ : |δ| = 1) (hg : g 1 0 ≠ (0 : Fin 3))
    (h₀ : g 0 (Fin.last _) ≤ (1 : Fin 3)) {g' : ∀ i, Fin (k i + 1) →o Fin (roundLength n i + 1)}
    (hI : (fun i => (snakeIntervals n l i).reindex (g i)) =
      fun i => (roundIntervals n l i).reindex (g' i))
    {b b' : Fin (m + 1) → EReal}
    (hbb : ∀ β : Fin m, ∀ s : ℝ, |s| < 2 → ((s : EReal) ∈ Set.Ioo (b β.castSucc) (b β.succ) ↔
      (s : EReal) ∈ Set.Ioo (b' β.castSucc) (b' β.succ)))
    (hbδ : ∀ β : Fin m, ∀ s : ℝ, (s : EReal) ∈ Set.Ioo (b β.castSucc) (b β.succ) → δ * s < 3)
    (h : IsTimeMap (fun i => (snakeIntervals n l i).reindex (g i)) (snakeTime δ fun _ => 1)
      Set.univ)
    (h' : IsTimeMap (fun i => (roundIntervals n l i).reindex (g' i)) roundTime Set.univ)
    (hb : Monotone b) (hb' : Monotone b')
    (hmiss : MissesPlanes (fun i => (snakeIntervals n l i).reindex (g i))
      (snakeTime δ fun _ => 1) b)
    (hmiss' : MissesPlanes (fun i => (roundIntervals n l i).reindex (g' i)) roundTime b') :
    (slabTuple h hb hmiss).framed = (slabTuple h' hb' hmiss').framed := by
  have hlt : ∀ (q : SpacePoint l) {τ : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) → Fin 3 → ℝ},
      τ (q.1, q.2.1) 0 = q.1 0 / 2 →
      flatTime τ q ∈ boxFamily (fun i => (snakeIntervals n l i).reindex (g i)) →
      q.1 0 < -5 / 8 := fun q τ hτ hq => by
    have h : τ (q.1, q.2.1) 0 < -5 / 16 :=
      (hq 0).2.trans_le ((turnIntervals l).b_mono _ _ h₀ q.2)
    rw [hτ] at h
    linarith
  have key : ∀ q : SpacePoint l, ∀ β, q ∈ slab b β →
      flatTime (snakeTime δ fun _ => 1) q ∈
        boxFamily (fun i => (snakeIntervals n l i).reindex (g i)) →
      q.1 0 < -5 / 8 ∧ -2 < δ * q.1 1 := fun q β hβ hq => by
    refine ⟨hlt q rfl hq, (snake_lt_or_gt hg rfl h₀ hq).resolve_left fun h₁ => ?_⟩
    linarith [hbδ β _ hβ]
  have hround : ∀ q : SpacePoint l, flatTime roundTime q ∈
      boxFamily (fun i => (roundIntervals n l i).reindex (g' i)) → |q.1 1| < 2 := fun q hq =>
    abs_lt_of_sq_lt_sq (by nlinarith [add_sq_lt_four hq, sq_nonneg (q.1 0)]) (by norm_num)
  have htime : ∀ q : SpacePoint l, q.1 0 < -5 / 8 → -2 < δ * q.1 1 →
      flatTime (snakeTime δ fun _ => 1) q = flatTime roundTime q := fun q h₁ h₂ =>
    Prod.ext (eventually_snakeTime_eq hδ h₁ h₂ q.2.1).self_of_nhds rfl
  refine FlatTuple.framed_congr hI (fun β => Set.ext fun q => ⟨fun hq => ?_, fun hq => ?_⟩)
    fun q hq => ?_
  · obtain ⟨h₁, h₂⟩ := key q β hq.1 hq.2
    have hbox : flatTime roundTime q ∈
        boxFamily (fun i => (roundIntervals n l i).reindex (g' i)) := by
      rw [← htime q h₁ h₂, ← hI]
      exact hq.2
    exact ⟨(hbb β _ (by rw [abs_neg]; exact hround q hbox)).1 hq.1, hbox⟩
  · have h₁ := hround q hq.2
    have hbox : flatTime roundTime q ∈ boxFamily (fun i => (snakeIntervals n l i).reindex (g i)) :=
      hI ▸ hq.2
    have h₂ : |δ * q.1 1| < 2 := by rwa [abs_mul, hδ, one_mul]
    refine ⟨(hbb β _ (by rwa [abs_neg])).2 hq.1, ?_⟩
    exact (htime q (hlt q rfl hbox) (neg_lt_of_abs_lt h₂)).symm ▸ hbox
  · obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hq.1
    obtain ⟨h₁, h₂⟩ := key q β hβ hq.2
    exact (eventually_snakeTime_eq hδ h₁ h₂ q.2.1).mono fun _ h => ⟨h, rfl⟩

end Round

section Straighten

/-- Selected intervals for a strip whose form does not depend on parameters. -/
theorem isSnakeSelection_const {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (hg : g 1 0 ≠ (0 : Fin 3))
    (h₀ : ∀ j, g 0 j ≠ (1 : Fin 3) ∨ c = 1) : IsSnakeSelection (l := l) g fun _ => c :=
  ⟨contDiff_const, fun _ => hc, hg, fun j _ => h₀ j⟩

/-- The form of the strip while it is straightened. -/
def straightForm (s : Fin 2 → ℝ) : ℝ :=
  1 - Real.smoothTransition (s 1)

/-- Away from the middle interval of the first direction the strip can be straightened. -/
theorem isSnakeSelection_straightForm (hg : g 1 0 ≠ (0 : Fin 3)) (h₀ : ∀ j, g 0 j ≠ (1 : Fin 3)) :
    IsSnakeSelection g straightForm :=
  ⟨contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ 1)),
    fun _ => ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩, hg, fun j _ => .inl (h₀ j)⟩

/-- **The strip can be straightened** between intervals before and after its turns: the ends of the
path are the strip in its forms `1` and `0`. -/
theorem spatial_straightForm (hδ : |δ| = 1) (hg : g 1 0 ≠ (0 : Fin 3))
    (h₀ : ∀ j, g 0 j ≠ (1 : Fin 3)) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) {j : Fin 2} (hj : straightForm (Pi.single j 1) = c) :
    (slabTuple ((isSnakeSelection_straightForm hg h₀).isTimeMap hδ) monotone_bot_top
      missesPlanes_bot_top).framed.spatial (OrderHom.const (Fin 1) j) =
    (slabTuple ((isSnakeSelection_const (l := 0) hc hg fun j => .inl (h₀ j)).isTimeMap hδ)
      monotone_bot_top missesPlanes_bot_top).framed := by
  refine (congrArg (fun p : PictureTuple _ 1 k 0 => p.1.2.1) (FlatTuple.toTuple_spatial
    (slabTuple ((isSnakeSelection_straightForm hg h₀).isTimeMap hδ) monotone_bot_top
      missesPlanes_bot_top) (OrderHom.const (Fin 1) j))).symm.trans ?_
  have key : ∀ (u : Fin 3 → ℝ) (s : ExtSimplex 0), pullParam (OrderHom.const (Fin 1) j)
      (snakeTime δ straightForm) (u, s.1) = snakeTime δ (fun _ => c) (u, s.1) := fun u s => by
    have h : ExtSimplex.pushforward (OrderHom.const (Fin 1) j) s.1 = Pi.single j 1 := by
      have hs : s.1 0 = 1 := (Fin.sum_univ_one _).symm.trans s.2
      funext i
      by_cases hi : j = i <;> simp [ExtSimplex.pushforward, hs, hi, eq_comm]
    change snakeTime δ straightForm (u, ExtSimplex.pushforward _ s.1) = _
    rw [h]
    change ![_, _ + snakeHeight (straightForm _, _), _] = _
    rw [hj]
    rfl
  have hI : (fun i => ((snakeIntervals n 1 i).reindex (g i)).spatial (OrderHom.const (Fin 1) j)) =
      fun i => (snakeIntervals n 0 i).reindex (g i) := funext fun i => match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  refine FlatTuple.framed_congr hI (fun β => ?_) fun q _ => .of_forall fun u => ⟨key u q.2, rfl⟩
  exact Set.ext fun q => and_congr Iff.rfl (iff_of_eq (congrArg₂
    (fun x (I : ∀ i : Fin 3, IntSimplex (k i) 0) => x ∈ boxFamily I)
      (Prod.ext (key q.1 q.2) rfl) hI))

end Straighten

end Supplements
