import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.Route

/-!
# Putting the blocks in place

A model block is turned upwards and moved to the middle of its four entries of the row; what
stands out along the axes follows the routes of its legs. Different blocks meet only where the
routes of a pair end.

## Main definitions

* `Canon.ChainMail.axisCoord`: the coordinates along a leg;
* `Canon.ChainMail.IsModelPoint`: where the model of a block lies;
* `Canon.ChainMail.placeBlock`: the block put in place.

## Main results

* `Canon.ChainMail.continuousOn_placeBlock`, `Canon.ChainMail.placeBlock_inj`.
-/

open Set Real Filter
open scoped Topology

noncomputable section

namespace Canon.ChainMail

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The distance along an axis and the offsets to the right and upwards. -/
def axisCoord (k : Fin 4) (q : E3) : ℝ × ℝ × ℝ :=
  (q 0 * (axisDirection k).1 + q 1 * (axisDirection k).2,
    q 0 * (axisDirection k).2 - q 1 * (axisDirection k).1, q 2)

/-- Beyond the distance one along an axis. -/
def legRegion (k : Fin 4) : Set E3 :=
  {q | 1 ≤ (axisCoord k q).1 ∧ |(axisCoord k q).2.1| ≤ 1 / 8 ∧ |(axisCoord k q).2.2| ≤ 1 / 8}

/-- Not beyond the distance one inside any leg. -/
def coreRegion : Set E3 :=
  {q | ∀ k, (axisCoord k q).1 ≤ 1 ∨ 1 / 8 ≤ |(axisCoord k q).2.1| ∨
    1 / 8 ≤ |(axisCoord k q).2.2|}

/-- The model of a block keeps near its centre and inside its legs, which end at distance two. -/
def IsModelPoint (q : E3) : Prop :=
  |q 0| + |q 1| ≤ 3 ∧ ∀ k, q ∈ legRegion k →
    (axisCoord k q).1 ≤ 2 ∧ |(axisCoord k q).2.1| < 1 / 8 ∧ |(axisCoord k q).2.2| < 1 / 8

theorem axisCoord_axisPoint (k : Fin 4) (s u v : ℝ) :
    axisCoord k (axisPoint k s u v) = (s, u, v) := by
  fin_cases k <;> simp [axisCoord, axisPoint, axisDirection]

theorem axisPoint_axisCoord (k : Fin 4) (q : E3) :
    axisPoint k (axisCoord k q).1 (axisCoord k q).2.1 (axisCoord k q).2.2 = q := by
  ext i
  fin_cases k <;> fin_cases i <;> simp [axisCoord, axisPoint, axisDirection]

theorem continuous_axisCoord (k : Fin 4) : Continuous (axisCoord k) := by
  unfold axisCoord
  fun_prop

theorem isClosed_legRegion (k : Fin 4) : IsClosed (legRegion k) :=
  let h := continuous_axisCoord k
  (isClosed_le continuous_const h.fst).inter
    ((isClosed_le h.snd.fst.abs continuous_const).inter
      (isClosed_le h.snd.snd.abs continuous_const))

theorem isClosed_coreRegion : IsClosed coreRegion := by
  simp only [coreRegion, ofPred_forall]
  exact isClosed_iInter fun k =>
    let h := continuous_axisCoord k
    (isClosed_le h.fst continuous_const).union
      ((isClosed_le continuous_const h.snd.fst.abs).union
        (isClosed_le continuous_const h.snd.snd.abs))

/-- The legs beyond one are apart. -/
theorem legRegion_unique {j k : Fin 4} {q : E3} (hj : q ∈ legRegion j) (hk : q ∈ legRegion k) :
    j = k := by
  obtain ⟨a, b, -⟩ := hj
  obtain ⟨a', b', -⟩ := hk
  rw [abs_le] at b b'
  fin_cases j <;> fin_cases k <;> simp [axisCoord, axisDirection] at a a' b b' ⊢ <;> linarith

theorem mem_coreRegion_of_forall_notMem {q : E3} (h : ∀ k, q ∉ legRegion k) : q ∈ coreRegion :=
  fun k => by
    by_contra hc
    push Not at hc
    exact h k ⟨hc.1.le, hc.2.1.le, hc.2.2.le⟩

variable {β ι : Type*} [DecidableEq β] (L L' : List β) (pos : ι → ℕ) (leg : ι → Fin 4 → β)

open Classical in
/-- The block `t` of the row put in place. -/
def placeBlock (t : ι) (q : E3) : E3 :=
  if h : ∃ k, q ∈ legRegion k then
    routePoint L L' (leg t h.choose) (axisCoord h.choose q).1 (axisCoord h.choose q).2.1
      (axisCoord h.choose q).2.2
  else !₂[16 * (4 * (pos t : ℝ) + 3 / 2), 0, 0] + upturn q

variable {L L' pos leg}

/-- Beyond one a block follows the route of the leg. -/
theorem placeBlock_of_mem (t : ι) {k : Fin 4} {q : E3} (hk : q ∈ legRegion k) :
    placeBlock L L' pos leg t q =
      routePoint L L' (leg t k) (axisCoord k q).1 (axisCoord k q).2.1 (axisCoord k q).2.2 := by
  rw [placeBlock, dif_pos ⟨k, hk⟩]
  rw [legRegion_unique (Exists.choose_spec (⟨k, hk⟩ : ∃ k, q ∈ legRegion k)) hk]

variable (hleg : ∀ t k, L.idxOf (leg t k) = 4 * pos t + (k : ℕ))
include hleg

theorem blockMiddle_leg (t : ι) (k : Fin 4) :
    blockMiddle L (leg t k) = 16 * (4 * (pos t : ℝ) + 3 / 2) ∧ holeOf L (leg t k) = k := by
  have := hleg t k
  have := k.isLt
  refine ⟨?_, Fin.ext ?_⟩
  · rw [blockMiddle, show L.idxOf (leg t k) / 4 = pos t by omega]
  · simp only [holeOf]
    omega

/-- At the distance one the route of a leg begins on the turned block. -/
theorem routePoint_one (t : ι) (k : Fin 4) {u v : ℝ} (hu : |u| ≤ 1 / 8) :
    routePoint L L' (leg t k) 1 u v =
      !₂[16 * (4 * (pos t : ℝ) + 3 / 2), 0, 0] + upturn (axisPoint k 1 u v) := by
  obtain ⟨em, eh⟩ := blockMiddle_leg hleg t k
  have hl : legHeight k 1 u ≤ 17 := by linarith [(legHeight_one_mem k hu).2]
  have key := translate_upturn_axisPoint (L' := L') (leg t k) (s := 1) (u := u)
    (by linarith) (by rwa [eh]) v
  rw [em, eh] at key
  rw [key, routePoint]
  obtain ⟨r0, -⟩ := archRadius_mem (L'.idxOf (leg t k)) hu
  split_ifs with h1 h2
  · rw [eh]
    norm_num
  · have e : routeParameter L L' (leg t k) 1 u v =
        (archHeight L' - legHeight k 1 u) / archRadius (L'.idxOf (leg t k)) u := by
      rw [routeParameter, eh]
      ring
    rw [e, mul_div_cancel₀ _ (by linarith), sub_sub_cancel]
  · refine absurd ?_ h2
    have : routeParameter L L' (leg t k) 1 u v =
        (archHeight L' - legHeight k 1 u) / archRadius (L'.idxOf (leg t k)) u := by
      rw [routeParameter, eh]
      ring
    rw [this, one_le_div (by linarith)]
    have := twentyFive_le_stepStart L'.length
    simp only [archHeight]
    linarith [(legHeight_one_mem k hu).2, (archRadius_mem (L'.idxOf (leg t k)) hu).2]

/-- In the core a block is turned upwards. -/
theorem placeBlock_of_mem_core (t : ι) {q : E3} (hq : q ∈ coreRegion) (hm : IsModelPoint q) :
    placeBlock L L' pos leg t q = !₂[16 * (4 * (pos t : ℝ) + 3 / 2), 0, 0] + upturn q := by
  by_cases h : ∃ k, q ∈ legRegion k
  · obtain ⟨k, hk⟩ := h
    obtain ⟨-, hu, hv⟩ := hm.2 k hk
    have e : (axisCoord k q).1 = 1 :=
      le_antisymm ((hq k).resolve_right fun h => h.elim (fun h => by linarith) fun h => by
        linarith) hk.1
    rw [placeBlock_of_mem t hk, e, routePoint_one hleg t k hu.le]
    conv_rhs => rw [← axisPoint_axisCoord k q, e]
  · rw [placeBlock, dif_neg h]

omit hleg in
/-- A route is continuous on its domain. -/
theorem continuousOn_routePoint (hp : L.Perm L') (x : β) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => routePoint L L' x p.1 p.2.1 p.2.2)
      {p | |p.2.1| ≤ 1 / 8} := by
  have hs : Continuous smoothTransition := smoothTransition.continuous
  have hlp : Continuous fun p : ℝ × ℝ × ℝ => legPoint L L' x p.1 p.2.1 p.2.2 := by
    refine (PiLp.continuous_toLp _ _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · simp only [legCentre, legScale, uprightShare, slideShare]
      simp
      fun_prop
    · simpa using continuous_fst
    · simp only [legLift]
      simp
      refine Continuous.add (continuous_const.mul (continuous_finsetSum _ fun k _ => ?_))
        (continuous_snd.comp continuous_snd)
      split_ifs
      · unfold liftShare; fun_prop
      · exact continuous_const
  have hh : Continuous fun p : ℝ × ℝ × ℝ => legHeight (holeOf L x) 1 p.2.1 := by
    generalize holeOf L x = k
    fin_cases k <;> simp [legHeight] <;> fun_prop
  by_cases hx : L'.idxOf x % 2 = 0
  · simp only [routePoint, if_pos hx]
    exact (hlp.comp (show Continuous fun p : ℝ × ℝ × ℝ =>
      ((2 - p.1) * legHeight (holeOf L x) 1 p.2.1 + (p.1 - 1) * (joinHeight L' + p.2.2 / 4),
        p.2.1, p.2.2) by fun_prop)).continuousOn
  simp only [routePoint, if_neg hx]
  have hr : Continuous fun p : ℝ × ℝ × ℝ => archRadius (L'.idxOf x) p.2.1 := by
    simp only [archRadius, if_neg hx]
    fun_prop
  have ht : ContinuousOn (fun p : ℝ × ℝ × ℝ => routeParameter L L' x p.1 p.2.1 p.2.2)
      {p | |p.2.1| ≤ 1 / 8} := by
    have hne : ∀ p ∈ {p : ℝ × ℝ × ℝ | |p.2.1| ≤ 1 / 8}, archRadius (L'.idxOf x) p.2.1 ≠ 0 :=
      fun p hp => by linarith [(archRadius_mem (L'.idxOf x) hp).1]
    unfold routeParameter
    exact ((continuous_const.sub continuous_fst).continuousOn.mul
      ((continuous_const.sub hh).continuousOn.div hr.continuousOn hne)).add
      ((continuous_fst.sub continuous_const).continuousOn.mul
        ((show Continuous fun p : ℝ × ℝ × ℝ => -(archHeight L' - joinHeight L' - p.2.2 / 4) by
          fun_prop).continuousOn.div hr.continuousOn hne))
  refine ContinuousOn.if ?_ ?_ ?_
  · rintro p ⟨hu, hf⟩
    have hat : ContinuousAt (fun p : ℝ × ℝ × ℝ => routeParameter L L' x p.1 p.2.1 p.2.2) p := by
      have hne : archRadius (L'.idxOf x) p.2.1 ≠ 0 := by
        linarith [(archRadius_mem (L'.idxOf x) hu).1]
      unfold routeParameter
      exact ((continuous_const.sub continuous_fst).continuousAt.mul
        ((continuous_const.sub hh).continuousAt.div hr.continuousAt hne)).add
        ((continuous_fst.sub continuous_const).continuousAt.mul
          ((show Continuous fun p : ℝ × ℝ × ℝ => -(archHeight L' - joinHeight L' - p.2.2 / 4) by
            fun_prop).continuousAt.div hr.continuousAt hne))
    have e : 1 = routeParameter L L' x p.1 p.2.1 p.2.2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hf.2 (mem_interior_iff_mem_nhds.2
          ((hat.eventually_const_lt h).mono fun y hy => le_of_lt hy))
      · obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1 hf.1 _ (hat.eventually_lt_const h)
        exact (show ¬1 ≤ routeParameter L L' x y.1 y.2.1 y.2.2 from not_le.2 hy) hy'
    rw [← e]
    exact legPoint_eq_archPoint_right hp hx le_rfl (by
      have := (archRadius_mem (L'.idxOf x) hu).2
      simp only [archHeight]
      linarith)
  · exact (hlp.comp_continuousOn' ((continuous_const.continuousOn.sub
      (hr.continuousOn.mul ht)).prodMk (continuous_snd.continuousOn))).mono inter_subset_left
  · refine ContinuousOn.mono ?_ inter_subset_left
    have hg := contDiff_archTurn.continuous
    have hk := contDiff_archRise.continuous
    refine (PiLp.continuous_toLp _ _).comp_continuousOn' (continuousOn_pi.2 fun i => ?_)
    fin_cases i
    · exact continuous_const.continuousOn.add (hr.continuousOn.mul (hg.comp_continuousOn' ht))
    · exact continuous_const.continuousOn.add (hr.continuousOn.mul (hk.comp_continuousOn' ht))
    · exact (continuous_snd.comp continuous_snd).continuousOn

/-- A block is continuous on its model. -/
theorem continuousOn_placeBlock (hp : L.Perm L') (t : ι) :
    ContinuousOn (placeBlock L L' pos leg t) {q | IsModelPoint q} := by
  intro q hq
  have hc : ContinuousWithinAt (placeBlock L L' pos leg t)
      ({q | IsModelPoint q} ∩ coreRegion) q := by
    by_cases h : q ∈ coreRegion
    · refine ((continuous_const.add contDiff_upturn.continuous).continuousWithinAt).congr
        (fun y hy => placeBlock_of_mem_core hleg t hy.2 hy.1) ?_
      exact placeBlock_of_mem_core hleg t h hq
    · refine continuousWithinAt_of_notMem_closure fun hcl => h ?_
      exact isClosed_coreRegion.closure_subset (closure_mono inter_subset_right hcl)
  have hl : ∀ k, ContinuousWithinAt (placeBlock L L' pos leg t)
      ({q | IsModelPoint q} ∩ legRegion k) q := by
    intro k
    by_cases h : q ∈ legRegion k
    · have hr := (continuousOn_routePoint hp (leg t k)).comp
        (continuous_axisCoord k).continuousOn
        (fun y (hy : y ∈ legRegion k) => hy.2.1)
      exact ((hr q h).mono inter_subset_right).congr
        (fun y hy => placeBlock_of_mem t hy.2) (placeBlock_of_mem t h)
    · refine continuousWithinAt_of_notMem_closure fun hcl => h ?_
      exact (isClosed_legRegion k).closure_subset (closure_mono inter_subset_right hcl)
  refine (((((hc.union (hl 0)).union (hl 1)).union (hl 2)).union (hl 3))).mono fun y hy => ?_
  by_cases h : ∃ k, y ∈ legRegion k
  · obtain ⟨k, hk⟩ := h
    fin_cases k <;> simp_all
  · push Not at h
    exact .inl (.inl (.inl (.inl ⟨hy, mem_coreRegion_of_forall_notMem h⟩)))

omit hleg in
/-- The heights and sides of the turned core. -/
theorem upturn_bounds {q : E3} (hq : |q 0| + |q 1| ≤ 3) :
    |upturn q 0| ≤ 3 ∧ upturn q 1 ≤ 12 := by
  have := abs_le.1 (abs_smoothAbs_le (q 0 + q 1))
  have := abs_add_le (q 0) (q 1)
  have := le_abs_self (q 1)
  have := neg_abs_le (q 0)
  constructor <;> simp [upturn] <;> linarith

omit hleg in
/-- A point of a leg low down is on the turned straight leg. -/
theorem exists_axis_of_legPoint (x : β) {h u : ℝ} (hu : |u| ≤ 1 / 8)
    (h0 : legHeight (holeOf L x) 1 u ≤ h) (h1 : h ≤ 17) (v : ℝ) :
    ∃ s, 1 ≤ s ∧ legPoint L L' x h u v =
      !₂[blockMiddle L x, 0, 0] + upturn (axisPoint (holeOf L x) s u v) := by
  obtain ⟨s, hs, e⟩ : ∃ s, 1 ≤ s ∧ legHeight (holeOf L x) s u = h := by
    generalize holeOf L x = k at h0
    refine ⟨1 + (h - legHeight k 1 u) / ![2, 4, 4, 2] k, ?_, ?_⟩
    · have : (0 : ℝ) < ![2, 4, 4, 2] k := by fin_cases k <;> norm_num
      have := div_nonneg (sub_nonneg.2 h0) this.le
      linarith
    · fin_cases k <;> simp [legHeight] <;> ring
  refine ⟨s, hs, ?_⟩
  rw [translate_upturn_axisPoint (L' := L') x (by linarith [abs_le.1 hu]) (by rwa [e]), e]

omit hleg in
/-- A turned core point on a route is at the start of the route. -/
theorem core_eq_route {x : β} {t : ι} {q : E3}
    (hm : IsModelPoint q) {s u v : ℝ} (hs : s ∈ Icc (1 : ℝ) 2)
    (hu : |u| ≤ 1 / 8) (hv : |v| ≤ 1 / 8)
    (e : routePoint L L' x s u v = !₂[16 * (4 * (pos t : ℝ) + 3 / 2), 0, 0] + upturn q) :
    q ∈ legRegion (holeOf L x) := by
  obtain ⟨b0, b1⟩ := upturn_bounds hm.1
  have h25 := twentyFive_le_stepStart L'.length
  rcases routePoint_cases (L := L) (L' := L') (x := x) hs hu hv with
    ⟨h, h0, e', -, -⟩ | ⟨-, -, -, hg, -⟩
  swap
  · rw [e] at hg
    simp at hg
    linarith
  rw [e'] at e
  have hh : h ≤ 12 := by
    have := congrArg (fun p : E3 => p 1) e
    simp [legPoint] at this
    linarith
  obtain ⟨s', hs', e''⟩ := exists_axis_of_legPoint (L' := L') x hu h0 (by linarith) v
  have ex := congrArg (fun p : E3 => p 0) e
  simp only [legPoint, (legCentre_eq_slanted (L' := L') x (show h ≤ 17 by linarith)).1] at ex
  simp at ex
  have hslope : |legSlope (holeOf L x) * h| ≤ 6 := by
    rw [abs_mul]
    have : |legSlope (holeOf L x)| ≤ 1 / 2 := by
      generalize holeOf L x = k
      fin_cases k <;> norm_num [legSlope]
    nlinarith [abs_of_nonneg (show 0 ≤ h by linarith [(legHeight_one_mem (holeOf L x) hu).1]),
      abs_nonneg (legSlope (holeOf L x))]
  have hwu : |legScale L x h * u| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_nonneg (by linarith [(legScale_mem (L := L) x h).1])]
    nlinarith [(legScale_mem (L := L) x h).2, abs_nonneg u]
  have hblock : blockMiddle L x = 16 * (4 * (pos t : ℝ) + 3 / 2) := by
    rw [blockMiddle] at ex ⊢
    have := abs_le.1 b0
    have := abs_le.1 hslope
    have := abs_le.1 hwu
    rcases lt_trichotomy (L.idxOf x / 4) (pos t) with c | c | c
    · have : ((L.idxOf x / 4 : ℕ) : ℝ) + 1 ≤ pos t := by exact_mod_cast c
      linarith
    · rw [c]
    · have : (pos t : ℝ) + 1 ≤ (L.idxOf x / 4 : ℕ) := by exact_mod_cast c
      linarith
  rw [e'', hblock] at e
  rw [← upturn_injective (add_left_cancel e), legRegion, mem_ofPred_eq, axisCoord_axisPoint]
  exact ⟨hs', hu, hv⟩

/-- Blocks meet only at the ends of the routes of one pair. -/
theorem placeBlock_inj (hp : L.Perm L') (hn : L'.Nodup) (hpos : Function.Injective pos)
    (hmem : ∀ t k, leg t k ∈ L) {t t' : ι} {q q' : E3} (hq : IsModelPoint q)
    (hq' : IsModelPoint q') (e : placeBlock L L' pos leg t q = placeBlock L L' pos leg t' q') :
    (t = t' ∧ q = q') ∨ ∃ k k', q ∈ legRegion k ∧ q' ∈ legRegion k' ∧
      L'.idxOf (leg t k) / 2 = L'.idxOf (leg t' k') / 2 ∧ leg t k ≠ leg t' k' ∧
      (axisCoord k q).1 = 2 ∧ (axisCoord k' q').1 = 2 ∧
      (axisCoord k' q').2.1 = -(axisCoord k q).2.1 ∧
      (axisCoord k' q').2.2 = (axisCoord k q).2.2 := by
  have both : ∀ {t t' : ι} {q q' : E3} {k k'}, IsModelPoint q → IsModelPoint q' →
      q ∈ legRegion k → q' ∈ legRegion k' →
      placeBlock L L' pos leg t q = placeBlock L L' pos leg t' q' →
      (t = t' ∧ q = q') ∨ ∃ k k', q ∈ legRegion k ∧ q' ∈ legRegion k' ∧
        L'.idxOf (leg t k) / 2 = L'.idxOf (leg t' k') / 2 ∧ leg t k ≠ leg t' k' ∧
        (axisCoord k q).1 = 2 ∧ (axisCoord k' q').1 = 2 ∧
        (axisCoord k' q').2.1 = -(axisCoord k q).2.1 ∧
        (axisCoord k' q').2.2 = (axisCoord k q).2.2 := by
    intro t t' q q' k k' hq hq' hk hk' e
    rw [placeBlock_of_mem t hk, placeBlock_of_mem t' hk'] at e
    rcases routePoint_inj hp hn (hmem t k) (hmem t' k') ⟨hk.1, (hq.2 k hk).1⟩
      ⟨hk'.1, (hq'.2 k' hk').1⟩ hk.2.1 hk'.2.1 hk.2.2 hk'.2.2 e with ⟨ex, e1, e2, e3⟩ | h
    · have := congrArg (L.idxOf ·) ex
      simp only [hleg] at this
      have := k.isLt
      have := k'.isLt
      obtain rfl : t = t' := hpos (by omega)
      obtain rfl : k = k' := Fin.ext (by omega)
      exact .inl ⟨rfl, by rw [← axisPoint_axisCoord k q, ← axisPoint_axisCoord k q', e1, e2, e3]⟩
    · exact .inr ⟨k, k', hk, hk', h⟩
  by_cases hc : ∃ k, q ∈ legRegion k <;> by_cases hc' : ∃ k, q' ∈ legRegion k
  · obtain ⟨k, hk⟩ := hc
    obtain ⟨k', hk'⟩ := hc'
    exact both hq hq' hk hk' e
  · obtain ⟨k, hk⟩ := hc
    push Not at hc'
    have hcore := mem_coreRegion_of_forall_notMem hc'
    rw [placeBlock_of_mem t hk, placeBlock_of_mem_core hleg t' hcore hq'] at e
    exact absurd (core_eq_route hq' ⟨hk.1, (hq.2 k hk).1⟩ hk.2.1 hk.2.2 e) (hc' _)
  · obtain ⟨k', hk'⟩ := hc'
    push Not at hc
    have hcore := mem_coreRegion_of_forall_notMem hc
    rw [placeBlock_of_mem t' hk', placeBlock_of_mem_core hleg t hcore hq] at e
    exact absurd (core_eq_route hq ⟨hk'.1, (hq'.2 k' hk').1⟩ hk'.2.1 hk'.2.2 e.symm)
      (hc _)
  · push Not at hc hc'
    rw [placeBlock_of_mem_core hleg t (mem_coreRegion_of_forall_notMem hc) hq,
      placeBlock_of_mem_core hleg t' (mem_coreRegion_of_forall_notMem hc') hq'] at e
    obtain rfl : t = t' := hpos (by
      have ex := congrArg (fun p : E3 => p 0) e
      simp at ex
      have := abs_le.1 (upturn_bounds hq.1).1
      have := abs_le.1 (upturn_bounds hq'.1).1
      rcases lt_trichotomy (pos t) (pos t') with c | c | c
      · have : (pos t : ℝ) + 1 ≤ pos t' := by exact_mod_cast c
        linarith
      · exact c
      · have : (pos t' : ℝ) + 1 ≤ pos t := by exact_mod_cast c
        linarith)
    exact .inl ⟨rfl, upturn_injective (add_left_cancel e)⟩

end Canon.ChainMail

end
