import Canon.Lemmas.CobordismSingularities.ConeIsNeighbourhood
import Canon.Lemmas.Supplements.CobordismAction.CutBeadDistance
import Canon.Lemmas.Supplements.CobordismAction.CutBeadRadial
import Canon.Lemmas.Supplements.CobordismAction.FlatCones
import Canon.Lemmas.Supplements.CobordismAction.Proofs.CutCones
import Canon.Lemmas.Supplements.CobordismAction.Proofs.CutFlatFrames

/-!
# The flat ball with its bead cut out

The flat ball with a bead in its middle, with this bead cut out, is a neighbourhood of one singular
point.  So it lies in the component of the cone on the link of the bead.

## Main results

* `Supplements.isConeNeighbourhood_flatBall`: the neighbourhood.
* `Supplements.π₀_mk_cutTuple_flatBall`: the component.
-/

open Bundle CobordismSingularities HigherBord HigherFusion Opposite
open CobordismSingularities.Collar (push push_apply_of_notMem push_zero)

noncomputable section

namespace Supplements

variable {len : Fin 3 → ℕ}

/-- The squares of the offsets from the centre of a gap. -/
theorem gapOffset_add_sq {n : ℕ} {t : ℝ} (h : |t| ≤ 2) : gapOffset (4 * n + t) ^ 2 = t ^ 2 := by
  have h' : Set.EqOn (fun t : ℝ => gapOffset (4 * n + t) ^ 2) (fun t => t ^ 2) (Set.Ioo (-2) 2) :=
    fun t ht => by
      have h₁ : 4 * (n : ℝ) + t - 4 * ((n : ℤ) : ℝ) = t := by
        push_cast
        ring
      have h₂ := gapOffset_eq (h₁.symm ▸ abs_lt.2 ht)
      rw [h₁] at h₂
      exact congrArg (· ^ 2) h₂
  refine h'.closure (continuous_gapOffset_sq.comp (by fun_prop)) (by fun_prop) ?_
  rw [closure_Ioo (by norm_num)]
  exact abs_le.1 h

/-- The positions of the points of the flat ball. -/
theorem radialPlace_two : radialPlace 2 = Prod.fst :=
  funext fun _ => funext fun i => if_pos (Fin.le_last i)

/-- The derivatives of the constant times. -/
theorem fderiv_radialTime_of_lt {k d : Fin 3} (h : d < k) (q v : (Fin 3 → ℝ) × (Fin 1 → ℝ)) :
    fderiv ℝ (radialTime k) q v d = 0 := by
  have h₁ := hasFDerivAt_pi'.1 ((contDiff_radialTime k).differentiable (by simp) q).hasFDerivAt d
  simp only [radialTime_of_lt h] at h₁
  exact DFunLike.congr_fun (h₁.unique (hasFDerivAt_const _ _)) v

/-- The derivative of the times of the flat ball. -/
theorem fderiv_radialTime_two (q : (Fin 3 → ℝ) × (Fin 1 → ℝ)) (w : Fin 3 → ℝ) :
    fderiv ℝ (radialTime 2) q (w, 0) = ![0, 0, (∑ i, q.1 i * w i) / 16] := by
  funext d
  fin_cases d
  · exact fderiv_radialTime_of_lt (by decide) _ _
  · exact fderiv_radialTime_of_lt (by decide) _ _
  · exact fderiv_radialTime_self 2 q w

/-- The points and vectors of the strata of the flat ball with its bead cut out.  The framing that
follows the picture multiplies the last coordinate of a vector by a positive function. -/
theorem exists_mem_cutGraph_flatBall_iff (e : GapBead len) : ∃ μ : SpacePoint 0 → ℝ,
    (∀ q, ∑ i, q.1 i ^ 2 < 16 → 0 < μ q) ∧ (∀ q, q.1 2 ^ 2 ≤ 9 / 16 → μ q = 1) ∧
      ∀ (j : Fin 4) (z : (gapDatum len).toShape.Graph j 0),
        z ∈ (cutModel len).cutGraph (flatBall e).toTuple j 0 ↔
          ∃ u v : Fin 3 → ℝ, ∑ i, u i ^ 2 < 16 ∧ ∃ y ∈ cutGraphs len 0 j,
            ((|u 0| < 1 ∧ |u 1| < 1) ∧ y.1.1.2.1 = beadPoint e + ![u 0, u 1, gapHeight (u 2)] ∨
              ¬ (|u 0| < 1 ∧ |u 1| < 1) ∧ y.1.1.2.1 ∉ cutCore) ∧
            y.1.2.2 = ![v 0, v 1, μ (u, z.1.1.2.2) * v 2] ∧
            z.1.1.1 = push (cutModel len).place (extendZero 3 u) + y.1.1.1 ∧
            z.1.1.2.1 = ![1 / 2, 1 / 2, 1 / 2 + (∑ i, u i ^ 2) / 32] ∧
            z.1.2.1 = push (cutModel len).place (extendZero 3 v) + y.1.2.1 ∧
            z.1.2.2 = ![0, 0, (∑ i, u i * v i) / 16] ∧ z.2 = y.2 := by
  have hplace : (flatBall e).place = Prod.fst := radialPlace_two
  have hderiv : ∀ (q : SpacePoint 0) (w : Fin 3 → ℝ),
      fderiv ℝ (flatBall e).time (q.1, q.2.1) (w, 0) = ![0, 0, (∑ i, q.1 i * w i) / 16] :=
    fun q w => fderiv_radialTime_two (q.1, q.2.1) w
  have htube : ∀ q : SpacePoint 0, q ∈ (flatBall e).tube ↔ |q.1 0| < 1 ∧ |q.1 1| < 1 := fun q => by
    change |4 * ((e.1.1 : ℕ) : ℝ) + q.1 0 - 4 * ((e.1.1 : ℕ) : ℝ)| < 1 ∧
      |4 * ((e.1.2 : ℕ) : ℝ) + q.1 1 - 4 * ((e.1.2 : ℕ) : ℝ)| < 1 ↔ _
    rw [add_sub_cancel_left, add_sub_cancel_left]
  have hcoord : ∀ q : SpacePoint 0, coordinateMap (flatBall e).coord (q.1, q.2.1) =
      beadPoint e + ![q.1 0, q.1 1, gapHeight (q.1 2)] := fun q => by
    funext i
    fin_cases i <;> rfl
  have hslope : ∀ q : SpacePoint 0, coordinateSlope (flatBall e).coord (q.1, q.2.1) =
      ![1, 1, gapSlope (q.1 2)] := fun q => by
    refine (coordinateSlope_gapCoord (contDiff_const.add contDiff_gapHeight) (q.1, q.2.1)).trans ?_
    rw [((hasDerivAt_gapHeight (q.1 2)).const_add _).deriv]
  have htime : ∀ q : SpacePoint 0, (flatBall e).time (q.1, q.2.1) =
      ![1 / 2, 1 / 2, 1 / 2 + (∑ i, q.1 i ^ 2) / 32] := fun q =>
    (radialTime_two _).trans (by rw [Fin.sum_univ_three])
  have hfst : ∀ (q : SpacePoint 0) (w : Fin 3 → ℝ),
      fderiv ℝ Prod.fst (q.1, q.2.1) (w, (0 : Fin 1 → ℝ)) = w := fun q w => by
    rw [fderiv_fst]
    rfl
  have hdomain : ∀ q : SpacePoint 0, ∑ i, q.1 i ^ 2 < 16 →
      q ∈ timeDomain (flatBall e).I (flatBall e).time ((flatBall e).part 0) := fun q hq => by
    refine ⟨Set.mem_univ _, fun d => ?_⟩
    have h₇ := SingularityDatum.coneIntervals_span (n := 3) (k := 2) d q.2
    have h₈ : 0 ≤ ∑ i, q.1 i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    change (coneIntervals 3 2 d).a 0 q.2 < (flatBall e).time (q.1, q.2.1) d ∧
      (flatBall e).time (q.1, q.2.1) d < (coneIntervals 3 2 d).b (Fin.last _) q.2
    rw [h₇.1, h₇.2, htime q]
    fin_cases d
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨show 0 < 1 / 2 + (∑ i, q.1 i ^ 2) / 32 by linarith,
        show 1 / 2 + (∑ i, q.1 i ^ 2) / 32 < 1 by linarith⟩
  obtain ⟨μ, hμ₀, hμ₁, hμ⟩ := (flatBall e).exists_mem_cutGraph_iff fun q _ => by
    rw [hslope]
    exact ⟨rfl, rfl⟩
  refine ⟨μ, fun q hq => hμ₀ 0 q (hdomain q hq), fun q hq => ?_, fun j z => (hμ j 0 z).trans ?_⟩
  · have h : |q.1 2| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (hq.trans (by norm_num))
    refine hμ₁ q (by rw [hslope]; exact gapSlope_of_abs_le h) ?_
    rw [hcoord]
    change gapOffset (4 * ((e.2 : ℕ) : ℝ) + gapHeight (q.1 2)) ^ 2 ≤ _
    rwa [gapHeight_of_abs_le h, gapOffset_add_sq (h.trans one_le_two)]
  constructor
  · rintro ⟨q, hq, v, y, hy, h₁, h₂, h₃, h₄⟩
    rw [hplace, hfst, hderiv] at h₃
    refine ⟨q.1, v, (sum_sq_lt_of_mem_box hq.2).1, y, hy, ?_, ?_, ?_, ?_, ?_, ?_, h₄⟩
    · rw [← htube, ← hcoord, eq_comm]
      exact h₁
    · rw [h₃]
      exact h₂
    · rw [h₃]
    · rw [h₃]
      exact htime q
    · rw [h₃]
    · rw [h₃]
  · rintro ⟨u, v, hu, y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    refine ⟨(u, z.1.1.2.2), hdomain _ hu, v, y, hy, ?_, h₂, ?_, h₇⟩
    · rw [htube, hcoord, eq_comm]
      exact h₁
    · rw [hplace, hfst, hderiv]
      exact Prod.ext (Prod.ext h₃ (Prod.ext (h₄.trans (htime (u, z.1.1.2.2)).symm) rfl))
        (Prod.ext h₅ h₆)

/-- Vertical vectors of the cut region without change of the position are vectors of its graphs. -/
theorem exists_mem_cutGraphs_of_vertical {l : ℕ} {j : Fin 4} {y : (gapDatum len).toShape.Graph j l}
    (hy : y ∈ cutGraphs len l j) {w : Fin 3 → ℝ}
    (hw : ∀ p ∈ cutPoints len l j, p.2 = y.1.1.2 → (0, w) ∈ verticalSpace (cutPoints len l j) p) :
    ∃ y' ∈ cutGraphs len l j, y'.1.1 = y.1.1 ∧ y'.1.2.2 = w := by
  obtain ⟨Φ, -, -, hU⟩ := isFramedRegion_cutGraphs (len := len) (l := l) j
  rw [hU] at hy ⊢
  obtain ⟨q, rfl⟩ := hy
  exact ⟨_, ⟨⟨(q.1.1, (0, w)), ⟨q.2.1.1, hw _ q.2.1.1 rfl⟩, q.2.2⟩, rfl⟩, rfl, rfl⟩

/-- A bead over the gap of another bead is the same bead. -/
theorem eq_zero_of_beadPoint_eq {e e' : GapBead len} {u : Fin 3 → ℝ} (h₀ : |u 0| < 1)
    (h₁ : |u 1| < 1) (h : beadPoint e' = beadPoint e + ![u 0, u 1, gapHeight (u 2)]) :
    e' = e ∧ u = 0 := by
  have h₂ := abs_gapHeight_le (u 2)
  have h₃ : beadPoint e' = beadPoint e := by
    refine eq_of_gapVector_eq_zero (gapVector_beadPoint _) (gapVector_beadPoint _) fun i => ?_
    rw [h, Pi.add_apply, add_sub_cancel_left]
    fin_cases i
    exacts [h₀.trans (by norm_num), h₁.trans (by norm_num), h₂.trans_lt (by norm_num)]
  have h₄ : ![u 0, u 1, gapHeight (u 2)] = 0 := left_eq_add.1 (h₃.symm.trans h)
  have h₅ : |u 2| < 1 := not_le.1 fun h₅ => by
    have h₆ := one_le_abs_gapHeight h₅
    rw [show gapHeight (u 2) = 0 from congrFun h₄ 2, abs_zero] at h₆
    exact h₆.not_gt one_pos
  refine ⟨disjoint_cutBead.eq (Set.not_disjoint_iff.2 ⟨((0, beadPoint e', ExtSimplex.vertex 0) :
    Total 7 3 0), rfl, Prod.ext rfl h₃⟩), funext fun i => ?_⟩
  fin_cases i
  exacts [congrFun h₄ 0, congrFun h₄ 1, (gapHeight_of_abs_le h₅.le).symm.trans (congrFun h₄ 2)]

/-- The flat ball with its bead cut out has one singular point, the vertex of the cone. -/
theorem cutTuple_flatBall_last (e : GapBead len) :
    ((cutModel len).cutTuple (flatBall e).toTuple).1.2 (Fin.last 3) 0 =
      (gapDatum len).coneGraphs e (Fin.last 3) 0 := by
  obtain ⟨μ, hμ₀, -, hμ⟩ := exists_mem_cutGraph_flatBall_iff e
  have hpush : push (cutModel len).place (extendZero 3 0) = 0 := by
    rw [show extendZero 3 (0 : Fin 3 → ℝ) = 0 from funext fun p => by simp [extendZero],
      push_zero (cutModel len).place_injective]
  refine .trans (Set.ext fun z => (hμ 3 z).trans ?_) ((gapDatum len).coneGraphs_last e 0).symm
  constructor
  · rintro ⟨u, v, -, y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    obtain ⟨e', hy₁, hy₂, hy₃⟩ := mem_cutGraphs_three_iff.1 hy
    obtain ⟨hy₀, hy₁⟩ := Prod.mk.inj hy₁
    rw [← hy₁] at h₁
    obtain ⟨⟨h₀, h₁⟩, h⟩ := h₁.resolve_right fun h => h.2 (beadPoint_mem_cutCore e')
    obtain ⟨rfl, rfl⟩ := eq_zero_of_beadPoint_eq h₀ h₁ h
    rw [← hy₂] at h₂ h₅
    have hv : v = 0 := by
      funext i
      fin_cases i
      exacts [(congrFun h₂ 0).symm, (congrFun h₂ 1).symm,
        (mul_eq_zero.1 (congrFun h₂ 2).symm).resolve_left (hμ₀ _ (by simp)).ne']
    subst hv
    have ht : z.1.1.2.1 = fun _ => 1 / 2 := h₄.trans (funext fun d => by fin_cases d <;> simp)
    have hw : z.1.2.2 = 0 := h₆.trans (funext fun d => by fin_cases d <;> simp)
    refine ⟨?_, fun d => ?_, fun d _ => congrFun ht d, ?_, fun d _ => congrFun hw d, ?_⟩
    · rw [h₃, hpush, ← hy₀, add_zero]
    · rw [(SingularityDatum.coneIntervals_span (n := 3) (k := 2) d _).1,
        (SingularityDatum.coneIntervals_span (n := 3) (k := 2) d _).2, ht]
      norm_num
    · rw [h₅, hpush]
      exact add_zero _
    · rw [h₇, ← hy₃]
      exact TotalSpace.ext rfl (heq_of_eq (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _))
  · rintro ⟨h₁, -, h₃, h₄, h₅, h₆⟩
    refine ⟨0, 0, by simp, (((0, (beadPoint e, z.1.1.2.2)), 0), ⟨WithTopology.toTopology ⊥ e, 0⟩),
      mem_cutGraphs_three_iff.2 ⟨e, rfl, rfl, rfl⟩, Or.inl ⟨by simp, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [left_eq_add]
      funext i
      fin_cases i
      exacts [rfl, rfl, gapHeight_of_abs_le (by simp)]
    · funext i
      fin_cases i <;> simp
    · rw [h₁, hpush]
      exact (add_zero _).symm
    · funext d
      rw [h₃ d d.isLt]
      fin_cases d <;> simp
    · rw [h₄, hpush]
      exact (add_zero _).symm
    · funext d
      rw [h₅ d d.isLt]
      fin_cases d <;> simp
    · rw [h₆]
      exact TotalSpace.ext rfl (heq_of_eq (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _))

/-- **The flat ball with its bead cut out is a neighbourhood of the singular point.** -/
theorem isConeNeighbourhood_flatBall (e : GapBead len) : (gapDatum len).IsConeNeighbourhood e
    ((cutModel len).cutTuple (flatBall e).toTuple) := by
  obtain ⟨μ, -, hμ₁, hμ⟩ := exists_mem_cutGraph_flatBall_iff e
  have hlift : ∀ (j : Fin 4) (z : (gapDatum len).toShape.Graph j 0)
      (_ : z ∈ (cutModel len).cutGraph (flatBall e).toTuple j 0), ∃ u : Fin 3 → ℝ,
        z.1.1.2.1 2 = 1 / 2 + (∑ i, u i ^ 2) / 32 ∧ ∃ y ∈ cutGraphs len 0 j,
          ((|u 0| < 1 ∧ |u 1| < 1) ∧ y.1.1.2.1 = beadPoint e + ![u 0, u 1, gapHeight (u 2)] ∨
            ¬ (|u 0| < 1 ∧ |u 1| < 1) ∧ y.1.1.2.1 ∉ cutCore) ∧
          ∀ y' ∈ cutGraphs len 0 j, y'.1.1 = y.1.1 → ∀ v : Fin 3 → ℝ,
            y'.1.2.2 = ![v 0, v 1, μ (u, z.1.1.2.2) * v 2] →
              ∃ z' ∈ (cutModel len).cutGraph (flatBall e).toTuple j 0, z'.1.1 = z.1.1 ∧
                z'.1.2.1 0 = y'.1.2.1 0 ∧ z'.1.2.2 2 = (∑ i, u i * v i) / 16 := by
    intro j z hz
    obtain ⟨u, v, hu, y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := (hμ j z).1 hz
    refine ⟨u, congrFun h₄ 2, y, hy, h₁, fun y' hy' h v' hv' => ?_⟩
    refine ⟨((z.1.1, (push (cutModel len).place (extendZero 3 v') + y'.1.2.1,
      ![0, 0, (∑ i, u i * v' i) / 16])), y'.2), (hμ j _).2 ⟨u, v', hu, y', hy', ?_, hv', ?_, h₄,
        rfl, rfl, rfl⟩, rfl, ?_, rfl⟩
    · rwa [h]
    · rwa [h]
    · refine add_eq_right.2 (push_apply_of_notMem ?_ _)
      rintro ⟨p, hp⟩
      change 8 * p + 10 = 0 at hp
      omega
  refine
    { span := fun s => SingularityDatum.coneIntervals_span (n := 3) (k := 2) 2 s
      outer := fun a s => (SingularityDatum.coneIntervals_outer (n := 3) le_rfl a s).imp
        (·.trans_lt (by norm_num)) ((by norm_num : (1 / 2 : ℝ) < 3 / 4).trans_le ·)
      top := fun j hj => absurd (Fin.le_last j) (not_le.2 hj)
      cones := fun a j => ⟨1, one_pos, fun β z hz => mem_cutTuple_cutModel_iff _ a j β hz⟩
      lower := fun d hd a j β z hz => ?_
      half_le := fun j β z hz => ?_
      near := ?_
      regular := fun j β z hz h w => ?_
      intervals := rfl
      vertex := cutTuple_flatBall_last e
      flat := ⟨1, one_pos, fun j z _ hz => ?_⟩ }
  · obtain rfl := Subsingleton.elim β 0
    obtain ⟨u, v, hu, y, hy, h₁, h₂, h₃, h₄, -⟩ := (hμ j z).1 hz
    have ht : z.1.1.2.1 d = 1 / 2 := by
      rw [h₄]
      obtain rfl | rfl : d = 0 ∨ d = 1 := by
        have : d < 2 := hd
        omega
      exacts [rfl, rfl]
    rw [ht]
    exact (SingularityDatum.coneIntervals_outer (n := 3) hd.le a z.1.1.2.2).symm.imp
      ((by norm_num : (1 / 2 : ℝ) < 3 / 4).trans_le ·) (·.trans_lt (by norm_num))
  · obtain rfl := Subsingleton.elim β 0
    obtain ⟨u, v, hu, y, hy, h₁, h₂, h₃, h₄, -⟩ := (hμ j z).1 hz
    have ht : z.1.1.2.1 2 = 1 / 2 + (∑ i, u i ^ 2) / 32 := congrFun h₄ 2
    exact (le_add_of_nonneg_right (by positivity)).trans_eq ht.symm
  · refine ⟨1 / 128, by norm_num, fun j β => ?_⟩
    obtain rfl := Subsingleton.elim β 0
    revert j
    refine Fin.lastCases (fun z hz _ h₁ => ?_) fun j z hz h₀ h₁ => ?_
    · have h₂ := (((cutTuple_flatBall_last e).trans
        ((gapDatum len).coneGraphs_last e 0)).subset hz).1
      exact absurd (h₁.trans_eq (congrFun h₂ _)) (by norm_num)
    obtain ⟨u, hu, y, hy, hyu, hv⟩ := hlift j.castSucc z hz
    have hi : ∀ i, |u i| < 1 / 2 := fun i => by
      have h₂ := Finset.single_le_sum (f := fun i => u i ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ i)
      have h₃ : 1 / 2 + (∑ i, u i ^ 2) / 32 < 1 / 2 + 1 / 128 := hu.symm.trans_lt h₀
      exact abs_lt_of_sq_lt_sq (by linarith) (by norm_num)
    have hq : ∀ i, y.1.1.2.1 i - beadPoint e i = u i := fun i => by
      rw [(hyu.resolve_right fun h => h.1 ⟨(hi 0).trans (by norm_num),
        (hi 1).trans (by norm_num)⟩).2, Pi.add_apply, add_sub_cancel_left]
      fin_cases i
      exacts [rfl, rfl, gapHeight_of_abs_le ((hi 2).le.trans (by norm_num))]
    obtain ⟨w, hw, hw'⟩ := exists_radial_mem_cutGraphs hy fun i => (hq i).symm ▸ hi i
    simp only [hq] at hw
    refine ⟨(∑ i, u i * w i) / 16, by positivity, fun r w' => ?_⟩
    obtain ⟨y', hy', h₂, h₃, h₄⟩ := hw' r
    obtain ⟨z', hz', h₅, h₆, h₇⟩ := hv y' hy' h₂ (r • w) (by
      rw [h₄, hμ₁ _ ((sq_lt_sq' (abs_lt.1 (hi 2)).1 (abs_lt.1 (hi 2)).2).le.trans (by norm_num)),
        one_mul]
      funext i
      fin_cases i <;> rfl)
    refine ⟨z', hz', h₅, h₆.trans h₃, h₇.trans ?_, fun d hd => absurd hd (not_lt.2 (Fin.le_last d))⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ r, ← Finset.mul_sum]
    ring
  · obtain rfl := Subsingleton.elim β 0
    obtain ⟨u, hu, y, hy, hyu, hv⟩ := hlift j z hz
    have hu₀ : 0 < ∑ i, u i ^ 2 := by
      have : 1 / 2 < 1 / 2 + (∑ i, u i ^ 2) / 32 := h.trans_eq hu
      linarith
    suffices h : ∃ y' ∈ cutGraphs len 0 j, y'.1.1 = y.1.1 ∧ ∃ v : Fin 3 → ℝ,
        y'.1.2.2 = ![v 0, v 1, μ (u, z.1.1.2.2) * v 2] ∧ ∑ i, u i * v i = 16 * w 2 by
      obtain ⟨y', hy', h₁, v, h₂, h₃⟩ := h
      obtain ⟨z', hz', h₄, -, h₅⟩ := hv y' hy' h₁ v h₂
      refine ⟨z', hz', h₄, fun d hd => ?_⟩
      obtain rfl : d = 2 := Fin.last_le_iff.1 hd
      rw [h₅, h₃, mul_div_cancel_left₀ _ (by norm_num)]
    rcases hyu with ⟨h₀, h₁⟩ | ⟨-, h₁⟩
    · rcases le_or_gt (u 2 ^ 2) (9 / 16) with h₂ | h₂
      · have h₃ : |u 2| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (h₂.trans (by norm_num))
        have hq : ∀ i, y.1.1.2.1 i - beadPoint e i = u i := fun i => by
          rw [h₁, Pi.add_apply, add_sub_cancel_left]
          fin_cases i
          exacts [rfl, rfl, gapHeight_of_abs_le h₃]
        have hne : y.1.1.2.1 ≠ beadPoint e := fun h => hu₀.ne' (Finset.sum_eq_zero fun i _ => by
          rw [← hq, h, sub_self]
          norm_num)
        rcases j.eq_castSucc_or_eq_last with ⟨j, rfl⟩ | rfl
        · obtain ⟨y', hy', h₄, h₅⟩ := exists_distance_mem_cutGraphs hy (fun i => by
            rw [hq]
            fin_cases i
            exacts [h₀.1.le, h₀.2.le, h₃]) hne (16 * w 2)
          simp only [hq] at h₅
          refine ⟨y', hy', h₄, y'.1.2.2, ?_, h₅⟩
          rw [hμ₁ _ h₂, one_mul]
          funext i
          fin_cases i <;> rfl
        · obtain ⟨e', hy₁, -⟩ := mem_cutGraphs_three_iff.1 hy
          have h₄ := (eq_zero_of_beadPoint_eq h₀.1 h₀.2 ((Prod.mk.inj hy₁).2.trans h₁)).2
          simp [h₄] at hu₀
      · have h₃ : 9 / 16 < gapOffset (y.1.1.2.1 2) ^ 2 := by
          rw [h₁]
          refine lt_of_lt_of_eq ?_ (gapOffset_add_sq (abs_gapHeight_le _)).symm
          rcases le_total |u 2| 1 with h₃ | h₃
          · rwa [gapHeight_of_abs_le h₃]
          · exact (by norm_num : (9 / 16 : ℝ) < 1).trans_le
              ((one_le_sq_iff_one_le_abs _).2 (one_le_abs_gapHeight h₃))
        have h₄ : u 2 ≠ 0 := fun h₄ => by
          norm_num [h₄] at h₂
        obtain ⟨y', hy', h₅, h₆⟩ := exists_mem_cutGraphs_of_vertical hy
          (w := (μ (u, z.1.1.2.2) * (16 * w 2 / u 2)) • Pi.single 2 1) fun p hp hpy => by
            have h := Submodule.smul_mem _ (μ (u, z.1.1.2.2) * (16 * w 2 / u 2))
              (height_mem_verticalSpace_cutPoints hp (by rwa [hpy]))
            rwa [Prod.smul_mk, smul_zero] at h
        refine ⟨y', hy', h₅, Pi.single 2 (16 * w 2 / u 2), h₆.trans ?_, ?_⟩
        · funext i
          fin_cases i <;> simp
        · rw [Fin.sum_univ_three]
          simp [mul_div_cancel₀, h₄]
    · obtain ⟨y', hy', h₂, h₃⟩ := exists_mem_cutGraphs_of_vertical hy fun p hp hpy =>
        (isPictureRelation_cutPoints j OrderHom.id).mem_verticalSpace_of_notMem hp (by rwa [hpy])
          ![16 * w 2 / (∑ i, u i ^ 2) * u 0, 16 * w 2 / (∑ i, u i ^ 2) * u 1,
            μ (u, z.1.1.2.2) * (16 * w 2 / (∑ i, u i ^ 2) * u 2)]
      refine ⟨y', hy', h₂, (16 * w 2 / ∑ i, u i ^ 2) • u, h₃, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (u _), ← sq, ← Finset.mul_sum]
      exact div_mul_cancel₀ _ hu₀.ne'
  · have h := mem_cutTuple_cutModel_iff (flatBall e).toTuple 2 j 0 (z := z) hz
    rw [← cutTuple_flatBall_last e]
    exact h

/-- **The cut of a flat ball with a bead lies in the component of the cone of the bead.** -/
theorem π₀_mk_cutTuple_flatBall (e : GapBead len) :
    SSet.π₀.mk (X := ((gapDatum len).bord.obj (1 : ℕ)).obj (op (morphismIndex 3 3)))
      ((cutModel len).cutTuple (flatBall e).toTuple) =
      SSet.π₀.mk (X := ((gapDatum len).bord.obj (1 : ℕ)).obj (op (morphismIndex 3 3)))
        ((gapDatum len).cone e) :=
  (isConeNeighbourhood_flatBall e).π₀_mk_eq ((gapDatum len).isConeNeighbourhood_cone e)

end Supplements
