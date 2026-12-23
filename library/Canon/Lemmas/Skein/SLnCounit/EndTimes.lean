/-
Readings timed near the ends by the projection on the tangent there.
-/
import Canon.Lemmas.Analysis.IncreasingExtend
import Canon.Lemmas.Clasper.ArcReparam
import Canon.Lemmas.RibbonGraph.EvalLaws.ChordCurve
import Canon.Lemmas.Skein.SLnCounit.Fits
import Canon.Lemmas.Skein.SLnCounit.FramedDrawings
import Canon.Lemmas.Skein.SLnCounit.WebReadingChange

/-!
# Times measured on the tangents at the ends

A reading with smooth edges has smooth times in which, near every end, the time from the end is
the projection of the curve on the unit tangent there.  These times depend near an end only on
the curve as a set of points.

## Main definitions

* `Skein.SLnCounit.Reading.endDir`: the unit tangent at an end.
* `Skein.SLnCounit.endCoord`: the projection on a direction.
* `Skein.SLnCounit.Reading.IsEndTimed`: readings timed by the projection.

## Main results

* `Skein.SLnCounit.Reading.IsWeb.exists_endTimed`: the times exist.
* `Skein.SLnCounit.Reading.framedPoints_retime`: they keep the framed points.
-/

open Set Filter Topology RibbonGraphB
open scoped ContDiff

noncomputable section

namespace Skein.SLnCounit

variable {n : ℕ} {N : Net n}

/-! ### Directions and projections at the ends -/

/-- The velocity at an end into the edge. -/
def Reading.away (γ : Reading N) (x : Fin N.edges × Bool) : ℝ × ℝ × ℝ :=
  (-outward x.2) • γ.vel x

/-- The velocity into the edge at an end, with unit length. -/
def Reading.endDir (γ : Reading N) (x : Fin N.edges × Bool) : ℝ × ℝ × ℝ :=
  ‖γ.away x‖⁻¹ • γ.away x

/-- The projection on the direction `d`. -/
def endCoord (d q : ℝ × ℝ × ℝ) : ℝ :=
  dot3 q d / dot3 d d

/-- The projection of the reversed direction is the opposite one. -/
theorem endCoord_neg (d q : ℝ × ℝ × ℝ) : endCoord (-d) q = -endCoord d q := by
  simp only [endCoord, dot3, Prod.fst_neg, Prod.snd_neg]
  ring

/-- The projection of a multiple of the direction is the factor. -/
theorem endCoord_smul {d : ℝ × ℝ × ℝ} (hd : d ≠ 0) (k : ℝ) : endCoord d (k • d) = k := by
  rw [endCoord, div_eq_iff (dot3_self_pos hd).ne']
  simp only [dot3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The derivative of the projection of a curve. -/
theorem hasDerivWithinAt_endCoord {f : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {K : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f v K t) (p d : ℝ × ℝ × ℝ) :
    HasDerivWithinAt (fun u => endCoord d (f u - p)) (endCoord d v) K t := by
  have h1 := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t
    (hf.sub_const p))
  have h2 := (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt t (hf.sub_const p))
  have h3 := (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt t (hf.sub_const p))
  exact (((h1.mul_const d.1).add (h2.mul_const d.2.1)).add (h3.mul_const d.2.2)).div_const _

/-- The projection is smooth. -/
theorem contDiff_endCoord (p d : ℝ × ℝ × ℝ) : ContDiff ℝ ∞ fun q => endCoord d (q - p) := by
  unfold endCoord dot3
  fun_prop

/-- The edge times from an end. -/
theorem intoTime_mem_Icc (b : Bool) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    intoTime b u ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp only [intoTime_false, intoTime_true] <;>
    constructor <;> linarith [hu.1, hu.2]

/-- An end is no time from itself. -/
theorem intoTime_zero (b : Bool) : intoTime b 0 = endTime b := by
  simp [intoTime]

/-- The time from an end has the derivative of a reflection or of the identity. -/
theorem hasDerivAt_intoTime_neg (b : Bool) (u : ℝ) :
    HasDerivAt (intoTime b) (-outward b) u := by
  cases b
  · rw [show intoTime false = id from funext intoTime_false]
    simpa [outward] using hasDerivAt_id u
  · rw [show intoTime true = fun t => 1 - t from funext intoTime_true]
    simpa [outward] using (hasDerivAt_id u).const_sub 1

namespace Reading.IsWeb

variable {γ : Reading N} (hγ : γ.IsWeb)
include hγ

/-- The velocity at an end does not vanish. -/
theorem away_ne_zero (x : Fin N.edges × Bool) : γ.away x ≠ 0 := by
  have h := (hγ.edge_independent x.1 _ (endTime_mem_unit x.2)).ne_zero 0
  cases hb : x.2 <;> simp_all [Reading.away, Reading.vel, outward]

/-- The unit direction does not vanish. -/
theorem endDir_ne_zero (x : Fin N.edges × Bool) : γ.endDir x ≠ 0 :=
  smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 (hγ.away_ne_zero x))) (hγ.away_ne_zero x)

/-- The velocity into the edge is a positive multiple of the unit direction. -/
theorem away_eq_smul (x : Fin N.edges × Bool) : γ.away x = ‖γ.away x‖ • γ.endDir x := by
  rw [Reading.endDir, smul_inv_smul₀ (norm_ne_zero_iff.2 (hγ.away_ne_zero x))]

/-- The velocity of an edge in the time from an end. -/
theorem hasDerivWithinAt_intoTime (x : Fin N.edges × Bool) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun w => γ.edge x.1 (intoTime x.2 w))
      ((-outward x.2) • γ.edgeVel x.1 (intoTime x.2 u)) (Icc 0 1) u :=
  (hγ.edge_hasDeriv x.1 _ (intoTime_mem_Icc x.2 hu)).scomp u
    (hasDerivAt_intoTime_neg x.2 u).hasDerivWithinAt fun _ => intoTime_mem_Icc x.2

end Reading.IsWeb

/-! ### The times -/

/-- **The times of the reading near each end are the projections on the unit tangents.** -/
structure Reading.IsEndTimed (γ : Reading N) : Prop where
  /-- The velocities at the ends are the unit tangents. -/
  away_eq : ∀ x, γ.away x = γ.endDir x
  /-- Near the ends the times are the projections. -/
  coord_eq : ∀ x, ∃ ε > (0 : ℝ), ∀ u ∈ Icc 0 ε,
    endCoord (γ.endDir x) (γ.edge x.1 (intoTime x.2 u) - γ.pos x) = u

/-- A smooth curve which leaves a point in a direction is timed by the projection on it. -/
theorem exists_inverse_coord {f : ℝ → ℝ} {d : ℝ} (hf : ContDiffOn ℝ ∞ f (Icc 0 1)) (h0 : f 0 = 0)
    (hd : HasDerivWithinAt f d (Icc 0 1) 0) (hpos : 0 < d) :
    ∃ (L : ℝ → ℝ) (e : ℝ), 0 < e ∧ ContDiffOn ℝ ∞ L (Ioo (-e) e) ∧
      (∀ t ∈ Ioo (-e) e, 0 < deriv L t ∧ L t < 1 / 4) ∧ L 0 = 0 ∧
      ∀ t ∈ Ico 0 e, L t ∈ Icc (0 : ℝ) 1 ∧ f (L t) = t := by
  obtain ⟨g, hg, hgf⟩ := Clasper.exists_contDiff_eqOn_Icc zero_lt_one hf
  have hmem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hg0 : g 0 = 0 := (hgf hmem).trans h0
  have hgd : deriv g 0 = d :=
    ((uniqueDiffOn_Icc zero_lt_one) 0 hmem).eq_deriv _
      ((hg.differentiable (by simp) 0).hasDerivAt.hasDerivWithinAt.congr
        (fun t ht => (hgf ht).symm) (hgf hmem).symm) hd
  obtain ⟨L, hL, hLs⟩ := exists_leftInverse_contDiffAt hg (hgd.trans_ne hpos.ne')
  rw [hg0] at hLs
  have hL0 : L 0 = 0 := by simpa [hg0] using hL.self_of_nhds
  have hLd : HasDerivAt L (deriv L 0) 0 :=
    (hLs.self_of_nhds.differentiableAt (by simp)).hasDerivAt
  have hLpos : 0 < deriv L 0 := by
    have h1 : HasDerivAt (L ∘ g) (deriv L 0 * d) 0 :=
      HasDerivAt.comp 0 (by rw [hg0]; exact hLd)
        (hgd ▸ (hg.differentiable (by simp) 0).hasDerivAt)
    have h2 : HasDerivAt (L ∘ g) 1 0 := (hasDerivAt_id 0).congr_of_eventuallyEq hL
    by_contra hle
    nlinarith [h1.unique h2, not_lt.1 hle]
  have hright : ∀ᶠ y in 𝓝 (0 : ℝ), g (L y) = y := by
    have hs : HasStrictDerivAt g (deriv g 0) 0 := hg.contDiffAt.hasStrictDerivAt (by simp)
    have hm := (hs.hasStrictFDerivAt_equiv (hgd.trans_ne hpos.ne')).map_nhds_eq_of_equiv
    rw [hg0] at hm
    rw [← hm, eventually_map]
    exact hL.mono fun v hv => congrArg g hv
  have hdpos : ∀ᶠ y in 𝓝 (0 : ℝ), 0 < deriv L y := by
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hLs
    have hon : ContDiffOn ℝ ∞ L (Metric.ball 0 r) := fun t ht =>
      (hball (Metric.mem_ball.1 ht)).contDiffWithinAt
    have hc : ContinuousAt (deriv L) 0 :=
      (hon.continuousOn_deriv_of_isOpen Metric.isOpen_ball (by simp)).continuousAt
        (Metric.ball_mem_nhds _ hr)
    exact hc.eventually (eventually_gt_nhds hLpos)
  have hsmall : ∀ᶠ y in 𝓝 (0 : ℝ), L y < 1 / 4 :=
    hLd.continuousAt.eventually (eventually_lt_nhds (by rw [hL0]; norm_num))
  obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 ((hLs.and hright).and (hdpos.and hsmall))
  have hin : ∀ t ∈ Ioo (-e) e, dist t 0 < e := fun t ht => by
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ht
  refine ⟨L, e, he, fun t ht => (hball (hin t ht)).1.1.contDiffWithinAt,
    fun t ht => (hball (hin t ht)).2, hL0, fun t ht => ?_⟩
  have ht' : t ∈ Ioo (-e) e := ⟨by linarith [ht.1, he], ht.2⟩
  have hmono : StrictMonoOn L (Ioo (-e) e) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun s hs => (hball (hin s hs)).1.1.continuousAt.continuousWithinAt)
      (fun s hs => (hball (hin s (interior_subset hs))).2.1)
  have h0' : 0 ≤ L t := by
    rw [← hL0]
    exact hmono.monotoneOn ⟨by linarith, he⟩ ht' ht.1
  have h1' : L t ∈ Icc (0 : ℝ) 1 :=
    ⟨h0', by linarith [(hball (hin t ht')).2.2]⟩
  exact ⟨h1', (hgf h1').symm.trans (hball (hin t ht')).1.2⟩

/-- **Times measured on the tangents exist.** -/
theorem Reading.IsWeb.exists_endTimed {γ : Reading N} (hγ : γ.IsWeb)
    (hs : ∀ j, ContDiffOn ℝ ∞ (γ.edge j) (Icc 0 1)) :
    ∃ θ : Fin N.edges → ℝ → ℝ, (∀ j, ContDiff ℝ ∞ (θ j)) ∧
      (∀ j, IsEdgeTime (θ j) (deriv (θ j))) ∧
      (γ.retime (fun _ => id) (fun _ _ => 1) θ fun j => deriv (θ j)).IsEndTimed := by
  have key : ∀ x : Fin N.edges × Bool, ∃ (L : ℝ → ℝ) (e : ℝ), 0 < e ∧
      ContDiffOn ℝ ∞ L (Ioo (-e) e) ∧ (∀ t ∈ Ioo (-e) e, 0 < deriv L t ∧ L t < 1 / 4) ∧
      L 0 = 0 ∧ ∀ t ∈ Ico 0 e, L t ∈ Icc (0 : ℝ) 1 ∧
        endCoord (γ.endDir x) (γ.edge x.1 (intoTime x.2 (L t)) - γ.pos x) = t := fun x => by
    have hmem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    refine exists_inverse_coord (f := fun u =>
      endCoord (γ.endDir x) (γ.edge x.1 (intoTime x.2 u) - γ.pos x))
      ((contDiff_endCoord _ _).comp_contDiffOn ((hs x.1).comp
        (by unfold intoTime; fun_prop) fun _ => intoTime_mem_Icc x.2))
      (by simp [intoTime_zero, Reading.pos, endCoord, dot3])
      (hasDerivWithinAt_endCoord (hγ.hasDerivWithinAt_intoTime x hmem) _ _) ?_
    rw [intoTime_zero]
    show 0 < endCoord (γ.endDir x) (γ.away x)
    rw [hγ.away_eq_smul x, endCoord_smul (hγ.endDir_ne_zero x)]
    exact norm_pos_iff.2 (hγ.away_ne_zero x)
  choose L e he hLs hL hL0 hLc using key
  have hjoin : ∀ j, ∃ (h : ℝ → ℝ) (ε : ℝ), 0 < ε ∧ ContDiff ℝ ∞ h ∧ (∀ t, 0 < deriv h t) ∧
      h 0 = 0 ∧ h 1 = 1 ∧ ∀ b, ε < e (j, b) ∧
        ∀ u ∈ Icc 0 ε, h (intoTime b u) = intoTime b (L (j, b) u) := by
    intro j
    set ε := min (1 / 4) (min (e (j, false)) (e (j, true))) / 2 with hεdef
    have hmin : 0 < min (1 / 4) (min (e (j, false)) (e (j, true))) :=
      lt_min (by norm_num) (lt_min (he _) (he _))
    have hε0 : 0 < ε := half_pos hmin
    have hε1 : ε < 1 / 4 := by linarith [min_le_left (1 / 4 : ℝ) (min (e (j, false)) (e (j, true)))]
    have hεe : ∀ b, ε < e (j, b) := fun b => by
      have h2 := min_le_right (1 / 4 : ℝ) (min (e (j, false)) (e (j, true)))
      cases b <;> linarith [min_le_left (e (j, false)) (e (j, true)),
        min_le_right (e (j, false)) (e (j, true))]
    have hm : ∀ t ∈ Ioo (1 - e (j, true)) (1 + e (j, true)),
        1 - t ∈ Ioo (-e (j, true)) (e (j, true)) := fun t ht => by
      constructor <;> linarith [ht.1, ht.2]
    have hgs : ContDiffOn ℝ ∞ (fun t => 1 - L (j, true) (1 - t))
        (Ioo (1 - e (j, true)) (1 + e (j, true))) :=
      contDiffOn_const.sub ((hLs (j, true)).comp (contDiffOn_const.sub contDiffOn_id) hm)
    have hgd : ∀ t ∈ Ioo (1 - e (j, true)) (1 + e (j, true)),
        0 < deriv (fun t => 1 - L (j, true) (1 - t)) t := fun t ht => by
      have h1 := (((hLs (j, true)).contDiffAt (isOpen_Ioo.mem_nhds (hm t ht))).differentiableAt
        (by simp)).hasDerivAt
      have h2 : HasDerivAt (fun t => 1 - L (j, true) (1 - t))
          (-(deriv (L (j, true)) (1 - t) * -1)) t :=
        (h1.comp t ((hasDerivAt_id t).const_sub 1)).const_sub 1
      rw [h2.deriv]
      linarith [(hL (j, true) _ (hm t ht)).1]
    have hv : ∀ b, L (j, b) ε < 1 / 4 := fun b =>
      (hL (j, b) ε ⟨by linarith [he (j, b)], hεe b⟩).2
    obtain ⟨h, hh, hh', hl, hr⟩ := Real.exists_increasing_join (f := L (j, false))
      (g := fun t => 1 - L (j, true) (1 - t)) (a₀ := 0) (a := ε) (b := 1 - ε) (b₀ := 1)
      (hLs (j, false)) (fun t ht => (hL (j, false) t ht).1) hgs hgd
      (by linarith [he (j, false)]) hε0.le (hεe false) (by linarith)
      (by linarith [hεe true]) (by linarith) (by linarith [he (j, true)])
      (by simp only [sub_sub_cancel]; linarith [hv false, hv true])
    refine ⟨h, ε, hε0, hh, hh', by rw [hl 0 ⟨le_rfl, hε0.le⟩, hL0],
      by rw [hr 1 ⟨by linarith, le_rfl⟩]; simp [hL0], fun b => ⟨hεe b, fun u hu => ?_⟩⟩
    cases b
    · simp only [intoTime_false]
      exact hl u hu
    · simp only [intoTime_true]
      rw [hr _ ⟨by linarith [hu.2], by linarith [hu.1]⟩, sub_sub_cancel]
  choose θ ε hε hθs hθp hθ0 hθ1 hθe using hjoin
  have hET : ∀ j, IsEdgeTime (θ j) (deriv (θ j)) := fun j =>
    { map_zero := hθ0 j
      map_one := hθ1 j
      hasDeriv := fun t _ => ((hθs j).differentiable (by simp) t).hasDerivAt.hasDerivWithinAt
      continuous_deriv := ((hθs j).continuous_deriv (by simp)).continuousOn
      deriv_pos := fun t _ => hθp j t }
  refine ⟨θ, hθs, hET, ?_, fun x => ?_⟩
  all_goals set γ' := γ.retime (fun _ => id) (fun _ _ => 1) θ fun j => deriv (θ j) with hγ'
  all_goals
    have haway : ∀ x, γ'.away x = deriv (θ x.1) (endTime x.2) • γ.away x := fun x => by
      show (-outward x.2) • (deriv (θ x.1) (endTime x.2) •
        γ.edgeVel x.1 (θ x.1 (endTime x.2))) = _
      rw [(hET x.1).map_endTime, smul_comm]
      rfl
  all_goals
    have hdir : ∀ x, γ'.endDir x = γ.endDir x := fun x => by
      rw [Reading.endDir, haway, norm_smul, Real.norm_eq_abs, abs_of_pos (hθp _ _), smul_smul,
        mul_inv, mul_right_comm, inv_mul_cancel₀ (hθp _ _).ne', one_mul]
      rfl
  all_goals
    have hpos : ∀ x, γ'.pos x = γ.pos x := fun x => by
      show γ.edge x.1 (θ x.1 (endTime x.2)) = _
      rw [(hET x.1).map_endTime]
      rfl
  all_goals
    have hcoord : ∀ x, ∀ u ∈ Icc 0 (min (ε x.1) 1), endCoord (γ'.endDir x)
        (γ'.edge x.1 (intoTime x.2 u) - γ'.pos x) = u := fun x u hu => by
      rw [hdir, hpos]
      show endCoord _ (γ.edge x.1 (θ x.1 (intoTime x.2 u)) - _) = u
      have hu' : u ≤ ε x.1 := hu.2.trans (min_le_left _ _)
      rw [(hθe x.1 x.2).2 u ⟨hu.1, hu'⟩]
      exact (hLc x u ⟨hu.1, hu'.trans_lt (hθe x.1 x.2).1⟩).2
  · intro x
    have hw := hγ.retime (θ := fun _ => id) (θ' := fun _ _ => 1)
      (fun _ => ⟨fun _ => rfl, hasDerivAt_id, continuous_const, fun _ => one_pos⟩) hET
    have hpos' : 0 < min (ε x.1) 1 := lt_min (hε _) one_pos
    have hsub : Icc 0 (min (ε x.1) 1) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl (min_le_right _ _)
    have h1 := ((hasDerivWithinAt_endCoord (hw.hasDerivWithinAt_intoTime x
      (u := 0) ⟨le_rfl, zero_le_one⟩) (γ'.pos x) (γ'.endDir x)).mono hsub)
    rw [intoTime_zero] at h1
    have h2 : HasDerivWithinAt
        (fun u => endCoord (γ'.endDir x) (γ'.edge x.1 (intoTime x.2 u) - γ'.pos x))
        1 (Icc 0 (min (ε x.1) 1)) 0 :=
      (hasDerivWithinAt_id _ _).congr (fun u hu => hcoord x u hu)
        (hcoord x 0 ⟨le_rfl, hpos'.le⟩)
    have h3 : endCoord (γ'.endDir x) (γ'.away x) = 1 :=
      ((uniqueDiffOn_Icc hpos') 0 ⟨le_rfl, hpos'.le⟩).eq_deriv _ h1 h2
    have h4 := hw.away_eq_smul x
    rw [h4, endCoord_smul (hw.endDir_ne_zero x)] at h3
    rw [h3, one_smul] at h4
    exact h4
  · exact ⟨min (ε x.1) 1, lt_min (hε _) one_pos, hcoord x⟩

/-- Changing the times keeps the framed points. -/
theorem Reading.framedPoints_retime (γ : Reading N) {θ θ' : Fin N.edges → ℝ → ℝ}
    (hθ : ∀ j, IsEdgeTime (θ j) (θ' j)) :
    (γ.retime (fun _ => id) (fun _ _ => 1) θ θ').framedPoints = γ.framedPoints := by
  refine congrArg₂ (· ∪ ·) ?_ ?_
  · simp [Reading.retime]
  refine iUnion_congr fun j => Set.ext fun z => ?_
  have hscale : ∀ t ∈ Icc (0 : ℝ) 1, SameFrame (γ.edgeVel j (θ j t)) (γ.edgeFraming j (θ j t))
      (θ' j t • γ.edgeVel j (θ j t)) (γ.edgeFraming j (θ j t)) := fun t ht =>
    ⟨θ' j t, 1, 0, (hθ j).deriv_pos t ht, one_pos, rfl, by simp⟩
  constructor
  · rintro ⟨t, ht, hp, h⟩
    exact ⟨θ j t, (hθ j).mapsTo ht, hp, (hscale t ht).trans h⟩
  · rintro ⟨u, hu, hp, h⟩
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc zero_le_one (hθ j).continuousOn
      (show u ∈ Icc (θ j 0) (θ j 1) by rwa [(hθ j).map_zero, (hθ j).map_one])
    exact ⟨t, ht, hp, (hscale t ht).symm.trans h⟩

end Skein.SLnCounit

end
