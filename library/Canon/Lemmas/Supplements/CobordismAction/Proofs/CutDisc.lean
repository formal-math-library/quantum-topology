import Canon.Lemmas.Supplements.CobordismAction.CollapseRadial
import Canon.Lemmas.Supplements.CobordismAction.CutRadial
import Canon.Lemmas.Supplements.CobordismAction.FlatCones
import Canon.Lemmas.Supplements.CobordismAction.Proofs.CutFlat

/-!
# The strand cut out of a flat disc

The strata that are cut out of the flat disc with a strand in its middle: the strand itself, at a
constant radial coordinate of the beads, and the disc round it.

## Main results

* `Supplements.cutGraph_flatDisc_two`: the strand.
* `Supplements.exists_radial_cutGraph_flatDisc`: the times near the strand.
* `Supplements.exists_vector_cutGraph_flatDisc`: the times further out.
-/

open Bundle CobordismSingularities HigherBord HigherFusion
open CobordismSingularities.Collar (push push_apply_of_notMem push_zero)

noncomputable section

namespace Supplements

variable {len : Fin 3 → ℕ}

/-- The middle of an interval of heights is as far as possible from the beads. -/
theorem gapOffset_sub_two (n : ℕ) : gapOffset (4 * (n : ℝ) - 2) = -2 := by
  rw [gapOffset, round_eq, show (4 * (n : ℝ) - 2) / 4 + 1 / 2 = n by ring, Int.floor_natCast,
    Int.cast_natCast]
  ring

/-- The picture of the flat disc. -/
theorem coordinateMap_flatDisc (v : GapStrand len) (q : (Fin 3 → ℝ) × (Fin 1 → ℝ)) :
    coordinateMap (flatDisc v).coord q =
      ![4 * ((v.1.1 : ℕ) : ℝ) + q.1 0, 4 * ((v.1.2 : ℕ) : ℝ) + q.1 1, 4 * ((v.2 : ℕ) : ℝ) - 2] := by
  funext i
  fin_cases i <;> rfl

/-- Away from the beads the collapse does not move the points of a strand. -/
theorem regionCollapse_strandPoint {v : GapStrand len} {t : ℝ}
    (h : 1 / 2 ≤ gapOffset (strandPoint v t 2) ^ 2) :
    regionCollapse 1 (strandPoint v t) = strandPoint v t := by
  obtain ⟨h₀, h₁⟩ := gapOffset_strandPoint v t
  have h₃ : coreDisplacement (strandPoint v t) = 0 := by
    rw [coreDisplacement, h₀, h₁, coreWeight_of_le h]
    simp
  rw [regionCollapse, h₃, smul_zero, sub_zero]

/-- The points of the strands under the picture of the flat disc. -/
theorem eq_of_strandCurve_eq {v w : GapStrand len} {t x y : ℝ} (ht : t ∈ Set.Ioo (-2 : ℝ) 2)
    (hx : |x| < 1) (hy : |y| < 1) (h : (strandCurve w t).2 =
      ![4 * ((v.1.1 : ℕ) : ℝ) + x, 4 * ((v.1.2 : ℕ) : ℝ) + y, 4 * ((v.2 : ℕ) : ℝ) - 2]) :
    w = v ∧ t = 0 ∧ x = 0 ∧ y = 0 := by
  change regionCollapse 1 (strandPoint w t) = _ at h
  have h₂ : 4 ≤ gapOffset (strandPoint w t 2) ^ 2 := by
    refine le_trans ?_ (gapOffset_regionCollapse_le zero_le_one le_rfl (strandPoint w t))
    rw [h]
    change 4 ≤ gapOffset (4 * ((v.2 : ℕ) : ℝ) - 2) ^ 2
    rw [gapOffset_sub_two]
    norm_num
  rw [regionCollapse_strandPoint (by linarith)] at h
  have e₀ : 4 * ((w.1.1 : ℕ) : ℝ) = 4 * ((v.1.1 : ℕ) : ℝ) + x := congrFun h 0
  have e₁ : 4 * ((w.1.2 : ℕ) : ℝ) = 4 * ((v.1.2 : ℕ) : ℝ) + y := congrFun h 1
  have e₂ : 4 * ((w.2 : ℕ) : ℝ) - 2 + t = 4 * ((v.2 : ℕ) : ℝ) - 2 := congrFun h 2
  have key {m n : ℕ} {x : ℝ} (hx : |x| < 4) (h : 4 * (m : ℝ) = 4 * (n : ℝ) + x) : m = n := by
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hx
    have h₃ : (m : ℝ) < n + 1 := by linarith
    have h₄ : (n : ℝ) < m + 1 := by linarith
    have h₃ : m < n + 1 := by exact_mod_cast h₃
    have h₄ : n < m + 1 := by exact_mod_cast h₄
    omega
  have f₀ := key (by linarith) e₀
  have f₁ := key (by linarith) e₁
  have f₂ := key (x := -t) (by rw [abs_neg, abs_lt]; constructor <;> linarith [ht.1, ht.2])
    (by linarith : 4 * ((w.2 : ℕ) : ℝ) = 4 * ((v.2 : ℕ) : ℝ) + -t)
  rw [f₀] at e₀
  rw [f₁] at e₁
  rw [f₂] at e₂
  exact ⟨Prod.ext (Prod.ext (Fin.ext f₀) (Fin.ext f₁)) (Fin.ext f₂), by linarith, by linarith,
    by linarith⟩

/-- Between two beads the collapse does not move the middle of a strand. -/
theorem strandCurve_zero (v : GapStrand len) : strandCurve v 0 =
    (Pi.single 0 (cutPosition (strandPoint v 0) 0),
      ![4 * ((v.1.1 : ℕ) : ℝ), 4 * ((v.1.2 : ℕ) : ℝ), 4 * ((v.2 : ℕ) : ℝ) - 2]) := by
  have h₂ : gapOffset (strandPoint v 0 2) = -2 := by
    rw [← gapOffset_sub_two (v.2 : ℕ)]
    exact congrArg gapOffset (add_zero _)
  have h : strandPoint v 0 =
      ![4 * ((v.1.1 : ℕ) : ℝ), 4 * ((v.1.2 : ℕ) : ℝ), 4 * ((v.2 : ℕ) : ℝ) - 2] := by
    rw [strandPoint, add_zero]
  refine Prod.ext (funext fun i => ?_) ((regionCollapse_strandPoint (by
    rw [h₂]
    norm_num)).trans h)
  have h₆ : cutPosition (strandPoint v 0) 6 = 0 := by
    have : heightWeight (gapVector (strandPoint v 0) 2 ^ 2) = 0 := heightWeight_eq_zero (by
      change _ ≤ gapOffset (strandPoint v 0 2) ^ 2
      rw [h₂]
      norm_num)
    simp [cutPosition, offsetPosition, this]
  fin_cases i
  exacts [rfl, rfl, rfl, rfl, rfl, rfl, h₆]

/-- The vector of the middle of a strand is that of the height. -/
theorem deriv_strandCurve_zero (v : GapStrand len) :
    deriv (strandCurve v) 0 = (0, Pi.single 2 1) :=
  deriv_strandCurve_of_lt (by
    rw [strandCurve_zero]
    change _ < gapOffset (4 * ((v.2 : ℕ) : ℝ) - 2) ^ 2
    rw [gapOffset_sub_two]
    norm_num)

/-- The framing of the middle of a strand is the height. -/
theorem strandRegionFrame_strandCurve_zero (v : GapStrand len) (c : ℝ) :
    strandRegionFrame (strandCurve v 0).1 (strandCurve v 0).2 (0, Pi.single 2 c) = !₂[c] := by
  have hb : beadWeight (strandCurve v 0).2 = 0 := by
    rw [strandCurve_zero, beadWeight]
    change Real.smoothTransition (17 - 32 * gapOffset (4 * ((v.2 : ℕ) : ℝ) - 2) ^ 2) = 0
    rw [gapOffset_sub_two]
    exact Real.smoothTransition.zero_of_nonpos (by norm_num)
  ext d
  fin_cases d
  simp [strandRegionFrame, cutFrame, hb]

/-- The middle of a strand is far from the beads. -/
theorem one_le_strandCurve_zero (v : GapStrand len) : 1 ≤ (strandCurve v 0).1 0 := by
  by_contra! h
  obtain ⟨σ, r, x, hσ, hr, hx, h₀⟩ := exists_eq_of_strandCurve_lt v (by norm_num) h
  have he : Real.exp r < 3 := (Real.exp_lt_exp.2 hr).trans (by linarith [Real.exp_one_lt_d9])
  have hep := Real.exp_pos r
  obtain ⟨h₁, h₂⟩ := abs_le.1 ((sq_le_one_iff_abs_le_one x).1
    (by nlinarith [sq_nonneg (lowerRise r)]))
  rcases hσ with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> nlinarith

/-- The derivative of the positions of a flat disc or ball. -/
theorem fderiv_radialPlace (k : Fin 3) (q : (Fin 3 → ℝ) × (Fin 1 → ℝ)) (v : Fin 3 → ℝ) :
    fderiv ℝ (radialPlace k) q (v, 0) = fun i => if i ≤ k then v i else 0 := by
  have h : HasFDerivAt (radialPlace k) (ContinuousLinearMap.pi fun i => if i ≤ k then
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 1 → ℝ))
        else 0) q := by
    refine hasFDerivAt_pi.2 fun i => ?_
    by_cases hi : i ≤ k
    · simp only [radialPlace, if_pos hi]
      exact hasFDerivAt_coordinate q i
    · simp only [radialPlace, if_neg hi]
      exact hasFDerivAt_const _ q
  rw [h.fderiv]
  funext i
  by_cases hi : i ≤ k <;> simp [hi]

/-- A single coordinate in front. -/
theorem shiftInf_zero_eq (c : ℝ) : shiftInf c 0 = extendZero 7 (Pi.single 0 c) := by
  funext p
  cases p with
  | zero => simp [shiftInf, extendZero]
  | succ p =>
    rw [extendZero]
    split_ifs with h
    · have h' : (⟨p + 1, h⟩ : Fin 7) ≠ 0 := Fin.ne_of_val_ne p.succ_ne_zero
      exact (Pi.single_eq_of_ne (M := fun _ : Fin 7 => ℝ) h' c).symm
    · rfl

/-- The points of the flat disc over its middle, with the vectors of the height, at the position of
the strand. -/
theorem flatDisc_middle (v : GapStrand len) {q : SpacePoint 0} (h₀ : q.1 0 = 0) (h₁ : q.1 1 = 0)
    (c : ℝ) : (((push (cutModel len).place (extendZero 3 ((flatDisc v).place (q.1, q.2.1))) +
        extendZero 7 (strandCurve v 0).1, flatTime (flatDisc v).time q),
      (push (cutModel len).place (extendZero 3 (fderiv ℝ (flatDisc v).place (q.1, q.2.1)
        (Pi.single 2 c, 0))) + extendZero 7 0, fderiv ℝ (flatDisc v).time (q.1, q.2.1)
          (Pi.single 2 c, 0))) : TotalInf 3 0 × ((ℕ → ℝ) × (Fin 3 → ℝ))) =
      ((shiftInf (cutPosition (strandPoint v 0) 0) 0, (![1 / 2, 1 / 2, q.1 2], q.2)),
        (shiftInf 0 0, Pi.single 2 c)) := by
  have h₂ (r) : extendZero r 0 = 0 := funext fun p => by simp [extendZero]
  have h₃ : push (cutModel len).place (extendZero 3 0) = 0 := by
    rw [h₂, push_zero (cutModel len).place_injective]
  have f₁ : (flatDisc v).place (q.1, q.2.1) = 0 := funext fun i => by
    fin_cases i
    exacts [h₀, h₁, rfl]
  have f₂ : fderiv ℝ (flatDisc v).place (q.1, q.2.1) (Pi.single 2 c, 0) = 0 := by
    refine (fderiv_radialPlace 1 _ _).trans (funext fun i => ?_)
    fin_cases i <;> simp
  have f₃ : (flatDisc v).time (q.1, q.2.1) = ![1 / 2, 1 / 2, q.1 2] := by
    refine (radialTime_one _).trans ?_
    rw [h₀, h₁]
    norm_num
  have f₄ : fderiv ℝ (flatDisc v).time (q.1, q.2.1) (Pi.single 2 c, 0) = Pi.single 2 c := by
    funext d
    fin_cases d
    · have h := hasFDerivAt_pi'.1 ((contDiff_radialTime 1).differentiable (by simp)
        (q.1, q.2.1)).hasFDerivAt 0
      simp only [radialTime_of_lt (show (0 : Fin 3) < 1 by decide)] at h
      exact DFunLike.congr_fun (h.unique (hasFDerivAt_const _ _)) _
    · refine (fderiv_radialTime_self 1 _ _).trans ?_
      rw [show Finset.Iic (1 : Fin 3) = {0, 1} by decide, Finset.sum_pair (by decide), h₀, h₁]
      simp
    · exact fderiv_radialTime_of_gt (by decide) _ _
  rw [f₁, f₂, f₄, h₃, h₂, zero_add, add_zero, flatTime, f₃, strandCurve_zero, shiftInf_zero_eq]
  exact Prod.ext rfl (Prod.ext (funext fun p => by cases p <;> rfl) rfl)

/-- **The strand that is cut out of the flat disc**: a vertex at a constant radial coordinate. -/
theorem cutGraph_flatDisc_two (v : GapStrand len)
    (hT : (cutModel len).follow (flatDisc v).toTuple = (flatDisc v).toTuple) (β : Fin 1) :
    (cutModel len).cutGraph (flatDisc v).toTuple 2 β =
      GraphInf.shift (cutPosition (strandPoint v 0) 0) ''
        vertexGraph (c := 2) (by norm_num) (coneIntervals 3 1) v := by
  have hc (v : GapStrand len) (c : ℝ) : c • deriv (strandCurve v) 0 = (0, Pi.single 2 c) := by
    rw [deriv_strandCurve_zero, Prod.smul_mk, smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one]
  ext z
  rw [FlatTuple.mem_cutGraph_iff _ hT]
  constructor
  · rintro ⟨q, hq, y, hy, hqy, h₁, h₂⟩
    obtain ⟨w, t, c, ht, -, e₁, e₂, e₃⟩ := mem_cutGraphs_two_iff.1 hy
    have e : (strandCurve w t).2 = y.1.1.2.1 := congrArg Prod.snd e₁
    obtain ⟨⟨hU₀, hU₁⟩, hqy⟩ := hqy.resolve_right fun h => h.2 (e ▸ strandCurve_mem_cutCore w t)
    rw [coordinateMap_flatDisc, ← e] at hqy
    have e₄ : (flatDisc v).coord 0 (q.1 0, q.2.1) - 4 * ((v.1.1 : ℕ) : ℝ) = q.1 0 :=
      add_sub_cancel_left _ _
    have e₅ : (flatDisc v).coord 1 (q.1 1, q.2.1) - 4 * ((v.1.2 : ℕ) : ℝ) = q.1 1 :=
      add_sub_cancel_left _ _
    obtain ⟨rfl, rfl, h₀, h₁'⟩ := eq_of_strandCurve_eq ht (e₄ ▸ hU₀) (e₅ ▸ hU₁) hqy.symm
    rw [hc] at e₂ e₃
    rw [strandRegionFrame_strandCurve_zero] at e₃
    have hm := flatDisc_middle w h₀ h₁' c
    have hbox : flatTime (flatDisc w).time q = (![1 / 2, 1 / 2, q.1 2], q.2) :=
      congrArg (fun x => x.1.2) hm
    rw [← congrArg Prod.fst e₁, ← e₂, hm] at h₁
    refine ⟨(((0, (![1 / 2, 1 / 2, q.1 2], q.2)), (0, Pi.single 2 c)),
      ⟨WithTopology.toTopology ⊥ w, !₂[c]⟩), ⟨rfl, hbox ▸ hq.2, fun d hd => ?_, rfl,
        fun d hd => ?_, ?_⟩, Prod.ext h₁.symm (e₃.trans h₂.symm)⟩
    · fin_cases d
      exacts [rfl, rfl, absurd hd (by decide)]
    · have hd' : d ≠ 2 := by
        rintro rfl
        exact absurd hd (by decide)
      exact Pi.single_eq_of_ne (M := fun _ : Fin 3 => ℝ) hd' c
    · refine congrArg (TotalSpace.mk _) ?_
      ext i
      obtain rfl := Subsingleton.elim i 0
      exact (Pi.single_eq_same (M := fun _ : Fin 3 => ℝ) 2 c).symm
  · rintro ⟨z, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, rfl⟩
    obtain ⟨⟨⟨x, t, s⟩, w, τ⟩, a⟩ := z
    obtain rfl : x = 0 := h₁
    obtain rfl : w = 0 := h₄
    change a = ⟨_, vertexFrame _ τ⟩ at h₆
    subst h₆
    have ht : ![1 / 2, 1 / 2, t 2] = t := by
      funext d
      fin_cases d
      exacts [(h₃ 0 (by decide)).symm, (h₃ 1 (by decide)).symm, rfl]
    have hτ : Pi.single 2 (τ 2) = τ := by
      funext d
      fin_cases d
      exacts [(h₅ 0 (by decide)).symm, (h₅ 1 (by decide)).symm, Pi.single_eq_same _ _]
    have hm := flatDisc_middle v (q := (![0, 0, t 2], s)) rfl rfl (τ 2)
    have hbox : flatTime (flatDisc v).time (![0, 0, t 2], s) = (![1 / 2, 1 / 2, t 2], s) :=
      congrArg (fun x => x.1.2) hm
    rw [ht] at hbox
    refine ⟨(![0, 0, t 2], s), ⟨Set.mem_univ _, hbox ▸ h₂⟩,
      (((extendZero 7 (strandCurve v 0).1, ((strandCurve v 0).2, s)),
        (extendZero 7 0, Pi.single 2 (τ 2))), ⟨WithTopology.toTopology ⊥ v, !₂[τ 2]⟩),
      mem_cutGraphs_two_iff.2 ⟨v, 0, τ 2, by norm_num,
        zero_le_one.trans (one_le_strandCurve_zero v), rfl, ?_, ?_⟩, Or.inl ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hc]
    · rw [hc, strandRegionFrame_strandCurve_zero]
      rfl
    · change |4 * ((v.1.1 : ℕ) : ℝ) + 0 - 4 * ((v.1.1 : ℕ) : ℝ)| < 1 ∧
        |4 * ((v.1.2 : ℕ) : ℝ) + 0 - 4 * ((v.1.2 : ℕ) : ℝ)| < 1
      simp
    · rw [coordinateMap_flatDisc, strandCurve_zero]
      simp
    · refine Eq.trans ?_ hm.symm
      exact Prod.ext (Prod.ext rfl (Prod.ext ht.symm rfl)) (Prod.ext rfl hτ.symm)
    · refine congrArg (TotalSpace.mk _) ?_
      ext i
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
      rfl

/-- The cut disc has no walls. -/
theorem cutGraph_flatDisc_one (v : GapStrand len) (β : Fin 1) :
    (cutModel len).cutGraph (flatDisc v).toTuple 1 β = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, _, _, hU, _⟩ => hU

/-- The cut disc has no beads. -/
theorem cutGraph_flatDisc_three (v : GapStrand len)
    (hT : (cutModel len).follow (flatDisc v).toTuple = (flatDisc v).toTuple) (β : Fin 1) :
    (cutModel len).cutGraph (flatDisc v).toTuple 3 β = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨q, -, y, hy, hqy, -⟩ := (FlatTuple.mem_cutGraph_iff _ hT).1 hz
  obtain ⟨e, he, -⟩ := mem_cutGraphs_three_iff.1 hy
  have he : beadPoint e = y.1.1.2.1 := congrArg Prod.snd he
  rw [← he] at hqy
  obtain ⟨-, h⟩ := hqy.resolve_right fun h => h.2 (beadPoint_mem_cutCore e)
  have h₂ : gapOffset (4 * ((v.2 : ℕ) : ℝ) - 2) = gapVector (beadPoint e) 2 :=
    congrArg gapOffset (congrFun ((coordinateMap_flatDisc v _).symm.trans h) 2)
  rw [gapOffset_sub_two, gapVector_beadPoint] at h₂
  norm_num at h₂

/-- The times of the cut disc. -/
theorem time_of_mem_cutGraph_flatDisc {v : GapStrand len}
    (hT : (cutModel len).follow (flatDisc v).toTuple = (flatDisc v).toTuple) {j : Fin 4} {β : Fin 1}
    {z : (gapDatum len).toShape.Graph j 0}
    (hz : z ∈ (cutModel len).cutGraph (flatDisc v).toTuple j β) :
    z.1.1.2.1 0 = 1 / 2 ∧ 1 / 2 ≤ z.1.1.2.1 1 := by
  obtain ⟨q, -, y, -, -, h, -⟩ := (FlatTuple.mem_cutGraph_iff _ hT).1 hz
  have h : z.1.1.2.1 = ![1 / 2, 1 / 2 + (q.1 0 ^ 2 + q.1 1 ^ 2) / 32, q.1 2] :=
    (congrArg (fun x => x.1.2.1) h).trans (radialTime_one _)
  rw [h]
  exact ⟨rfl, le_add_of_nonneg_right (by positivity)⟩

/-- The points of the regular part of the cut disc, with the vectors at them. -/
theorem exists_of_mem_cutGraph_flatDisc {v : GapStrand len}
    (hT : (cutModel len).follow (flatDisc v).toTuple = (flatDisc v).toTuple) {β : Fin 1}
    {z : (gapDatum len).toShape.Graph 0 0}
    (hz : z ∈ (cutModel len).cutGraph (flatDisc v).toTuple 0 β) : ∃ u p : Fin 3 → ℝ,
      0 ≤ cutPosition p 1 ∧ z.1.1.2.1 1 = 1 / 2 + (u 0 ^ 2 + u 1 ^ 2) / 32 ∧
      ((|u 0| < 1 ∧ |u 1| < 1) ∧ regionCollapse 1 p = ![4 * ((v.1.1 : ℕ) : ℝ) + u 0,
        4 * ((v.1.2 : ℕ) : ℝ) + u 1, 4 * ((v.2 : ℕ) : ℝ) - 2] ∨
          ¬(|u 0| < 1 ∧ |u 1| < 1) ∧ p ∉ cutCore) ∧
      ∀ ξ, ∃ z' ∈ (cutModel len).cutGraph (flatDisc v).toTuple 0 β, z'.1.1 = z.1.1 ∧
        z'.1.2.1 1 = fderiv ℝ cutPosition p ξ 1 ∧ z'.1.2.2 1 = (u 0 *
          fderiv ℝ (regionCollapse 1) p ξ 0 + u 1 * fderiv ℝ (regionCollapse 1) p ξ 1) / 16 ∧
        z'.1.2.2 2 = fderiv ℝ (regionCollapse 1) p ξ 2 := by
  obtain ⟨q, hq, y, hy, hqy, h₁, -⟩ := (FlatTuple.mem_cutGraph_iff _ hT).1 hz
  obtain ⟨p, -, hp₀, hp₁, hp, -⟩ := mem_cutGraphs_zero_iff.1 hy
  have hp₂ : regionCollapse 1 p = y.1.1.2.1 := congrArg Prod.snd hp
  have hs (x y : ℕ → ℝ) : (push (cutModel len).place x + y) 1 = y 1 := by
    rw [Pi.add_apply, push_apply_of_notMem, zero_add]
    rintro ⟨p, hp⟩
    change 8 * p + 10 = 1 at hp
    omega
  refine ⟨q.1, p, hp₁, ?_, ?_, fun ξ => ?_⟩
  · exact (congrArg (fun x => x.1.2.1 1) h₁).trans (congrFun (radialTime_one _) 1)
  · have e₀ : (flatDisc v).coord 0 (q.1 0, q.2.1) - 4 * ((v.1.1 : ℕ) : ℝ) = q.1 0 :=
      add_sub_cancel_left _ _
    have e₁ : (flatDisc v).coord 1 (q.1 1, q.2.1) - 4 * ((v.1.2 : ℕ) : ℝ) = q.1 1 :=
      add_sub_cancel_left _ _
    have hU : q ∈ (flatDisc v).tube ↔ |q.1 0| < 1 ∧ |q.1 1| < 1 := by
      rw [← e₀, ← e₁]
      rfl
    rw [← hU, ← coordinateMap_flatDisc v (q.1, q.2.1), hp₂, eq_comm]
    refine hqy.imp_right fun h => ⟨h.1, fun h' => h.2 ?_⟩
    rw [← hp₂]
    exact (regionCollapse_mem_cutCore_iff zero_le_one le_rfl).2 h'
  · refine ⟨((((push (cutModel len).place (extendZero 3 ((flatDisc v).place (q.1, q.2.1))) +
        y.1.1.1, flatTime (flatDisc v).time q),
      (push (cutModel len).place (extendZero 3 (fderiv ℝ (flatDisc v).place (q.1, q.2.1)
        (fderiv ℝ (regionCollapse 1) p ξ, 0))) + extendZero 7 (fderiv ℝ cutPosition p ξ),
          fderiv ℝ (flatDisc v).time (q.1, q.2.1) (fderiv ℝ (regionCollapse 1) p ξ, 0))),
      ⟨WithTopology.toTopology ⊥ PUnit.unit, cutFrame (cutPosition p) (regionCollapse 1 p)
        (fderiv ℝ cutPosition p ξ, fderiv ℝ (regionCollapse 1) p ξ)⟩) :
          (gapDatum len).toShape.Graph 0 0), (FlatTuple.mem_cutGraph_iff _ hT).2 ⟨q, hq,
      ((y.1.1, (extendZero 7 (fderiv ℝ cutPosition p ξ), fderiv ℝ (regionCollapse 1) p ξ)), _),
      mem_cutGraphs_zero_iff.2 ⟨p, ξ, hp₀, hp₁, hp, rfl, rfl⟩, hqy, rfl, rfl⟩,
      (congrArg Prod.fst h₁).symm, hs _ _, ?_, fderiv_radialTime_of_gt (by decide) _ _⟩
    refine (fderiv_radialTime_self 1 _ _).trans ?_
    rw [show Finset.Iic (1 : Fin 3) = {0, 1} by decide, Finset.sum_pair (by decide)]

/-- The points which the collapse moves to the flat disc near the strand. -/
theorem offset_of_regionCollapse_eq {v : GapStrand len} {u p : Fin 3 → ℝ}
    (hu : |u 0| < 1 ∧ |u 1| < 1) (h : regionCollapse 1 p = ![4 * ((v.1.1 : ℕ) : ℝ) + u 0,
      4 * ((v.1.2 : ℕ) : ℝ) + u 1, 4 * ((v.2 : ℕ) : ℝ) - 2]) :
    9 / 16 < gapOffset (p 2) ^ 2 ∧
      u 0 = (1 - coreWeight (gapOffset (p 0) ^ 2 + gapOffset (p 1) ^ 2)) * gapOffset (p 0) ∧
      u 1 = (1 - coreWeight (gapOffset (p 0) ^ 2 + gapOffset (p 1) ^ 2)) * gapOffset (p 1) := by
  have hg := gapVector_regionCollapse zero_le_one le_rfl p
  rw [one_mul, h] at hg
  have key (n : ℕ) {x : ℝ} (hx : |x| < 1) : gapOffset (4 * (n : ℝ) + x) = x := by
    have h := gapOffset_sub (x := 4 * (n : ℝ)) (d := -x) (by
      rw [gapOffset_four_mul, zero_sub, neg_neg]
      linarith)
    rwa [gapOffset_four_mul, zero_sub, neg_neg, sub_neg_eq_add] at h
  refine ⟨lt_of_lt_of_le ?_ (gapOffset_regionCollapse_le zero_le_one le_rfl p),
    (key _ hu.1).symm.trans (congrFun hg 0), (key _ hu.2).symm.trans (congrFun hg 1)⟩
  rw [h]
  change 9 / 16 < gapOffset (4 * ((v.2 : ℕ) : ℝ) - 2) ^ 2
  rw [gapOffset_sub_two]
  norm_num

/-- The collapse of the sum of a radial vector and one of the height. -/
theorem exists_fderiv_regionCollapse_add {p : Fin 3 → ℝ} (h : 9 / 16 < gapOffset (p 2) ^ 2) :
    ∃ b, 1 - coreWeight (gapOffset (p 0) ^ 2 + gapOffset (p 1) ^ 2) ≤ b ∧ ∀ a c : ℝ,
      fderiv ℝ (regionCollapse 1) p (a • ![gapOffset (p 0), gapOffset (p 1), 0] +
        c • Pi.single 2 1) = ![a * b * gapOffset (p 0), a * b * gapOffset (p 1), c] := by
  obtain ⟨b, hb, hβ⟩ := exists_fderiv_regionCollapse_radial h
  refine ⟨b, hb, fun a c => ?_⟩
  rw [map_add, map_smul, map_smul, fderiv_regionCollapse_height h, hβ]
  funext i
  fin_cases i <;> simp [mul_assoc]

/-- Near the strand the time of the cut disc does not decrease along a vector that increases the
radial coordinate. -/
theorem exists_radial_cutGraph_flatDisc (v : GapStrand len)
    (hT : (cutModel len).follow (flatDisc v).toTuple = (flatDisc v).toTuple) : ∃ δ > 0, ∀ β,
      ∀ z ∈ (cutModel len).cutGraph (flatDisc v).toTuple 0 β, z.1.1.2.1 1 < 1 / 2 + δ →
        ∃ τ : ℝ, 0 ≤ τ ∧ ∀ (r : ℝ) (w : Fin 3 → ℝ),
          ∃ z' ∈ (cutModel len).cutGraph (flatDisc v).toTuple 0 β, z'.1.1 = z.1.1 ∧
            z'.1.2.1 1 = r ∧ z'.1.2.2 1 = τ * r ∧ z'.1.2.2 2 = w 2 := by
  refine ⟨1 / 128, by norm_num, fun β z hz hlt => ?_⟩
  obtain ⟨u, p, hp, h₃, h, hv⟩ := exists_of_mem_cutGraph_flatDisc hT hz
  have hu : u 0 ^ 2 + u 1 ^ 2 < 1 / 4 := by linarith
  have hu' : |u 0| < 1 ∧ |u 1| < 1 :=
    ⟨(sq_lt_one_iff_abs_lt_one _).1 (by linarith [sq_nonneg (u 1)]),
      (sq_lt_one_iff_abs_lt_one _).1 (by linarith [sq_nonneg (u 0)])⟩
  obtain ⟨-, h⟩ := h.resolve_right fun h => h.1 hu'
  obtain ⟨h₂, h₀, h₁⟩ := offset_of_regionCollapse_eq hu' h
  have hg : gapOffset (p 0) ^ 2 + gapOffset (p 1) ^ 2 < 1 / 2 := by
    by_contra! hg
    rw [coreWeight_of_le hg, sub_zero, one_mul] at h₀ h₁
    rw [h₀, h₁] at hu
    linarith
  obtain ⟨b, hb, hβ⟩ := exists_fderiv_regionCollapse_add h₂
  have hα := fderiv_cutPosition_radial hp (by linarith) h₂
  have hw := (coreWeight_mem (gapOffset (p 0) ^ 2 + gapOffset (p 1) ^ 2)).2
  set g : Fin 3 → ℝ := ![gapOffset (p 0), gapOffset (p 1), 0]
  set α := fderiv ℝ cutPosition p g 1
  set c := 1 - coreWeight (gapOffset (p 0) ^ 2 + gapOffset (p 1) ^ 2)
  refine ⟨c * b * (gapOffset (p 0) ^ 2 + gapOffset (p 1) ^ 2) / (16 * α), ?_, fun r w => ?_⟩
  · have hc : 0 ≤ c := sub_nonneg.2 hw
    have := hc.trans hb
    positivity
  · obtain ⟨z', hz', k₁, k₂, k₃, k₄⟩ := hv ((r / α) • g + w 2 • Pi.single 2 1)
    refine ⟨z', hz', k₁, k₂.trans ?_, k₃.trans ?_, k₄.trans ?_⟩
    · rw [map_add, map_smul, map_smul, fderiv_cutPosition_height h₂, smul_zero, add_zero]
      exact div_mul_cancel₀ r hα.ne'
    · rw [hβ, h₀, h₁]
      change (c * gapOffset (p 0) * (r / α * b * gapOffset (p 0)) +
        c * gapOffset (p 1) * (r / α * b * gapOffset (p 1))) / 16 = _
      field_simp
    · rw [hβ]
      rfl

/-- Outside of the strand the last two times of the cut disc are independent. -/
theorem exists_vector_cutGraph_flatDisc {v : GapStrand len}
    (hT : (cutModel len).follow (flatDisc v).toTuple = (flatDisc v).toTuple) {β : Fin 1}
    {z : (gapDatum len).toShape.Graph 0 0}
    (hz : z ∈ (cutModel len).cutGraph (flatDisc v).toTuple 0 β) (h : 1 / 2 < z.1.1.2.1 1)
    (w : Fin 3 → ℝ) : ∃ z' ∈ (cutModel len).cutGraph (flatDisc v).toTuple 0 β, z'.1.1 = z.1.1 ∧
      z'.1.2.2 1 = w 1 ∧ z'.1.2.2 2 = w 2 := by
  obtain ⟨u, p, -, e, hp, hv⟩ := exists_of_mem_cutGraph_flatDisc hT hz
  have hu : 0 < u 0 ^ 2 + u 1 ^ 2 := by linarith
  obtain ⟨ξ, h₁, h₂⟩ : ∃ ξ, u 0 * fderiv ℝ (regionCollapse 1) p ξ 0 +
      u 1 * fderiv ℝ (regionCollapse 1) p ξ 1 = 16 * w 1 ∧
        fderiv ℝ (regionCollapse 1) p ξ 2 = w 2 := by
    rcases hp with ⟨hu', hp⟩ | ⟨-, hp⟩
    · obtain ⟨h₂, h₀, h₁⟩ := offset_of_regionCollapse_eq hu' hp
      obtain ⟨b, hb, hβ⟩ := exists_fderiv_regionCollapse_add h₂
      have hw := (coreWeight_mem (gapOffset (p 0) ^ 2 + gapOffset (p 1) ^ 2)).2
      set c := 1 - coreWeight (gapOffset (p 0) ^ 2 + gapOffset (p 1) ^ 2)
      rw [h₀, h₁, mul_pow, mul_pow, ← mul_add] at hu
      have hc : 0 < c := (sub_nonneg.2 hw).lt_of_ne' fun h => by
        rw [show c = 0 from h] at hu
        norm_num at hu
      have hg : gapOffset (p 0) ^ 2 + gapOffset (p 1) ^ 2 ≠ 0 := right_ne_zero_of_mul hu.ne'
      have hb' : b ≠ 0 := (hc.trans_le hb).ne'
      set a := 16 * w 1 / (c * b * (gapOffset (p 0) ^ 2 + gapOffset (p 1) ^ 2)) with ha
      refine ⟨a • ![gapOffset (p 0), gapOffset (p 1), 0] + w 2 • Pi.single 2 1, ?_, ?_⟩
      · rw [hβ, h₀, h₁]
        change c * gapOffset (p 0) * (a * b * gapOffset (p 0)) +
          c * gapOffset (p 1) * (a * b * gapOffset (p 1)) = _
        rw [ha]
        field_simp
      · rw [hβ]
        rfl
    · have hd : fderiv ℝ (regionCollapse 1) p = ContinuousLinearMap.id ℝ _ := by
        refine HasFDerivAt.fderiv ((hasFDerivAt_id p).congr_of_eventuallyEq ?_)
        filter_upwards [isClosed_cutCore.isOpen_compl.mem_nhds hp] with q hq
        have hq : 3 / 4 < gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2 := not_le.1 hq
        exact regionCollapse_of_le (by linarith) 1
      set a := 16 * w 1 / (u 0 ^ 2 + u 1 ^ 2) with ha
      refine ⟨![a * u 0, a * u 1, w 2], ?_, ?_⟩
      · rw [hd]
        change u 0 * (a * u 0) + u 1 * (a * u 1) = _
        rw [ha]
        field_simp
      · rw [hd]
        rfl
  obtain ⟨z', hz', k₁, -, k₂, k₃⟩ := hv ξ
  exact ⟨z', hz', k₁, k₂.trans (by rw [h₁, mul_div_cancel_left₀ _ (by norm_num)]), k₃.trans h₂⟩

end Supplements

end
