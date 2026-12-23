/-
The linking numbers of the discs about a framing change.
-/
import Canon.Lemmas.SkeinCount.CurveFamily
import Canon.Lemmas.SkeinCount.SmoothFamily
import Canon.Lemmas.SkeinCount.Tangency.Piece
import Canon.Lemmas.SkeinCount.Walls.FramingChange.Linking

/-!
# The linking numbers about a framing change

The boundary of the disc with the parameter zero is tangent to the field of the flat brane.  There
the linking number of the discs jumps by one
(`Supplements.SkeinCount.exists_eventually_chainNumber_disc`).
-/

noncomputable section

namespace Supplements.SkeinCount

open Set Filter Topology SkeinsOnBranes SkeinsOnBranes.Tangency
open Canon.Models.CayleyDisc
open scoped Manifold ContDiff

/-- The discs with different parameters are different. -/
theorem eq_of_isomorphic_disc {s t : ℝ} (h : (disc s).Isomorphic (disc t)) : s = t := by
  obtain ⟨e, -, he, -⟩ := h
  let p : Surface := ⟨Complex.I, by simp⟩
  have h1 : formula t (val (e p)) = formula s (val p) := he p
  have h0 : height (val p) = 0 := by simp [height, p, val]
  rw [eq_of_disc h1, formula_boundary _ h0, formula_boundary _ h0] at h1
  have h2 : t = s ∨ (1 - 1048576 : ℝ) = 0 := by
    simpa [Flat.real_apply, realCurve, p, val, scaleN] using congrArg Complex.re (congrFun h1 1)
  exact (h2.resolve_right (by norm_num)).symm

/-- The discs as a scheme, with one disc at each time. -/
def discScheme : WeightedScheme Flat.brane.toBraneFamily where
  Param := ℝ
  time _ := 0
  continuous_time := continuous_const
  almostComplex _ := Flat.complexStructure
  isAlmostComplex _ := Flat.isAlmostComplexStructure
  isTamed _ := Flat.isTamed
  isCompatible _ := ⟨Flat.isTamed, Flat.startsAlongRays⟩
  Point := ℝ
  curve := disc
  curve_injective _ _ := eq_of_isomorphic_disc
  hasCurveTopology := hasCurveTopology_withMap (disc 0) _
    (continuous_tangentMap_comp (Φ := fun q => formula q.1 q.2) contDiff_formula Disc.contMDiff_val)
  moduli t := {t}
  isMapTo _ c _ := ⟨fun _ hp => ⟨_, (mapsTo_boundary c hp).symm⟩, fun _ h =>
    absurd h (Finset.notMem_empty _)⟩
  isHolomorphicAlongBoundary _ c _ p hp := by
    rw [show (disc c).partialDeriv p 0 = _ from (mfderiv_boundary c hp).2,
      show (disc c).partialDeriv p 1 = _ from (mfderiv_boundary c hp).1]
    exact smul_comm (Disc.stretch p) Complex.I _
  weight _ _ := 1

/-- The framing change of the disc with the parameter zero. -/
def framingChangeData :
    FramingChangeData discScheme (fun t : ℝ => (t - 1 / 2 : ℝ)) (1 / 2) (0 : ℝ) where
  sgn := 1
  idx := 1
  times := univ
  weight := 1
  param t := t - 1 / 2
  dom _ := region
  coord t := chart (t - 1 / 2)
  region := {q | q.2 ∈ region}
  near := univ
  curveAt t := (t - 1 / 2 : ℝ)
  point := point
  sgn_eq := .inl rfl
  cast_idx := Int.cast_one
  isEmbedded := isEmbedded_disc 0
  point_mem_boundary := point_mem_boundary
  isTransverseOff := (isTransverseOff_disc (abs_zero.trans_lt small_pos)).1
  dependent := ⟨realCurve 0 (val point).re (val point).im,
    (mapsTo_boundary 0 point_mem_boundary).symm, not_linearIndependent_point _⟩
  times_mem := univ_mem
  mem_times := mem_univ _
  continuousOn_param := (continuous_id.sub continuous_const).continuousOn
  param_zero := sub_self _
  param_mono := .inl fun _ _ _ _ h => sub_lt_sub_right h _
  point_mem := by
    show tube (formula 0 (val point)) < 1
    rw [mapsTo_boundary 0 point_mem_boundary]
    simp [tube, realCurve, Flat.real_apply, val_point,
      cut_eq_zero (show (7 : ℝ) / 8 ≤ 1 by norm_num)]
  isOpen_region := isOpen_region.preimage continuous_snd
  mem_dom_iff _ _ _ := .rfl
  continuousOn_coord := (continuousOn_family (Φ := chart) isOpen_univ isOpen_region fun _ hq =>
    (contDiffAt_chart_joint hq.2).contDiffWithinAt).comp (((continuous_id.sub
      continuous_const).continuousOn.comp continuousOn_fst fun _ _ => mem_univ _).prodMk
        continuousOn_snd) fun _ hq => ⟨mem_univ _, hq.2⟩
  isAdaptedChart _ _ := isAdaptedChart _ 0
  isBoundaryArc _ _ := isModelPiece _
  isOpen_near := isOpen_univ
  mem_near := mem_univ _
  inter_moduli _ _ := univ_inter _
  weight_eq _ _ _ := rfl
  tendsto_curveAt := ((continuous_id.sub continuous_const).tendsto' (1 / 2) (0 : ℝ)
    (sub_self (1 / 2 : ℝ))).mono_left nhdsWithin_le_nhds
  curveAt_zero := sub_self (1 / 2 : ℝ)

/-- **The linking number jumps by one at a framing change.** -/
theorem exists_eventually_chainNumber_disc : ∃ K : ℤ, ∀ᶠ t in 𝓝[≠] 0,
    (disc t).IsTransverse Flat.brane.toBraneFamily 0 ∧
      (disc t).chainNumber Flat.brane.toBraneFamily 0 = if 0 < t then K else K - 1 := by
  obtain ⟨K, hK⟩ := framingChangeData.exists_eventually_chainNumber Flat.finrank_complex_three
    (continuous_id.sub continuous_const)
  have hm : Tendsto (fun t : ℝ => t + 1 / 2) (𝓝[≠] 0) (𝓝[univ \ {1 / 2}] (1 / 2)) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_id.add continuous_const).tendsto' 0 _
      (zero_add _)).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun t ht =>
        ⟨mem_univ _, fun h => ht (add_eq_right.1 h)⟩⟩
  have hs : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| < small :=
    ((continuous_abs.tendsto' 0 0 abs_zero).mono_left nhdsWithin_le_nhds).eventually_lt_const
      small_pos
  refine ⟨K, ?_⟩
  filter_upwards [hm.eventually hK, hs, self_mem_nhdsWithin] with t h ht ht0
  have h1 : (disc (t + 1 / 2 - 1 / 2)).IsTransverse Flat.brane.toBraneFamily 0 →
    (disc (t + 1 / 2 - 1 / 2)).chainNumber Flat.brane.toBraneFamily 0 =
      K - if t + 1 / 2 - 1 / 2 < 0 then 1 else 0 := h
  rw [add_sub_cancel_right] at h1
  refine ⟨isTransverse_disc ht ht0, (h1 (isTransverse_disc ht ht0)).trans ?_⟩
  rcases lt_or_gt_of_ne ht0 with h | h
  · rw [if_pos h, if_neg h.not_gt]
  · rw [if_neg h.not_gt, if_pos h, sub_zero]

end Supplements.SkeinCount

end
