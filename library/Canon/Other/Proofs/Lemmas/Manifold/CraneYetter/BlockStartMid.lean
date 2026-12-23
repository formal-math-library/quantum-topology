import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockStartFrame

/-!
# From the first stage to the axes of the first waypoint

The middle stage has the nodes and axes of the first waypoint, and across each tube two rounded
polygons that join the cross sections at its ends: in the plane of the arc and below it. The first
stage is carried to it by interpolating linearly, as the frames stay positively oriented and the
axes meet only at the nodes.

## Main definitions

* `Canon.CraneYetter.BlockStage.interpolate`;
* `Canon.CraneYetter.midAcross`, `midStage`: the middle stage.

## Main results

* `Canon.CraneYetter.BlockStage.carried_of_interpolate`;
* `Canon.CraneYetter.startStage_carried_midStage`.
-/

open Set Filter Metric Real
open scoped ContDiff Topology

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-! ### Interpolated stages -/

theorem tubeDomain_mem_nhds {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 16) : tubeDomain ∈ 𝓝 (tubeAxis x) := by
  have h0 : Continuous fun p : E => |p 0 - 8| := by fun_prop
  have h1 : Continuous fun p : E => ‖tubeAcross p‖ := by
    have : tubeAcross = fun p : E => (p 1 : ℂ) + (p 2 : ℂ) * Complex.I := funext fun p => by
      simp [tubeAcross, Complex.ext_iff]
    rw [this]; fun_prop
  refine ((isOpen_lt h0 continuous_const).inter (isOpen_lt h1 continuous_const)).mem_nhds
    ⟨?_, ?_⟩
  · simp only [mem_ofPred_eq, tubeAxis, Matrix.cons_val_zero]
    rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  · simp [tubeAcross, tubeAxis, Complex.norm_def, Complex.normSq]

namespace BlockStage

variable (S T : BlockStage)

/-- The stage between two stages at a time. -/
def interpolate (v : ℝ) : BlockStage where
  node k x := (1 - v) • S.node k x + v • T.node k x
  tube j p := (1 - v) • S.tube j p + v • T.tube j p
  contDiffOn_node k :=
    ((S.contDiffOn_node k).const_smul (1 - v)).add ((T.contDiffOn_node k).const_smul v)
  contDiffOn_tube j :=
    ((S.contDiffOn_tube j).const_smul (1 - v)).add ((T.contDiffOn_tube j).const_smul v)
  tube_eq_node j e := by
    filter_upwards [S.tube_eq_node j e, T.tube_eq_node j e] with p h h'
    rw [h, h']

/-- The image of a coordinate vector under the derivative of a tube on its axis. -/
def axisDeriv (j : Fin 10) (x : ℝ) (i : Fin 3) : E :=
  fderiv ℝ (S.tube j) (tubeAxis x) (EuclideanSpace.single i 1)

variable {S T}

/-- Linear interpolation carries one stage to another when the frames stay positively oriented and
the axes meet only at the nodes. -/
theorem carried_of_interpolate
    (hnode : ∀ v ∈ Icc (0 : ℝ) 1, ∀ k,
      Function.Injective ((1 - v) • fderiv ℝ (S.node k) 0 + v • fderiv ℝ (T.node k) 0))
    (htube : ∀ v ∈ Icc (0 : ℝ) 1, ∀ j, ∀ x ∈ Icc (0 : ℝ) 16,
      let d := fun i => (1 - v) • S.axisDeriv j x i + v • T.axisDeriv j x i
      0 < tripleVolume (d 0) (d 1) (d 2))
    (hmeet : ∀ v ∈ Icc (0 : ℝ) 1, ∀ i j, ∀ x ∈ Icc (0 : ℝ) 16, ∀ y ∈ Icc (0 : ℝ) 16,
      (1 - v) • S.tube i (tubeAxis x) + v • T.tube i (tubeAxis x) =
        (1 - v) • S.tube j (tubeAxis y) + v • T.tube j (tubeAxis y) →
      i = j ∧ x = y ∨ ∃ e e', (arcEnd true i e).1 = (arcEnd true j e').1 ∧
        x = endIndex e ∧ y = endIndex e') :
    S.Carried T := by
  have hdiff : ∀ {F : E → E} {U : Set E} {p : E}, ContDiffOn ℝ ∞ F U → U ∈ 𝓝 p →
      DifferentiableAt ℝ F p := fun hF hU => (hF.contDiffAt hU).differentiableAt (by simp)
  have h0 : ball (0 : E) 1 ∈ 𝓝 0 := ball_mem_nhds 0 one_pos
  have key := carried_of_family (S.interpolate T) ?_ ?_ ?_ ?_ ?_ ?_
  · have e0 : ∀ U : BlockStage, U.Carried (S.interpolate T 1) → U.Carried T := fun U h => by
      simpa [Carried, interpolate] using h
    have e1 : ∀ U : BlockStage, (S.interpolate T 0).Carried U → S.Carried U := fun U h => by
      simpa [Carried, interpolate] using h
    exact e0 _ (e1 _ key)
  · intro k
    have hS := (S.contDiffOn_node k).comp contDiffOn_snd
      (s := (univ : Set ℝ) ×ˢ ball (0 : E) 1) fun q hq => hq.2
    have hT := (T.contDiffOn_node k).comp contDiffOn_snd
      (s := (univ : Set ℝ) ×ˢ ball (0 : E) 1) fun q hq => hq.2
    exact ((contDiff_const.sub contDiff_fst).contDiffOn.smul hS).add
      (contDiff_fst.contDiffOn.smul hT)
  · intro j
    have hS := (S.contDiffOn_tube j).comp contDiffOn_snd
      (s := (univ : Set ℝ) ×ˢ tubeDomain) fun q hq => hq.2
    have hT := (T.contDiffOn_tube j).comp contDiffOn_snd
      (s := (univ : Set ℝ) ×ˢ tubeDomain) fun q hq => hq.2
    exact ((contDiff_const.sub contDiff_fst).contDiffOn.smul hS).add
      (contDiff_fst.contDiffOn.smul hT)
  · intro j e
    filter_upwards [S.tube_eq_node j e, T.tube_eq_node j e] with p h h' v _
    simp only [interpolate, h, h']
  · intro v hv k
    rw [show fderiv ℝ ((S.interpolate T v).node k) 0 =
      (1 - v) • fderiv ℝ (S.node k) 0 + v • fderiv ℝ (T.node k) 0 from
      (((hdiff (S.contDiffOn_node k) h0).hasFDerivAt.const_smul (1 - v)).add
        ((hdiff (T.contDiffOn_node k) h0).hasFDerivAt.const_smul v)).fderiv]
    exact hnode v hv k
  · intro v hv j x hx
    have hU := tubeDomain_mem_nhds (x := x) (by simpa [stageLength] using hx)
    rw [show fderiv ℝ ((S.interpolate T v).tube j) (tubeAxis x) =
      (1 - v) • fderiv ℝ (S.tube j) (tubeAxis x) + v • fderiv ℝ (T.tube j) (tubeAxis x) from
      (((hdiff (S.contDiffOn_tube j) hU).hasFDerivAt.const_smul (1 - v)).add
        ((hdiff (T.contDiffOn_tube j) hU).hasFDerivAt.const_smul v)).fderiv]
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    have hz' : z = ∑ i, z i • (EuclideanSpace.single i 1 : E) := by
      ext i
      fin_cases i <;> simp [Fin.sum_univ_three]
    rw [hz', map_sum, Fin.sum_univ_three, map_smul, map_smul, map_smul] at hz
    obtain ⟨a, b, c⟩ := eq_zero_of_tripleVolume_ne_zero
      (htube v hv j x (by simpa [stageLength] using hx)).ne' hz
    ext i
    fin_cases i <;> simp [a, b, c]
  · intro v hv i j x hx y hy he
    simp only [stageLength] at hx hy
    rcases hmeet v hv i j x hx y hy he with h | ⟨e, e', hk, rfl, rfl⟩
    · exact .inl h
    · refine .inr ⟨e, e', hk, ?_, ?_⟩ <;> rw [fromEnd_zero] <;> congr 1 <;>
        simp [endIndex, stageLength]

end BlockStage

theorem fderiv_apply_eq_of_hasDerivAt {F : E → E} {p v d : E} (hF : DifferentiableAt ℝ F p)
    (h : HasDerivAt (fun t : ℝ => F (p + t • v)) d 0) : fderiv ℝ F p v = d :=
  ((hF.hasFDerivAt.hasLineDerivAt v).unique h)

/-! ### Coordinates of the axes of the first waypoint -/

/-- The coordinates of a vertex of the first waypoint in the plane of its arc. -/
def firstCoord (j : Fin 10) (i : ℕ) : ℝ × ℝ :=
  if startFace j false = 0 then (1 - segmentShare i, segmentShare i)
  else if startFace j true = 0 then (segmentShare (16 - i), 1 - segmentShare (16 - i))
  else if i ≤ 8 then (1 + 2 * triangleShare i, 3 * triangleShare i)
  else (3 * triangleShare (16 - i), 1 + 2 * triangleShare (16 - i))

theorem firstVertex_eq (j : Fin 10) (i : ℕ) :
    firstVertex j i = stereoNode baseNodes 0 + armPlane j (firstCoord j i) := by
  rw [firstVertex, firstCoord]
  split_ifs with ha hb h <;>
    simp [armPlane, nodeArm, AffineMap.lineMap_apply_module', chordApex, *] <;> module

/-- The path of a tube of the first waypoint in the plane of its arc. -/
def firstPath (j : Fin 10) : ℝ → ℝ × ℝ := roundedPolygon (firstCoord j) 16

theorem hasDerivAt_firstAxis (j : Fin 10) (x : ℝ) :
    firstWaypoint.axis j x = stereoNode baseNodes 0 + armPlane j (firstPath j x) ∧
      HasDerivAt (firstWaypoint.axis j) (armPlane j (deriv (firstPath j) x)) x := by
  let L : ℝ × ℝ →ₗ[ℝ] E :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight (nodeArm (startFace j false)) +
      (LinearMap.snd ℝ ℝ ℝ).smulRight (nodeArm (startFace j true))
  have hL : ∀ c, armPlane j c = L c := fun c => rfl
  have e : ∀ y, firstWaypoint.axis j y = stereoNode baseNodes 0 + L (firstPath j y) := fun y => by
    show roundedPolygon (firstVertex j) 16 y = _
    simp only [roundedPolygon, firstPath, firstVertex_eq, hL, map_add, map_smul, map_sum, map_sub,
      add_sub_add_left_eq_sub]
    abel
  refine ⟨by rw [e, hL], ?_⟩
  have h := ((LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_roundedPolygon (firstCoord j) 16 x)).const_add (stereoNode baseNodes 0)
  rw [hL, show deriv (firstPath j) x = _ from (hasDerivAt_roundedPolygon _ 16 x).deriv]
  exact h.congr_of_eventuallyEq (.of_forall e)

/-- The edges of the polygon go forward, and through the centroid straight. -/
theorem firstCoord_edge (j : Fin 10) {k : ℕ} (hk : k < 16) :
    (firstCoord j (k + 1) - firstCoord j k).1 < (firstCoord j (k + 1) - firstCoord j k).2 ∧
      (ThroughCentre j → (firstCoord j (k + 1) - firstCoord j k).1 +
        (firstCoord j (k + 1) - firstCoord j k).2 = 0) := by
  by_cases ha : startFace j false = 0
  · simp only [firstCoord, if_pos ha]
    interval_cases k <;> norm_num [segmentShare]
  by_cases hb : startFace j true = 0
  · simp only [firstCoord, if_neg ha, if_pos hb]
    interval_cases k <;> norm_num [segmentShare]
  refine ⟨?_, fun h => absurd h (by simp [ThroughCentre, ha, hb])⟩
  simp only [firstCoord, if_neg ha, if_neg hb]
  interval_cases k <;> norm_num [triangleShare]

theorem monotone_cornerSlope : Monotone cornerSlope := fun a b h =>
  smoothTransition.monotone (by linarith)

/-- The velocity of the path. -/
theorem isForward_firstPath (j : Fin 10) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 16) :
    (deriv (firstPath j) x).1 < (deriv (firstPath j) x).2 ∧
      armPlane j (deriv (firstPath j) x) ∈ IsForward j x := by
  obtain ⟨k, σ, hk, -, hσ, he⟩ := exists_roundedPolygon_velocity (firstCoord j) hx
  obtain ⟨h1, z1⟩ := firstCoord_edge j (k := k) (by omega)
  obtain ⟨h2, z2⟩ := firstCoord_edge j (k := k + 1) (by omega)
  set d := deriv (firstPath j) x with hd
  have hd' : d = (1 - σ) • (firstCoord j (k + 1) - firstCoord j k) +
      σ • (firstCoord j (k + 2) - firstCoord j (k + 1)) := he
  have hlt : d.1 < d.2 := by
    rw [hd']
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have h1' := sub_pos.2 h1
    have h2' := sub_pos.2 h2
    linarith [pos_mix (sub_nonneg.2 hσ.2) hσ.1 (by ring) h1' h2']
  refine ⟨hlt, d.1, d.2, rfl, hlt, ?_⟩
  by_cases hj : ThroughCentre j
  · rw [if_pos hj, hd']
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination (1 - σ) * z1 hj + σ * z2 hj
  rw [if_neg hj]
  obtain ⟨ha, hb⟩ := not_or.1 hj
  have eT : d.1 + d.2 = 1 / 15 * (2 + 7 * cornerSlope (x - 3) + 6 * cornerSlope (x - 4) -
      30 * cornerSlope (x - 8) + 6 * cornerSlope (x - 12) + 7 * cornerSlope (x - 13)) := by
    rw [hd, show deriv (firstPath j) x = _ from (hasDerivAt_roundedPolygon _ 16 x).deriv]
    simp [Finset.sum_range_succ, firstCoord, ha, hb, triangleShare]
    norm_num
    ring
  rw [eT]
  have hc := fun y : ℝ => cornerSlope_mem y
  constructor <;> intro h
  · rcases le_or_gt x 7.75 with h' | h'
    · rw [cornerSlope_of_le (x := x - 8) (by linarith)]
      linarith [(hc (x - 3)).1, (hc (x - 4)).1, (hc (x - 12)).1, (hc (x - 13)).1]
    · rw [cornerSlope_of_ge (x := x - 3) (by norm_num at h'; linarith),
        cornerSlope_of_ge (x := x - 4) (by norm_num at h'; linarith)]
      have := monotone_cornerSlope (show x - 8 ≤ 0 by linarith)
      have h0 := cornerSlope_add_neg 0
      rw [neg_zero] at h0
      linarith [(hc (x - 12)).1, (hc (x - 13)).1]
  · rw [cornerSlope_of_ge (x := x - 3) (by linarith), cornerSlope_of_ge (x := x - 4) (by linarith)]
    rcases le_or_gt x 8.25 with h' | h'
    · rw [cornerSlope_of_le (x := x - 12) (by norm_num at h'; linarith),
        cornerSlope_of_le (x := x - 13) (by norm_num at h'; linarith)]
      have := monotone_cornerSlope (show 0 ≤ x - 8 by linarith)
      have h0 := cornerSlope_add_neg 0
      rw [neg_zero] at h0
      linarith
    · rw [cornerSlope_of_ge (x := x - 8) (by norm_num at h'; linarith)]
      linarith [(hc (x - 12)).2, (hc (x - 13)).2]

/-! ### The middle stage -/

/-- The cross sections in the middle of a tube. -/
def coreField (j : Fin 10) (w : ℂ) : E :=
  if ThroughCentre j then firstWaypoint.endField j false w
  else (3 / 1000 * w.re) • (nodeArm (startFace j false) + nodeArm (startFace j true)) +
    (-10 * w.im) • EuclideanSpace.single 2 1

/-- The vertices of the polygon of a cross section. -/
def midVertex (j : Fin 10) (w : ℂ) (i : ℕ) : E :=
  if i ≤ 1 then firstWaypoint.endField j false w
  else if i = 2 then (1 / 2 : ℝ) • (firstWaypoint.endField j false w + coreField j w)
  else if i ≤ 13 then coreField j w
  else if i = 14 then (1 / 2 : ℝ) • (firstWaypoint.endField j true w + coreField j w)
  else firstWaypoint.endField j true w

/-- A vector across a tube of the middle stage. -/
def midAcross (j : Fin 10) (w : ℂ) : ℝ → E := roundedPolygon (midVertex j w) 16

theorem midAcross_first (j : Fin 10) (w : ℂ) {x : ℝ} (h : x ≤ 3 / 4) :
    midAcross j w x = firstWaypoint.endField j false w := by
  rw [midAcross, roundedPolygon_first _ h]
  simp [midVertex]

theorem midAcross_last (j : Fin 10) (w : ℂ) {x : ℝ} (h : 15 + 1 / 4 ≤ x) :
    midAcross j w x = firstWaypoint.endField j true w := by
  rw [midAcross, roundedPolygon_last _ h]
  simp [midVertex]

/-- The chart of a tube of the middle stage. -/
def midTube (j : Fin 10) : E → E :=
  axisChart (firstWaypoint.axis j) (midAcross j 1) (midAcross j Complex.I)

/-- The middle stage. -/
def midStage : BlockStage where
  node := firstWaypoint.nodeMap
  tube := midTube
  contDiffOn_node := firstWaypoint.stage.contDiffOn_node
  contDiffOn_tube j := (contDiff_axisChart (firstWaypoint.contDiff_axis j)
    (contDiff_roundedPolygon _ _) (contDiff_roundedPolygon _ _)).contDiffOn
  tube_eq_node j e := by
    have h : ∀ᶠ p : E in 𝓝 0, p 0 ≤ 1 / 4 :=
      ((show Continuous fun p : E => p 0 by fun_prop).tendsto' 0 0 rfl).eventually
        (ge_mem_nhds (by norm_num))
    filter_upwards [h, firstWaypoint.stage.tube_eq_node j e] with p hp hp'
    show midTube j (fromEnd e p) = firstWaypoint.stage.node _ _
    rw [← hp']
    show midTube j (fromEnd e p) = firstWaypoint.tubeMap j (fromEnd e p)
    cases e
    · simp [midTube, BlockWaypoint.tubeMap, axisChart, fromEnd, BlockWaypoint.across,
        midAcross_first j _ (show p 0 ≤ 3 / 4 by linarith), endFade_of_le hp,
        endFade_of_ge (show 1 / 2 ≤ 16 - p 0 by linarith)]
    · simp [midTube, BlockWaypoint.tubeMap, axisChart, fromEnd, BlockWaypoint.across, stageLength,
        midAcross_last j _ (show 15 + 1 / 4 ≤ 16 - p 0 by linarith), endFade_of_le hp,
        endFade_of_ge (show 1 / 2 ≤ 16 - p 0 by linarith)]

theorem midTube_axis (j : Fin 10) (x : ℝ) :
    midTube j (tubeAxis x) = stereoNode baseNodes 0 + armPlane j (firstPath j x) := by
  rw [← (hasDerivAt_firstAxis j x).1]
  exact axisChart_axis _ _ _ x

theorem axisDeriv_of_tube_eq {S : BlockStage} {j : Fin 10} {γ A B : ℝ → E}
    (hS : S.tube j = axisChart γ A B) (hγ : ContDiff ℝ ∞ γ) (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) (x : ℝ) :
    S.axisDeriv j x 0 = deriv γ x ∧ S.axisDeriv j x 1 = A x ∧ S.axisDeriv j x 2 = B x := by
  have hd : DifferentiableAt ℝ (S.tube j) (tubeAxis x) :=
    hS ▸ ((contDiff_axisChart hγ hA hB).differentiable (by simp)).differentiableAt
  refine ⟨fderiv_apply_eq_of_hasDerivAt hd ?_, fderiv_apply_eq_of_hasDerivAt hd ?_,
    fderiv_apply_eq_of_hasDerivAt hd ?_⟩
  · refine HasDerivAt.congr_of_eventuallyEq (f := fun t => γ (x + t)) ?_
      (.of_forall fun t => by simp [hS, axisChart, tubeAxis])
    exact HasDerivAt.comp_const_add x 0
      (by rw [add_zero]; exact (hγ.differentiable (by simp)).differentiableAt.hasDerivAt)
  · refine HasDerivAt.congr_of_eventuallyEq (f := fun t => γ x + t • A x) ?_
      (.of_forall fun t => by simp [hS, axisChart, tubeAxis])
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (A x)).const_add (γ x)
  · refine HasDerivAt.congr_of_eventuallyEq (f := fun t => γ x + t • B x) ?_
      (.of_forall fun t => by simp [hS, axisChart, tubeAxis])
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (B x)).const_add (γ x)

theorem axisDeriv_midStage (j : Fin 10) (x : ℝ) :
    midStage.axisDeriv j x 0 = deriv (firstWaypoint.axis j) x ∧
      midStage.axisDeriv j x 1 = midAcross j 1 x ∧
        midStage.axisDeriv j x 2 = midAcross j Complex.I x :=
  axisDeriv_of_tube_eq (S := midStage) rfl (firstWaypoint.contDiff_axis j)
    (contDiff_roundedPolygon _ _) (contDiff_roundedPolygon _ _) x

/-- The cross sections at an end, on its side of the middle. -/
theorem isSection_endField (j : Fin 10) (e : Bool) {x : ℝ}
    (h : ThroughCentre j ∨ if e then 8 ≤ x else x ≤ 8) :
    (firstWaypoint.endField j e 1, firstWaypoint.endField j e Complex.I) ∈ IsSection j x := by
  rw [endField_firstWaypoint, endField_firstWaypoint]
  have hr : (0 : ℝ) < 20 * startScale := by norm_num [startScale]
  rcases h with h | h
  · have := isSection_sectionJet j (x := 8) hr (s := if e then 1 else 0)
      (by cases e <;> simp) (fun h => absurd h (lt_irrefl _)) (fun h => absurd h (lt_irrefl _))
    simp only [IsSection, mem_ofPred_eq, if_pos h] at this ⊢
    exact this
  · refine isSection_sectionJet j hr (by cases e <;> simp) (fun hx => ?_) fun hx => ?_ <;>
      cases e <;> simp at h ⊢ <;> linarith

theorem isSection_coreField (j : Fin 10) (x : ℝ) :
    (coreField j 1, coreField j Complex.I) ∈ IsSection j x := by
  by_cases hj : ThroughCentre j
  · simp only [coreField, if_pos hj]
    exact isSection_endField j false (.inl hj)
  · simp only [IsSection, mem_ofPred_eq, if_neg hj, coreField]
    refine ⟨⟨3 / 1000, 3 / 1000, by simp [armPlane], by norm_num, fun _ => le_rfl,
      fun _ => le_rfl⟩, ?_⟩
    rw [throughCentre_iff] at hj
    fin_cases j <;> first
      | exact absurd (by decide) hj
      | (simp [nodeArm_eq, tripleVolume, startFace, fingerFace, arcEnd, positiveArcEnd]; norm_num)

/-- The cross sections of the middle stage. -/
theorem isSection_midAcross (j : Fin 10) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 16) :
    (midAcross j 1 x, midAcross j Complex.I x) ∈ IsSection j x := by
  obtain ⟨i, l, hi, hix, hl, hsum, he⟩ := exists_roundedPolygon_piece (V := E) hx
  obtain ⟨hx1, hx2⟩ := abs_le.1 hix
  have hC := convex_isSection j x
  have hhalf : ∀ {A B A' B' : E}, (A, B) ∈ IsSection j x → (A', B') ∈ IsSection j x →
      ((1 / 2 : ℝ) • (A + A'), (1 / 2 : ℝ) • (B + B')) ∈ IsSection j x := fun hP hQ => by
    have := hC hP hQ (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (by norm_num)
    simpa [Prod.ext_iff, smul_add, Prod.smul_def] using this
  have hend : ∀ k : ℕ, (k ≤ 2 → x ≤ 8) → (14 ≤ k → 8 ≤ x) →
      (midVertex j 1 k, midVertex j Complex.I k) ∈ IsSection j x := fun k h0 h1 => by
    simp only [midVertex]
    split_ifs with ha hb hc hd
    · exact isSection_endField j false (.inr (h0 (by omega)))
    · exact hhalf (isSection_endField j false (.inr (h0 (by omega)))) (isSection_coreField j x)
    · exact isSection_coreField j x
    · exact hhalf (isSection_endField j true (.inr (h1 (by omega)))) (isSection_coreField j x)
    · exact isSection_endField j true (.inr (h1 (by omega)))
  have hv : ∀ k : ℕ, k ≤ i + 1 → i ≤ k + 1 →
      (midVertex j 1 k, midVertex j Complex.I k) ∈ IsSection j x := fun k hk hk' =>
    hend k (fun h => by
      have : (i : ℝ) ≤ 3 := by exact_mod_cast (show i ≤ 3 by omega)
      linarith) fun h => by
      have : (13 : ℝ) ≤ i := by exact_mod_cast (show 13 ≤ i by omega)
      linarith
  have hcorner : ∀ a, (pieceCorner (midVertex j 1) i a, pieceCorner (midVertex j Complex.I) i a) ∈
      IsSection j x := fun a => by
    fin_cases a <;> simp only [pieceCorner, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val]
    · exact hhalf (hv (i - 1) (by omega) (by omega)) (hv i (by omega) (by omega))
    · exact hv i (by omega) (by omega)
    · split_ifs with h
      · exact hhalf (hv i (by omega) (by omega)) (hv (i + 1) (by omega) (by omega))
      · exact hv i (by omega) (by omega)
  have := hC.sum_mem (fun a _ => hl a) hsum fun a (_ : a ∈ Finset.univ) => hcorner a
  rwa [show (midAcross j 1 x, midAcross j Complex.I x) = ∑ a, l a •
      (pieceCorner (midVertex j 1) i a, pieceCorner (midVertex j Complex.I) i a) from
    Prod.ext (by simp [midAcross, he, Prod.fst_sum]) (by simp [midAcross, he, Prod.snd_sum])]

/-! ### Meeting of arcs -/

/-- Coordinates of a point of an arc: beyond the segment between its ends, exactly on it at an arc
through the centroid. -/
def IsArcCoord (j : Fin 10) : Set (ℝ × ℝ) :=
  {c | 0 ≤ c.1 ∧ 0 ≤ c.2 ∧ 1 ≤ c.1 + c.2 ∧ (c.2 = 0 → c.1 = 1) ∧ (c.1 = 0 → c.2 = 1) ∧
    (ThroughCentre j → c.1 + c.2 = 1)}

theorem convex_isArcCoord (j : Fin 10) : Convex ℝ (IsArcCoord j) := by
  rintro c ⟨h1, h2, h3, h4, h5, h6⟩ c' ⟨k1, k2, k3, k4, k5, k6⟩ s t hs ht hst
  rcases eq_or_lt_of_le hs with rfl | hs'
  · obtain rfl : t = 1 := by linarith
    simp only [zero_smul, one_smul, zero_add]
    exact ⟨k1, k2, k3, k4, k5, k6⟩
  rcases eq_or_lt_of_le ht with rfl | ht'
  · obtain rfl : s = 1 := by linarith
    simp only [zero_smul, one_smul, add_zero]
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨?_, ?_, ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
  · positivity
  · positivity
  · nlinarith
  · obtain ⟨e, e'⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).1 h
    rw [h4 ((mul_eq_zero.1 e).resolve_left hs'.ne'), k4 ((mul_eq_zero.1 e').resolve_left ht'.ne')]
    linarith
  · obtain ⟨e, e'⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).1 h
    rw [h5 ((mul_eq_zero.1 e).resolve_left hs'.ne'), k5 ((mul_eq_zero.1 e').resolve_left ht'.ne')]
    linarith
  · linear_combination s * h6 h + t * k6 h + hst

/-- The weights of the five nodes of a point of an arc. -/
def arcWeight (j : Fin 10) (c : ℝ × ℝ) (k : Fin 5) : ℝ :=
  if k = startFace j false then c.1 else if k = startFace j true then c.2 else 0

theorem exists_arcWeight_succ_eq_zero (j : Fin 10) :
    ∃ i : Fin 4, ∀ c, arcWeight j c i.succ = 0 := by
  have h : ∃ i : Fin 4, i.succ ≠ startFace j false ∧ i.succ ≠ startFace j true := by
    unfold startFace; revert j; decide
  obtain ⟨i, h1, h2⟩ := h
  exact ⟨i, fun c => by simp [arcWeight, h1, h2]⟩

theorem armPlane_eq_sum (j : Fin 10) (c : ℝ × ℝ) :
    armPlane j c = ∑ i : Fin 4, arcWeight j c i.succ • nodeArm i.succ := by
  obtain ⟨hab, -⟩ := startFace_spec j
  have h : armPlane j c = ∑ k, arcWeight j c k • nodeArm k := by
    rw [← Finset.sum_subset (Finset.subset_univ {startFace j false, startFace j true})]
    · rw [Finset.sum_pair hab]
      simp [armPlane, arcWeight, hab.symm]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [arcWeight, hk.1, hk.2]
  rw [h, Fin.sum_univ_succ]
  simp [nodeArm_eq 0]

/-- A point determines the weights. -/
theorem arcWeight_eq {i j : Fin 10} {c c' : ℝ × ℝ} (hc : c ∈ IsArcCoord i) (hc' : c' ∈ IsArcCoord j)
    (h : armPlane i c = armPlane j c') : arcWeight i c = arcWeight j c' := by
  have hnn : ∀ {j c}, c ∈ IsArcCoord j → ∀ k, 0 ≤ arcWeight j c k := fun {j c} hc k => by
    unfold arcWeight; split_ifs <;> [exact hc.1; exact hc.2.1; rfl]
  rw [armPlane_eq_sum, armPlane_eq_sum] at h
  have hd : ∀ m : Fin 4, arcWeight i c m.succ - arcWeight j c' m.succ =
      arcWeight i c 1 - arcWeight j c' 1 := by
    have e : ∀ l, (∑ m : Fin 4, arcWeight i c m.succ • nodeArm m.succ) l =
        (∑ m : Fin 4, arcWeight j c' m.succ • nodeArm m.succ) l := fun l => by rw [h]
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    simp [Fin.sum_univ_four, nodeArm_eq] at e0 e1 e2
    intro m
    fin_cases m <;> simp <;> linarith
  have hsucc : ∀ m : Fin 4, arcWeight i c m.succ = arcWeight j c' m.succ := by
    obtain ⟨a, ha⟩ := exists_arcWeight_succ_eq_zero i
    obtain ⟨b, hb⟩ := exists_arcWeight_succ_eq_zero j
    intro m
    have h1 := hd a
    have h2 := hd b
    rw [ha c] at h1
    rw [hb c'] at h2
    linarith [hd m, hnn hc' a.succ, hnn hc b.succ]
  have htot : ∀ (j : Fin 10) (c : ℝ × ℝ), ∑ k, arcWeight j c k = c.1 + c.2 := fun j c => by
    obtain ⟨hab, -⟩ := startFace_spec j
    rw [← Finset.sum_subset (Finset.subset_univ {startFace j false, startFace j true})]
    · rw [Finset.sum_pair hab]
      simp [arcWeight, hab.symm]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [arcWeight, hk.1, hk.2]
  have hzero : ∀ {j c}, ¬ThroughCentre j → arcWeight j c 0 = 0 := fun {j c} hj => by
    obtain ⟨ha, hb⟩ := not_or.1 hj
    simp [arcWeight, Ne.symm ha, Ne.symm hb]
  funext k
  induction k using Fin.cases with
  | succ m => exact hsucc m
  | zero =>
    have s := htot i c
    have s' := htot j c'
    rw [Fin.sum_univ_succ] at s s'
    simp only [hsucc] at s
    have := hc.2.2.1
    have := hc'.2.2.1
    have := hnn hc 0
    have := hnn hc' 0
    by_cases hi : ThroughCentre i <;> by_cases hj : ThroughCentre j
    · linarith [hc.2.2.2.2.2 hi, hc'.2.2.2.2.2 hj]
    · linarith [hc.2.2.2.2.2 hi, hzero (c := c') hj]
    · linarith [hc'.2.2.2.2.2 hj, hzero (c := c) hi]
    · rw [hzero hi, hzero hj]

/-- Arcs whose coordinates move forward from one node to the other meet only at nodes. -/
theorem arcs_meet {w : Fin 10 → ℝ → ℝ × ℝ}
    (hw : ∀ j, ∀ x ∈ Icc (0 : ℝ) 16, w j x ∈ IsArcCoord j)
    (hm : ∀ j, StrictMonoOn (fun x => (w j x).2 - (w j x).1) (Icc 0 16))
    (hends : ∀ j, w j 0 = (1, 0) ∧ w j 16 = (0, 1))
    {i j : Fin 10} {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 16) (hy : y ∈ Icc (0 : ℝ) 16)
    (h : armPlane i (w i x) = armPlane j (w j y)) :
    i = j ∧ x = y ∨ ∃ e e', (arcEnd true i e).1 = (arcEnd true j e').1 ∧
      x = endIndex e ∧ y = endIndex e' := by
  have he := arcWeight_eq (hw i x hx) (hw j y hy) h
  have hnode : ∀ {j : Fin 10} {x : ℝ}, x ∈ Icc (0 : ℝ) 16 → (∃ e, x = endIndex e ∧
      ∀ k, arcWeight j (w j x) k = if k = startFace j e then 1 else 0) ∨
        0 < (w j x).1 ∧ 0 < (w j x).2 := by
    intro j x hx
    obtain ⟨h1, h2, -, h4, h5, -⟩ := hw j x hx
    obtain ⟨hab, -⟩ := startFace_spec j
    rcases eq_or_lt_of_le h1 with h | h
    · refine .inl ⟨true, ?_, fun k => ?_⟩
      · have hx' : x = 16 := (hm j).injOn hx (right_mem_Icc.2 (by norm_num)) (by
          simp [(hends j).2, ← h, h5 h.symm])
        simp [hx', endIndex]
      · unfold arcWeight; split_ifs with ha hb <;> simp_all
    rcases eq_or_lt_of_le h2 with h' | h'
    · refine .inl ⟨false, ?_, fun k => ?_⟩
      · have hx' : x = 0 := (hm j).injOn hx (left_mem_Icc.2 (by norm_num)) (by
          simp [(hends j).1, ← h', h4 h'.symm])
        simp [hx', endIndex]
      · unfold arcWeight; split_ifs with ha hb <;> simp_all
    exact .inr ⟨h, h'⟩
  have same : i = j → x = y := fun hij => by
    subst hij
    refine (hm i).injOn hx hy ?_
    obtain ⟨hab, -⟩ := startFace_spec i
    have e1 := congrFun he (startFace i false)
    have e2 := congrFun he (startFace i true)
    simp [arcWeight, hab.symm] at e1 e2
    simp [e1, e2]
  have inner : ∀ {i j : Fin 10} {c c' : ℝ × ℝ}, 0 < c.1 → 0 < c.2 →
      arcWeight i c = arcWeight j c' → i = j := by
    intro i j c c' h1 h2 he
    obtain ⟨hab, -⟩ := startFace_spec i
    have hmem : ∀ e, startFace i e = startFace j false ∨ startFace i e = startFace j true := by
      intro e
      by_contra! hne
      have h0 := congrFun he (startFace i e)
      cases e <;> simp [arcWeight, hne.1, hne.2, hab.symm] at h0 <;> linarith
    have key : ∀ i j,
        (startFace i false = startFace j false ∨ startFace i false = startFace j true) →
        (startFace i true = startFace j false ∨ startFace i true = startFace j true) → i = j := by
      unfold startFace; decide
    exact key i j (hmem false) (hmem true)
  rcases hnode (j := i) hx with ⟨e, hxe, hwe⟩ | ⟨h1, h2⟩
  · rcases hnode (j := j) hy with ⟨e', hye, hwe'⟩ | ⟨h1, h2⟩
    · refine .inr ⟨e, e', ?_, hxe, hye⟩
      have := congrFun he (startFace i e)
      rw [hwe, hwe', if_pos rfl] at this
      split_ifs at this with hf
      · revert hf
        unfold startFace
        generalize (arcEnd true i e).1 = k
        generalize (arcEnd true j e').1 = k'
        revert k k'
        decide
      · norm_num at this
    · obtain rfl := inner h1 h2 he.symm
      exact .inl ⟨rfl, same rfl⟩
  · obtain rfl := inner h1 h2 he
    exact .inl ⟨rfl, same rfl⟩

/-- The arcs of the first stage. -/
theorem isArcCoord_startTime (j : Fin 10) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 16) :
    chordCoord j (startTime x) ∈ IsArcCoord j := by
  obtain ⟨⟨h0, h1⟩, -⟩ := startTime_mem hx
  set s := startTime x
  have hsh : ∀ r ∈ Icc (0 : ℝ) 1, chordShare r ∈ Icc (0 : ℝ) 1 := fun r hr => by
    have hm : StrictMono chordShare := strictMono_of_deriv_pos fun t => by
      obtain ⟨g, hg, hd⟩ := hasDerivAt_chordShare t
      rw [hd.deriv]; exact hg
    exact ⟨chordShare_zero ▸ hm.monotone hr.1, chordShare_one ▸ hm.monotone hr.2⟩
  rw [chordCoord]
  split_ifs with ha hb
  · obtain ⟨g0, g1⟩ := hsh s ⟨h0, h1⟩
    exact ⟨by linarith, g0, by simp, fun h => by simp_all, fun h => by simp at h ⊢; linarith,
      fun _ => by simp⟩
  · obtain ⟨g0, g1⟩ := hsh (1 - s) ⟨by linarith, by linarith⟩
    exact ⟨g0, by linarith, by simp, fun h => by simp at h ⊢; linarith,
      fun h => by simp at h ⊢; linarith, fun _ => by simp⟩
  · have hR := twelve_le_chordWidth s
    have hR' := chordWidth_le ⟨h0, h1⟩
    have hd : 0 < chordWidth s - 5 := by linarith
    refine ⟨div_nonneg (by linarith) hd.le, div_nonneg (by linarith) hd.le, ?_, fun h => ?_,
      fun h => ?_, fun h => absurd h (by simp [ThroughCentre, ha, hb])⟩
    · rw [← add_div, one_le_div hd]; linarith
    · have : s = 0 := by simpa [div_eq_zero_iff, hd.ne'] using h
      simp [this, chordWidth_zero]; norm_num
    · have : s = 1 := by
        have := h
        simp [div_eq_zero_iff, hd.ne'] at this
        linarith
      simp [this, show chordWidth 1 = 20 by
        rw [show (1 : ℝ) = 1 - 0 by norm_num, chordWidth_one_sub, chordWidth_zero]]
      norm_num

theorem firstPath_ends (j : Fin 10) : firstPath j 0 = (1, 0) ∧ firstPath j 16 = (0, 1) := by
  rw [firstPath, roundedPolygon_first _ (show (0 : ℝ) ≤ 3 / 4 by norm_num),
    roundedPolygon_last _ (show 15 + 1 / 4 ≤ (16 : ℝ) by norm_num)]
  constructor <;> (simp [firstCoord]; split_ifs <;> norm_num [segmentShare, triangleShare])

/-- The arcs of the first waypoint. -/
theorem isArcCoord_firstPath (j : Fin 10) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 16) :
    firstPath j x ∈ IsArcCoord j := by
  obtain ⟨i, l, hi, -, hl, hsum, he⟩ := exists_roundedPolygon_piece (V := ℝ × ℝ) hx
  have hv : ∀ k ≤ 16, firstCoord j k ∈ IsArcCoord j := fun k hk => by
    unfold firstCoord IsArcCoord
    split_ifs with ha hb h <;> interval_cases k <;>
      simp [ThroughCentre, segmentShare, triangleShare, *] <;> norm_num
  have hC := convex_isArcCoord j
  have hhalf : ∀ {P Q}, P ∈ IsArcCoord j → Q ∈ IsArcCoord j →
      (1 / 2 : ℝ) • (P + Q) ∈ IsArcCoord j := fun hP hQ => by
    rw [smul_add]; exact hC hP hQ (by norm_num) (by norm_num) (by norm_num)
  rw [firstPath, he]
  refine hC.sum_mem (fun a _ => hl a) hsum fun a _ => ?_
  fin_cases a <;> simp only [pieceCorner, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val]
  · exact hhalf (hv _ (by omega)) (hv _ hi)
  · exact hv _ hi
  · split_ifs with h
    · exact hhalf (hv _ hi) (hv _ (by omega))
    · exact hv _ hi

/-- Interpolations of the two paths meet only at nodes. -/
theorem mixedPath_meet {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) {i j : Fin 10} {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 16) (hy : y ∈ Icc (0 : ℝ) 16)
    (h : armPlane i ((1 - v) • chordCoord i (startTime x) + v • firstPath i x) =
      armPlane j ((1 - v) • chordCoord j (startTime y) + v • firstPath j y)) :
    i = j ∧ x = y ∨ ∃ e e', (arcEnd true i e).1 = (arcEnd true j e').1 ∧
      x = endIndex e ∧ y = endIndex e' := by
  refine arcs_meet (w := fun j x => (1 - v) • chordCoord j (startTime x) + v • firstPath j x)
    (fun j z hz => convex_isArcCoord j (isArcCoord_startTime j hz) (isArcCoord_firstPath j hz)
      (by linarith [hv.2]) hv.1 (by ring)) (fun j => ?_) (fun j => ?_) hx hy h
  · have hd : ∀ z ∈ Icc (0 : ℝ) 16, ∃ a > 0, HasDerivAt (fun x =>
        ((1 - v) • chordCoord j (startTime x) + v • firstPath j x).2 -
          ((1 - v) • chordCoord j (startTime x) + v • firstPath j x).1) a z := fun z hz => by
      obtain ⟨d, hd, hlt, -⟩ := isForward_startTime j hz
      obtain ⟨hlt', -⟩ := isForward_firstPath j hz
      have hP := (hasDerivAt_roundedPolygon (firstCoord j) 16 z).differentiableAt.hasDerivAt
      have h := (hd.const_smul (1 - v)).fun_add (hP.const_smul v)
      refine ⟨_, ?_, ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z h).fun_sub
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z h)⟩
      simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.fst_add,
        Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have := pos_mix (sub_nonneg.2 hv.2) hv.1 (by ring) (sub_pos.2 hlt) (sub_pos.2 hlt')
      unfold firstPath at this
      linarith
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 16) (fun z hz => ?_) fun z hz => ?_
    · obtain ⟨a, -, h⟩ := hd z hz
      exact h.continuousAt.continuousWithinAt
    · obtain ⟨a, ha, h⟩ := hd z (interior_subset hz)
      rwa [h.deriv]
  · have h0 : startTime 0 = 0 := by rw [(startTime_close zero_le_one).1, germTime]; simp
    have h1 : startTime 16 = 1 := by
      have := startTime_rev 0
      rwa [sub_zero, h0, sub_zero] at this
    obtain ⟨p0, p1⟩ := firstPath_ends j
    obtain ⟨c0, c1⟩ := chordCoord_ends j
    simp [h0, h1, p0, p1, c0, c1]

/-! ### The first stage on the axes -/

theorem startStage_axis (j : Fin 10) (x : ℝ) :
    startStage.tube j (tubeAxis x) =
      stereoNode baseNodes 0 + armPlane j (chordCoord j (startTime x)) := by
  show stereoMap baseNodes (startDir j (tubeAxis x)) = _
  rw [← stereoMap_chordDir_coord, startDir]
  simp [tubeAxis, tubeAcross]
  congr
  simp [Complex.ext_iff]

theorem axisDeriv_startStage (j : Fin 10) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 16) :
    (∃ d, startStage.axisDeriv j x 0 = armPlane j d ∧ d.1 < d.2 ∧ armPlane j d ∈ IsForward j x) ∧
      startStage.axisDeriv j x 1 = startRadius x • sectionJet j (startTime x) 1 ∧
        startStage.axisDeriv j x 2 = startRadius x • sectionJet j (startTime x) Complex.I := by
  have hd : DifferentiableAt ℝ (startStage.tube j) (tubeAxis x) :=
    ((startStage.contDiffOn_tube j).contDiffAt (tubeDomain_mem_nhds hx)).differentiableAt (by simp)
  have hacross : ∀ (w : ℂ) (v : E), v 0 = 0 → tubeAcross v = w →
      fderiv ℝ (startStage.tube j) (tubeAxis x) v =
        startRadius x • sectionJet j (startTime x) w := fun w v h0 hw => by
    refine fderiv_apply_eq_of_hasDerivAt hd ?_
    have h := (hasDerivAt_stereoMap_chordDir j (startTime x) w).scomp_of_eq (𝕜' := ℝ) 0
      ((hasDerivAt_id' (0 : ℝ)).const_mul (startRadius x)) (by simp)
    rw [mul_one] at h
    refine h.congr_of_eventuallyEq (.of_forall fun t => ?_)
    show stereoMap baseNodes (startDir j (tubeAxis x + t • v)) = _
    simp only [startDir, Function.comp_apply]
    have e0 : (tubeAxis x + t • v) 0 = x := by simp [tubeAxis, h0]
    have e1 : tubeAcross (tubeAxis x + t • v) = t • w := by
      rw [← hw]; simp [tubeAcross, tubeAxis, Complex.ext_iff]
    rw [e0, e1, smul_smul]
  refine ⟨?_, hacross 1 _ (by simp) (by simp [tubeAcross, Complex.ext_iff]),
    hacross Complex.I _ (by simp) (by simp [tubeAcross, Complex.ext_iff])⟩
  obtain ⟨d, hd', hlt, hF⟩ := isForward_startTime j hx
  refine ⟨d, fderiv_apply_eq_of_hasDerivAt hd ?_, hlt, hF⟩
  let L : ℝ × ℝ →ₗ[ℝ] E :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight (nodeArm (startFace j false)) +
      (LinearMap.snd ℝ ℝ ℝ).smulRight (nodeArm (startFace j true))
  have h0 := ((LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt x hd').const_add
    (stereoNode baseNodes 0)
  rw [show x = x + 0 from (add_zero x).symm] at h0
  have h := h0.comp_const_add x 0
  refine h.congr_of_eventuallyEq (.of_forall fun t => ?_)
  have e : tubeAxis x + t • (EuclideanSpace.single 0 1 : E) = tubeAxis (x + t) := by
    ext i; fin_cases i <;> simp [tubeAxis]
  show startStage.tube j _ = _
  rw [e, startStage_axis]
  rfl

/-- The derivatives of the two node charts at the centre agree, and are injective. -/
theorem fderiv_node_start (k : Fin 5) :
    fderiv ℝ (startStage.node k) 0 = fderiv ℝ (midStage.node k) 0 ∧
      Function.Injective (fderiv ℝ (midStage.node k) 0) := by
  set L := LinearMap.toContinuousLinearMap (nodeJet baseNodes (fingerFace true k))
  have h1 : HasFDerivAt (startStage.node k) (startScale • L) 0 := by
    have hg := hasFDerivAt_stereoMap_nodePoint baseNodes (fingerFace true k)
    rw [show (0 : E) = ContinuousLinearMap.lsmul ℝ ℝ startScale (0 : E) by simp] at hg
    have h := HasFDerivAt.comp (0 : E) hg
      ((ContinuousLinearMap.lsmul ℝ ℝ startScale).hasFDerivAt (x := (0 : E)))
    refine h.congr_fderiv ?_
    ext z; simp [L]
  have h2 : HasFDerivAt (midStage.node k) (startScale • L) 0 := by
    refine ((startScale • L).hasFDerivAt.const_add (firstWaypoint.centre k)).congr_of_eventuallyEq
      (.of_forall fun z => ?_)
    show firstWaypoint.centre k + frameMap (firstWaypoint.frame k) z = _
    simp [firstWaypoint, frameMap_nodeJet, L]
  refine ⟨h1.fderiv.trans h2.fderiv.symm, ?_⟩
  rw [h2.fderiv]
  obtain ⟨j, e, rfl⟩ := BlockStage.exists_arcEnd_eq k
  set U := firstWaypoint
  -- a leg and the cross sections at it make a frame
  have hs := isSection_endField j e (x := if e then 16 else 0)
    (.inr (by cases e <;> norm_num))
  have hf := (isForward_firstPath j (x := if e then 16 else 0) (by cases e <;> norm_num)).2
  have hpos := tripleVolume_pos hf hs
  have hvel : armPlane j (deriv (firstPath j) (if e then 16 else 0)) = U.endVelocity j e := by
    rw [← (hasDerivAt_firstAxis j _).2.deriv]
    cases e
    · rw [BlockWaypoint.axis, if_neg Bool.false_ne_true,
        deriv_roundedPolygon_first _ (show (0 : ℝ) < 3 / 4 by norm_num)]
      have h0 := U.vertex_end j false
      have h1 := U.vertex_next j false
      simp only [endIndex, nextIndex, Bool.false_eq_true, ↓reduceIte] at h0 h1
      rw [h0, h1]; simp [BlockWaypoint.endVelocity]
    · rw [BlockWaypoint.axis, if_pos rfl,
        deriv_roundedPolygon_last _ (show 15 + 1 / 4 < (16 : ℝ) by norm_num)]
      have h0 := U.vertex_end j true
      have h1 := U.vertex_next j true
      simp only [endIndex, nextIndex, ↓reduceIte] at h0 h1
      rw [h0, h1]; simp [BlockWaypoint.endVelocity]
  rw [hvel] at hpos
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  have hz' : frameMap (U.frame (arcEnd true j e).1)
      (legPoint (endSlot j e) (legInv (endSlot j e) z)) = 0 := by
    rw [legPoint_legInv]
    show frameMap (fun i => startScale • nodeJet baseNodes _ (EuclideanSpace.single i 1)) z = 0
    rw [frameMap_nodeJet]
    simpa [L] using hz
  rw [frameMap_legPoint] at hz'
  have hne : tripleVolume (frameMap (U.frame (arcEnd true j e).1) (legDir (endSlot j e)))
      (U.endField j e 1) (U.endField j e Complex.I) ≠ 0 := fun h0 => by
    have : tripleVolume (U.endVelocity j e) (U.endField j e 1) (U.endField j e Complex.I) = 0 := by
      have e' : ∀ (r : ℝ) a b c, tripleVolume (r • a) b c = r * tripleVolume a b c := fun r a b c =>
        by simp [tripleVolume]; ring
      rw [BlockWaypoint.endVelocity, e', h0, mul_zero]
    linarith
  obtain ⟨a, b, c⟩ := eq_zero_of_tripleVolume_ne_zero hne hz'
  have : legInv (endSlot j e) z = 0 := by ext i; fin_cases i <;> simp [a, b, c]
  rw [← legPoint_legInv (endSlot j e) z, this, legPoint_zero]

/-- The first stage is carried to the middle one. -/
theorem startStage_carried_midStage : startStage.Carried midStage := by
  refine BlockStage.carried_of_interpolate (fun v hv k => ?_) (fun v hv j x hx => ?_)
    fun v hv i j x hx y hy he => ?_
  · obtain ⟨e, h⟩ := fderiv_node_start k
    rw [e]
    rwa [show (1 - v) • fderiv ℝ (midStage.node k) 0 + v • fderiv ℝ (midStage.node k) 0 =
      fderiv ℝ (midStage.node k) 0 by module]
  · obtain ⟨⟨d, e0, -, hF⟩, e1, e2⟩ := axisDeriv_startStage j hx
    obtain ⟨f0, f1, f2⟩ := axisDeriv_midStage j x
    obtain ⟨hs, -⟩ := startTime_mem hx
    have hside := (startTime_mem hx).2
    have hA := isSection_sectionJet j (x := x) (s := startTime x)
      (startRadius_mem (x := x) ⟨by linarith [hx.1], by linarith [hx.2]⟩).1 hs
      (fun h => by nlinarith) fun h => by nlinarith
    have hc := convex_isForward j x hF (isForward_firstPath j hx).2
      (sub_nonneg.2 hv.2) hv.1 (by ring)
    have hW := convex_isSection j x hA (isSection_midAcross j hx) (sub_nonneg.2 hv.2) hv.1 (by ring)
    have := tripleVolume_pos hc hW
    simp only [Prod.smul_mk, Prod.mk_add_mk] at this
    simpa only [e0, e1, e2, f0, f1, f2, (hasDerivAt_firstAxis j x).2.deriv] using this
  · refine mixedPath_meet hv hx hy ?_
    simp only [startStage_axis, show ∀ j x, midStage.tube j (tubeAxis x) = _ from midTube_axis,
      smul_add] at he
    rw [armPlane_mix, armPlane_mix]
    have h2 : ∀ a b c : E, (1 - v) • c + a + (v • c + b) = c + (a + b) := fun a b c => by module
    rw [h2, h2] at he
    exact add_left_cancel he

end Canon.CraneYetter

end
